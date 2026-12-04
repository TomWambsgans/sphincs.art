//! WOTS+C: `v = 64` chains of `2^w - 1 = 3` steps, and the target-sum code that replaces the
//! Winternitz checksum. A codeword is 64 chunks summing to `T = 128`; the signer searches the least
//! counter whose encoding is a codeword. The encoding hashes the signed message itself, with the
//! counter last: the FORS key at the bottom layer, the root of the tree below at a layer above.
//!
//! A one-time key is named by its layer (from the bottom), its tree in that layer and its leaf in
//! that tree ([`OtsKey`]).

use crate::*;

/// Where a one-time key sits: its layer (from the bottom), its tree and its leaf in that tree. At
/// layer `l` the key of index `idx` is at position `e = idx >> below(l)` across the layer, that is
/// tree `e >> h_l`, leaf `e mod 2^(h_l)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OtsKey {
    pub layer: usize,
    pub tree: u32,
    pub leaf: u32,
}

impl OtsKey {
    /// The key at position `e` of a layer of height `height`, a height of the configuration.
    pub(crate) fn at(layer: usize, height: usize, e: u64) -> Self {
        Self { layer, tree: (e >> height) as u32, leaf: (e & ((1 << height) - 1)) as u32 }
    }

    /// An address of this key with type `t`: its layer, its tree, and its leaf as the key pair.
    pub fn tweak(&self, t: u8) -> Tweak {
        tweak(t).at(self.layer, self.tree).keypair(self.leaf)
    }
}

/// The starts of the `v` chains of a one-time key. One seed derivation, `P | ADRS | S` untruncated,
/// gives two of them: chains `2 t` and `2 t + 1` are the two halves of the derivation whose chain
/// address is `2 t` ([`wots_secret_tweak`]; FIPS 205's `PRF` takes one per hash: this halves the
/// derivations of key generation).
pub fn wots_secrets(pp: &PublicParam, master: &MasterSecret, key: &OtsKey) -> [Digest; V] {
    let mut secrets = [[0u8; N]; V];
    for t in 0..V / 2 {
        [secrets[2 * t], secrets[2 * t + 1]] = th_pair(pp, &wots_secret_tweak(key, t), master);
    }
    secrets
}

/// The address of the derivation of the starts of chains `2 t` and `2 t + 1`: the chain address of
/// the first.
pub fn wots_secret_tweak(key: &OtsKey, t: usize) -> Tweak {
    key.tweak(WOTS_PRF).word2(2 * t as u32)
}

/// The tweak of the step of chain `i` that lands on position `to`, which must be in `1..CHAIN_LEN`.
pub(crate) fn chain_tweak(key: &OtsKey, i: usize, to: usize) -> Tweak {
    debug_assert!((1..CHAIN_LEN).contains(&to));
    key.tweak(WOTS_HASH).word2(i as u32).step(to - 1)
}

/// `steps` chain steps of chain `i` from position `start`, which must not pass the end of the chain:
/// `start + steps < CHAIN_LEN`.
pub(crate) fn chain(pp: &PublicParam, key: &OtsKey, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start + 1..=start + steps).fold(value, |current, to| th(pp, &chain_tweak(key, i, to), &current))
}

/// The Merkle leaf of a one-time key: `Th` over its 64 chain ends.
pub fn wots_leaf_hash(pp: &PublicParam, key: &OtsKey, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &key.tweak(WOTS_PK), ends)
}

/// The encoding hash after its fixed part, `P | ADRS(WOTS_ENC, key) | message`, the message being
/// 16 bytes. The counter falls in the same block, so each counter costs one permutation.
pub(crate) fn encoding_midstate(pp: &PublicParam, key: &OtsKey, message: &Digest) -> Midstate {
    Midstate::new(pp, &key.tweak(WOTS_ENC), message, COUNTER_LEN)
}

/// The codeword of counter `c` from the encoding's midstate, or `None` if its digest is not one.
pub(crate) fn encode_from(state: &Midstate, c: u32) -> Option<[u8; V]> {
    codeword(state.finish(&c.to_be_bytes())[..N].try_into().unwrap())
}

/// `Enc(P, key, message, c)`: `Th(P, ADRS(WOTS_ENC, key), message | BE32(c))` decoded, or `None` if it is not a
/// codeword.
pub fn encode(pp: &PublicParam, key: &OtsKey, message: &Digest, c: u32) -> Option<[u8; V]> {
    encode_from(&encoding_midstate(pp, key, message), c)
}

/// The 128 digest bits as 64 chunks of 2 bits, most significant first (FIPS 205's `base_2b`): chunk
/// `i` is bits `6 - 2 (i mod 4)` and up of byte `i / 4`; a codeword if they sum to `T`.
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    let d = u128::from_be_bytes(*digest);
    let x: [u8; V] = std::array::from_fn(|i| ((d >> (W * (V - 1 - i))) & (CHAIN_LEN as u128 - 1)) as u8);
    (x.iter().map(|&c| c as usize).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// The least admissible counter and its codeword. Deterministic in its inputs, which keeps one
/// key to one codeword.
pub fn wots_encode(pp: &PublicParam, key: &OtsKey, message: &Digest) -> Option<(u32, [u8; V])> {
    let state = encoding_midstate(pp, key, message);
    (0..MAX_ENCODING_ATTEMPTS).find_map(|c| encode_from(&state, c as u32).map(|x| (c as u32, x)))
}

/// `Ots.sign` from the master secret: the counter and the chain value each chunk opens. A one-time
/// key must sign one message only, which [`sign`] sees to: this stays in the crate.
pub(crate) fn wots_sign(pp: &PublicParam, master: &MasterSecret, key: &OtsKey, message: &Digest) -> Option<(u32, [Digest; V])> {
    let (c, x) = wots_encode(pp, key, message)?;
    let secrets = wots_secrets(pp, master, key);
    let signature = std::array::from_fn(|i| chain(pp, key, i, 0, x[i] as usize, secrets[i]));
    Some((c, signature))
}

/// `Ots.leaf`: the leaf a claimed signature recovers, or `None` if the counter is not admissible.
pub fn wots_recover(pp: &PublicParam, key: &OtsKey, message: &Digest, c: u32, signature: &[Digest; V]) -> Option<Digest> {
    let x = encode(pp, key, message, c)?;
    let ends = std::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pp, key, i, start, CHAIN_LEN - 1 - start, signature[i])
    });
    Some(wots_leaf_hash(pp, key, &ends))
}

/// The chain ends of a one-time key, from the master secret.
pub fn wots_ends(pp: &PublicParam, master: &MasterSecret, key: &OtsKey) -> [Digest; V] {
    let secrets = wots_secrets(pp, master, key);
    std::array::from_fn(|i| chain(pp, key, i, 0, CHAIN_LEN - 1, secrets[i]))
}

/// The leaf of a one-time key, from the master secret.
pub fn wots_leaf(pp: &PublicParam, master: &MasterSecret, key: &OtsKey) -> Digest {
    wots_leaf_hash(pp, key, &wots_ends(pp, master, key))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The chunks are read most significant first (FIPS 205's `base_2b`): byte 0 holds chunks 0 to 3,
    /// chunk 0 in its top two bits.
    #[test]
    fn codeword_reads_the_most_significant_chunk_first() {
        let mut digest = [0xaa; N]; // every chunk 2
        digest[0] = 0b11_10_01_00;
        digest[1] = 0b11_11_10_10;
        let x = codeword(&digest).expect("sum 128");
        assert_eq!(x[..8], [3, 2, 1, 0, 3, 3, 2, 2]);
        assert!(x[8..].iter().all(|&c| c == 2));
        digest[1] = 0b11_11_10_11;
        assert_eq!(codeword(&digest), None, "sum 129");
    }
}
