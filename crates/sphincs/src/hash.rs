//! `Th` over Keccak-256, the address that names every hash call, and the permutation counter.
//!
//! Every tweakable call hashes `P | ADRS | payload`, after FIPS 205 (SLH-DSA) and the layout of its
//! SHAKE instance: the 16-byte public parameter `P` (FIPS 205's `PK.seed`), then the full 32-byte
//! address of the call, then the payload, in one Keccak-256 (Ethereum's `keccak256`). An input of `n`
//! bytes costs `n / 136 + 1` Keccak-f permutations.
//!
//! The address is FIPS 205's (its section 4.2): the layer (counted from the bottom), the tree, the
//! type, then three words: the key pair, the chain address or tree height, the hash address or tree
//! index. The types are FIPS 205's (0 to 6), leanVM's WOTS+C encoding (7), then this scheme's
//! surrogate (11).
//!
//! The key derivations, the randomizer and the message digest have no address: each hashes its bytes
//! as they are ([`hash_raw`], [`Midstate::raw`]). Their lengths (44, 93 and 84 bytes) are not those of
//! a tweakable input, which separates them.

use std::cell::Cell;

use crate::*;

/// Bytes of FIPS 205's address `ADRS`, which every tweakable call carries.
pub const ADRS_LEN: usize = 32;
/// Bytes of a tweakable call's input before its payload: `P | ADRS`.
pub const TH_PREFIX_LEN: usize = PUBLIC_PARAM_LEN + ADRS_LEN;

/// Permutations of `Th` with a payload of `payload` bytes.
pub const fn th_permutations(payload: usize) -> u64 {
    keccak::permutations(TH_PREFIX_LEN + payload)
}

// Hash types (the type word of the address), FIPS 205 numbering first.
/// A WOTS+C chain step: the key pair is the leaf, the chain address the chain, the hash address the
/// position the step leaves.
pub const WOTS_HASH: u8 = 0;
/// A one-time leaf, the hash of the 64 chain ends.
pub const WOTS_PK: u8 = 1;
/// A hypertree node: the tree height is the level of the node, the tree index its index.
pub const TREE: u8 = 2;
/// A FORS leaf (tree height 0) or node: the tree height is its height `z`, the tree index
/// `κ 2^(a - z) + j` for node `j` of tree `κ`.
pub const FORS_TREE: u8 = 3;
/// `T_k` over the `k` roots of a FORS instance: the FORS key.
pub const FORS_ROOTS: u8 = 4;
/// The seed derivation of two chain starts, `2t` and `2t + 1`: the chain address is `2t`.
pub const WOTS_PRF: u8 = 5;
/// The seed derivation of the secrets of two sibling FORS leaves, `2u` and `2u + 1` of tree `κ`: the tree
/// index is `κ 2^a + 2u`.
pub const FORS_PRF: u8 = 6;
/// The WOTS+C encoding (leanVM's type 7).
pub const WOTS_ENC: u8 = 7;
// 8 to 10 are unused.
/// A pruned key's surrogate siblings (the kept subtree's position comes from the low bits of `P`);
/// the tree height is the level.
pub const SURROGATE: u8 = 11;

/// The address of a hash call (FIPS 205's `ADRS`): its type, the layer (from the bottom) and the
/// tree, and the three words: the key pair, the chain address or tree height (`word2`), the hash
/// address or tree index (`word3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tweak {
    t: u8,
    layer: u8,
    tree: u32,
    keypair: u32,
    word2: u32,
    word3: u32,
}

/// The address of type `t` with every other field 0.
pub fn tweak(t: u8) -> Tweak {
    Tweak { t, layer: 0, tree: 0, keypair: 0, word2: 0, word3: 0 }
}

impl Tweak {
    /// The same address in tree `tree` of layer `layer` (layers counted from the bottom).
    pub fn at(self, layer: usize, tree: u32) -> Self {
        Self { layer: layer as u8, tree, ..self }
    }

    /// The same address with key pair `keypair`.
    pub fn keypair(self, keypair: u32) -> Self {
        Self { keypair, ..self }
    }

    /// The same address with chain address (or tree height) `word2`.
    pub fn word2(self, word2: u32) -> Self {
        Self { word2, ..self }
    }

    /// The same address with hash address (or tree index) `word3`.
    pub fn word3(self, word3: u32) -> Self {
        Self { word3, ..self }
    }

    /// The same address at chain step `step`: the hash address is the position the step leaves.
    pub fn step(self, step: usize) -> Self {
        self.word3(step as u32)
    }
}

/// FIPS 205's 32-byte address `ADRS` (its section 4.2): `layer:4 | tree:12 | type:4 | keypair:4 |
/// word2:4 | word3:4`, big endian.
pub fn adrs(tw: &Tweak) -> [u8; ADRS_LEN] {
    let mut out = [0u8; ADRS_LEN];
    out[3] = tw.layer;
    out[12..16].copy_from_slice(&tw.tree.to_be_bytes());
    out[19] = tw.t;
    out[20..24].copy_from_slice(&tw.keypair.to_be_bytes());
    out[24..28].copy_from_slice(&tw.word2.to_be_bytes());
    out[28..32].copy_from_slice(&tw.word3.to_be_bytes());
    out
}

/// A hasher that has absorbed `P | ADRS`.
fn start(pp: &PublicParam, tw: &Tweak) -> keccak::Hasher {
    #[cfg(test)]
    ADDRESSES.with(|log| {
        if let Some(log) = log.borrow_mut().as_mut() {
            log.push(adrs(tw));
        }
    });
    let mut hasher = keccak::Hasher::new();
    hasher.update(pp).update(&adrs(tw));
    hasher
}

thread_local! {
    static PERMUTATIONS: Cell<u64> = const { Cell::new(0) };
}

/// Keccak-f permutations this thread has spent in [`th`], [`th_pair`], [`th_digests`], [`Midstate`]
/// and [`hash_raw`].
pub fn permutations() -> u64 {
    PERMUTATIONS.with(Cell::get)
}

/// Counts the hash of `len` bytes.
fn count(len: usize) {
    count_blocks(keccak::permutations(len));
}

fn count_blocks(n: u64) {
    PERMUTATIONS.with(|c| c.set(c.get() + n));
}

/// `Th(P, tw, payload)`, untruncated.
fn th_full(pp: &PublicParam, tw: &Tweak, parts: &[&[u8]]) -> [u8; 32] {
    count(TH_PREFIX_LEN + parts.iter().map(|p| p.len()).sum::<usize>());
    let mut hasher = start(pp, tw);
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize()
}

/// Two secrets for one derivation (two WOTS+C chain starts, or two sibling FORS leaves): the two 16-byte
/// halves of the untruncated hash of `P | ADRS | payload`.
pub fn th_pair(pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> [Digest; 2] {
    let out = th_full(pp, tw, &[payload]);
    [out[..N].try_into().unwrap(), out[N..].try_into().unwrap()]
}

/// `Th(P, tw, payload)`: Keccak-256 of `P | ADRS | payload`, truncated.
pub fn th(pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> Digest {
    th_full(pp, tw, &[payload])[..N].try_into().unwrap()
}

/// `Th` over a concatenation of digests: a Merkle node or a one-time leaf.
pub fn th_digests(pp: &PublicParam, tw: &Tweak, values: &[Digest]) -> Digest {
    let parts: Vec<&[u8]> = values.iter().map(|v| &v[..]).collect();
    th_full(pp, tw, &parts)[..N].try_into().unwrap()
}

/// The sponge after a fixed part, for inputs that differ only in a tail of `tail` bytes that follows:
/// `P | ADRS | message` before the encoding's counter, `P | root | m` before a digest call's
/// `BE32(i) | R`. Every whole block of the fixed part is permuted here, once, and each
/// [`Midstate::finish`] pays for the rest and the padding: one permutation (the tail must fit, with a
/// byte of padding, the block where the fixed part ends).
#[derive(Clone)]
pub struct Midstate {
    hasher: keccak::Hasher,
    /// The end of the fixed part that is not a whole block, in bytes.
    rest: usize,
    tail: usize,
}

impl Midstate {
    /// A tweakable input, `P | ADRS | fixed`.
    pub fn new(pp: &PublicParam, tw: &Tweak, fixed: &[u8], tail: usize) -> Self {
        Self::absorb(start(pp, tw), TH_PREFIX_LEN, &[fixed], tail)
    }

    /// An input without an address, the parts of `fixed` one after the other.
    pub fn raw(fixed: &[&[u8]], tail: usize) -> Self {
        Self::absorb(keccak::Hasher::new(), 0, fixed, tail)
    }

    fn absorb(mut hasher: keccak::Hasher, absorbed: usize, fixed: &[&[u8]], tail: usize) -> Self {
        assert!(tail > 0);
        for part in fixed {
            hasher.update(part);
        }
        let len = absorbed + fixed.iter().map(|p| p.len()).sum::<usize>();
        let rest = len % keccak::RATE;
        assert_eq!(keccak::permutations(rest + tail), 1, "a tail longer than a block");
        count_blocks((len / keccak::RATE) as u64);
        Self { hasher, rest, tail }
    }

    /// The untruncated 32-byte hash of the input completed by `tail`, of the length given to [`Midstate::new`].
    pub fn finish(&self, tail: &[u8]) -> [u8; 32] {
        assert_eq!(tail.len(), self.tail);
        count(self.rest + tail.len());
        let mut hasher = self.hasher.clone();
        hasher.update(tail);
        hasher.finalize()
    }
}

/// Keccak-256 of an input without an address (the key derivations, the randomizer, the digest
/// calls), the parts one after the other, untruncated, counted.
pub fn hash_raw(parts: &[&[u8]]) -> [u8; 32] {
    count(parts.iter().map(|p| p.len()).sum());
    let mut hasher = keccak::Hasher::new();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize()
}

#[cfg(test)]
thread_local! {
    /// In tests, when set, the address of every hash call, in order ([`addresses_of`]).
    static ADDRESSES: std::cell::RefCell<Option<Vec<[u8; ADRS_LEN]>>> = const { std::cell::RefCell::new(None) };
}

/// In tests: runs `f` and returns the address of every hash call it made, in order.
#[cfg(test)]
pub(crate) fn addresses_of(f: impl FnOnce()) -> Vec<[u8; ADRS_LEN]> {
    ADDRESSES.with(|log| *log.borrow_mut() = Some(Vec::new()));
    f();
    ADDRESSES.with(|log| log.borrow_mut().take().unwrap())
}

/// In tests, a point from which to measure: the permutations the cost model counts ([`permutations`])
/// and those Keccak-256 actually computes (its `count` feature), which must agree.
#[cfg(test)]
pub(crate) struct Counted {
    model: u64,
    computed: u64,
}

#[cfg(test)]
impl Counted {
    pub(crate) fn start() -> Self {
        Self { model: permutations(), computed: keccak::computed() }
    }

    /// The permutations counted since `start`, after checking that as many were computed.
    pub(crate) fn spent(&self) -> u64 {
        self.spent_besides(0)
    }

    /// The same, when `uncounted` more permutations were computed outside the cost model.
    pub(crate) fn spent_besides(&self, uncounted: u64) -> u64 {
        let model = permutations() - self.model;
        assert_eq!(keccak::computed() - self.computed, model + uncounted, "permutations computed vs counted");
        model
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bytes hashed for `Th(P, tw, payload)`.
    fn raw_input(pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> Vec<u8> {
        [&pp[..], &adrs(tw), payload].concat()
    }

    /// Pins the byte layout of the address (FIPS 205's `ADRS`) and of a hash input.
    #[test]
    fn address_layout() {
        let tw = tweak(FORS_TREE).at(2, 0x0a0b0c0d).keypair(0x89abcdef).word2(0x123456).step(5);
        assert_eq!(adrs(&tw), [
            0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0x0a, 0x0b, 0x0c, 0x0d, 0, 0, 0, FORS_TREE, 0x89, 0xab, 0xcd, 0xef,
            0, 0x12, 0x34, 0x56, 0, 0, 0, 5,
        ]);
        let pp: PublicParam = std::array::from_fn(|i| i as u8 + 1);
        let payload = [9u8; N];
        let input = raw_input(&pp, &tw, &payload);
        assert_eq!(input.len(), 16 + 32 + N);
        assert_eq!(th(&pp, &tw, &payload)[..], keccak::hash(&input)[..N]);
    }

    /// The costs of the calls the scheme makes: a chain step or FORS leaf, a node, an encoding, a seed
    /// derivation, `T_k` over 24 roots, a one-time leaf (FORS.md: 64, 80, 68, 80, 432 and 1,072 bytes
    /// with the 48-byte prefix `P | ADRS`).
    #[test]
    fn call_costs() {
        let pp = [1; PUBLIC_PARAM_LEN];
        for (payload, cost) in [(16, 1), (32, 1), (20, 1), (32, 1), (384, 4), (1024, 8)] {
            assert_eq!(th_permutations(payload), cost, "{payload} bytes");
            let before = Counted::start();
            th(&pp, &tweak(WOTS_PK), &vec![3u8; payload]);
            assert_eq!(before.spent(), cost, "{payload} bytes");
        }
    }

    /// A midstate gives the same hash as one pass over the fixed part and the tail, and pays for each
    /// whole block once, whether the fixed part ends on a block boundary or early in a block, and a
    /// try costs one permutation.
    #[test]
    fn midstate_matches_one_pass() {
        let pp: PublicParam = std::array::from_fn(|i| 3 * i as u8);
        let tw = tweak(WOTS_ENC).word3(1);
        for fixed_len in [keccak::RATE - TH_PREFIX_LEN, 2 * keccak::RATE - TH_PREFIX_LEN - 32, N] {
            let (fixed, tail) = (vec![7u8; fixed_len], [9u8; COUNTER_LEN]);
            let expected = keccak::hash(&[raw_input(&pp, &tw, &fixed), tail.to_vec()].concat());
            let before = Counted::start();
            let state = Midstate::new(&pp, &tw, &fixed, tail.len());
            assert_eq!(before.spent(), ((TH_PREFIX_LEN + fixed_len) / keccak::RATE) as u64);
            for _ in 0..3 {
                let before = Counted::start();
                assert_eq!(state.finish(&tail), expected);
                assert_eq!(before.spent(), 1, "one permutation per tail");
            }
        }
    }

    /// A raw input costs its bytes as they are: the 84-byte digest call, the 93-byte randomizer and
    /// the 44-byte derivations are one permutation each.
    #[test]
    fn raw_costs() {
        for len in [84usize, 93, 44] {
            let data = vec![5u8; len];
            let expected = keccak::hash(&data);
            let before = Counted::start();
            let out = hash_raw(&[&data[..10], &data[10..]]);
            assert_eq!(before.spent(), 1, "{len} bytes");
            assert_eq!(out, expected);
        }
    }
}
