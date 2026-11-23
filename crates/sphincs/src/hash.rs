//! `Th` over the three hash functions, the address that names every hash call, and the compression
//! counter.
//!
//! Every call hashes `P | ADRSc | payload`, after FIPS 205 (SLH-DSA): the 16-byte public parameter `P`
//! (FIPS 205's `PK.seed`), then FIPS 205's 22-byte compressed address `ADRSc`, then the payload.
//!
//! - Keccak-256: `P | ADRSc | payload` inline; `n` bytes cost `n / 136 + 1` permutations. FIPS 205's
//!   SHAKE instance hashes the full 32-byte address `ADRS`, as the FORS variant does
//!   (scripts/scheme.py, formal/sphincs/FORS); the forest takes the compressed one so that a forest
//!   WOTS-key leaf, `P | ADRSc` and 96 bytes, is 134 bytes: one permutation, not two.
//! - SHA-256: FIPS 205's SHA2 instance: `P` alone in its own zero-padded 64-byte block, compressed once
//!   by [`Pp::new`] (once per key for the signer, once per verification for the verifier), then
//!   `ADRSc | payload`; a call costs `ceil((n + 9) / 64)` compressions for its `n` bytes after that
//!   block, the 9 being the padding byte and the length.
//! - BLAKE2s-256 (no FIPS 205 instance): the SHA2 instance's layout, `P` in a cached block, then
//!   `ADRSc | payload`; `n` bytes after the block cost `ceil(n / 64)` compressions (no padding byte),
//!   so `ADRSc | left | right` (54 bytes) is one block.
//!
//! The address is FIPS 205's (its section 4.2): the layer (counted from the bottom), the tree, the
//! type, then three words: the key pair, the chain address or tree height, the hash address or tree
//! index. `ADRSc` (its section 11.2) keeps the low byte of the layer and of the type and the low 8
//! bytes of the tree, big endian. The types are FIPS 205's (0 to 6), leanVM's WOTS+C encoding (7), then
//! this scheme's own.

use std::cell::Cell;

use crate::*;

/// Bytes of FIPS 205's compressed address (its SHA2 instance), which every hash call here carries.
pub const ADRSC_LEN: usize = 22;

// Hash types (the type word of the address), FIPS 205 numbering first.
/// A WOTS+C chain step: the key pair is the leaf, the chain address the chain, the hash address the
/// position the step leaves.
pub const WOTS_HASH: u8 = 0;
/// A one-time leaf, the hash of the 64 chain ends.
pub const WOTS_PK: u8 = 1;
/// A hypertree node: the tree height is the level of the node, the tree index its index.
pub const TREE: u8 = 2;
// FIPS 205's FORS_TREE (3) and FORS_ROOTS (4) are used by the FORS variant only (scripts/scheme.py,
// formal/sphincs/FORS), FORS_PRF (6) too.
/// The seed derivation of two chain starts, `2t` and `2t + 1`: the chain address is `2t`.
pub const WOTS_PRF: u8 = 5;
/// The WOTS+C encoding (leanVM's type 7).
pub const WOTS_ENC: u8 = 7;
pub const PARAMETER: u8 = 8;
pub const RANDOMIZER: u8 = 9;
pub const MSG: u8 = 10;
/// A pruned key's surrogate siblings (the kept subtree's position comes from the low bits of `P`);
/// the tree height is the level.
pub const SURROGATE: u8 = 11;
// The forest: seed derivation, chains, child leaves, sub-tree nodes, super-children, top-tree nodes.
// Their addresses are the instance's, the (tree, key pair) of the bottom WOTS+C key that signs its
// key, with the packed position in the chain-address word and a chain step in the hash-address word.
pub const FOREST_PRF: u8 = 12;
pub const FCHAIN: u8 = 13;
pub const CHILD_LEAF: u8 = 14;
pub const SUB_NODE: u8 = 15;
pub const SUPER_CHILD: u8 = 16;
pub const TOP_NODE: u8 = 17;
// No type hashes the forest key: the encoding absorbs its nodes (two per coordinate).

/// The hash function of a configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HashFn {
    Keccak256,
    Blake2s,
    Sha256,
}

impl HashFn {
    pub const ALL: [HashFn; 3] = [HashFn::Keccak256, HashFn::Blake2s, HashFn::Sha256];

    /// Bytes of a block: what one compression (one Keccak-f permutation) absorbs.
    pub const fn block(self) -> usize {
        match self {
            HashFn::Keccak256 => keccak::RATE,
            HashFn::Blake2s => blake2s::BLOCK,
            HashFn::Sha256 => sha256::BLOCK,
        }
    }

    /// Whether `P` is alone in a zero-padded first block, compressed once per key (SHA-256, BLAKE2s).
    pub const fn caches_p(self) -> bool {
        !matches!(self, HashFn::Keccak256)
    }

    /// Bytes of a call's input that are hashed per call before its payload: `P | ADRSc`, or `ADRSc`
    /// alone after the cached block of `P`.
    pub const fn prefix(self) -> usize {
        if self.caches_p() { ADRSC_LEN } else { PUBLIC_PARAM_LEN + ADRSC_LEN }
    }

    /// Compressions of a call whose input after the cached part is `len` bytes.
    pub const fn cost(self, len: usize) -> u64 {
        match self {
            HashFn::Keccak256 => keccak::permutations(len),
            HashFn::Blake2s => blake2s::compressions(len),
            HashFn::Sha256 => sha256::compressions(len),
        }
    }

    /// Compressions of `Th` with a payload of `payload` bytes.
    pub const fn call(self, payload: usize) -> u64 {
        self.cost(self.prefix() + payload)
    }

    /// Zero bytes between a payload's fixed part of `fixed` bytes and a `tail` that changes from one
    /// try to the next (the digest's randomizer, the encoding's counter), so that the tail never
    /// straddles two blocks: none when the tail (and SHA-256's padding) fits in the block where the
    /// fixed part ends, else up to the end of that block. A try then costs one compression, and the
    /// whole input as many as without them. Nonzero for the digest with BLAKE2s and SHA-256 (10 bytes:
    /// `ADRSc | m` is 54 bytes after the block of `P`) and for the encoding of a forest key of 7
    /// coordinates with SHA-256 (10 bytes too), zero otherwise.
    /// The tail must fit one block with the hash's padding (the scheme's are 4 and 16 bytes).
    pub const fn tail_pad(self, fixed: usize, tail: usize) -> usize {
        let rest = (self.prefix() + fixed) % self.block();
        if self.cost(rest + tail) == 1 { 0 } else { self.block() - rest }
    }

    /// Compressions of `Th` with a payload of `fixed` bytes, the tail pad and `tail` bytes.
    pub const fn call_with_tail(self, fixed: usize, tail: usize) -> u64 {
        self.call(fixed + self.tail_pad(fixed, tail) + tail)
    }

    pub const fn name(self) -> &'static str {
        match self {
            HashFn::Keccak256 => "Keccak-256",
            HashFn::Blake2s => "BLAKE2s",
            HashFn::Sha256 => "SHA-256",
        }
    }
}

/// The public parameter of a key with its hash function, and the state after `P`: for SHA-256 and
/// BLAKE2s after the zero-padded block of `P`, compressed once.
#[derive(Clone)]
pub struct Pp {
    hash: HashFn,
    bytes: PublicParam,
    state: Hasher,
}

impl Pp {
    pub fn new(hash: HashFn, bytes: PublicParam) -> Self {
        let mut state = match hash {
            HashFn::Keccak256 => Hasher::Keccak(keccak::Hasher::new()),
            HashFn::Blake2s => Hasher::Blake2s(blake2s::Hasher::new()),
            HashFn::Sha256 => Hasher::Sha256(sha256::Hasher::new()),
        };
        if hash.caches_p() {
            let mut block = [0u8; 64];
            block[..PUBLIC_PARAM_LEN].copy_from_slice(&bytes);
            state.update(&block);
            state.flush();
            count_blocks(1);
        } else {
            state.update(&bytes);
        }
        Self { hash, bytes, state }
    }

    pub fn hash(&self) -> HashFn {
        self.hash
    }

    pub fn bytes(&self) -> PublicParam {
        self.bytes
    }
}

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

/// FIPS 205's 22-byte compressed address `ADRSc` (its section 11.2): `layer:1 | tree:8 | type:1 |
/// keypair:4 | word2:4 | word3:4`, big endian. The full `ADRS` widens the layer and the type to 4 bytes
/// and the tree to 12.
pub fn adrs_c(tw: &Tweak) -> [u8; ADRSC_LEN] {
    let mut out = [0u8; ADRSC_LEN];
    out[0] = tw.layer;
    out[5..9].copy_from_slice(&tw.tree.to_be_bytes());
    out[9] = tw.t;
    out[10..14].copy_from_slice(&tw.keypair.to_be_bytes());
    out[14..18].copy_from_slice(&tw.word2.to_be_bytes());
    out[18..22].copy_from_slice(&tw.word3.to_be_bytes());
    out
}


/// Streaming state of one of the three hashes (a Keccak sponge is larger than the others; the
/// states are short-lived).
#[allow(clippy::large_enum_variant)]
#[derive(Clone)]
enum Hasher {
    Keccak(keccak::Hasher),
    Blake2s(blake2s::Hasher),
    Sha256(sha256::Hasher),
}

impl Hasher {
    fn update(&mut self, data: &[u8]) -> &mut Self {
        match self {
            Hasher::Keccak(h) => {
                h.update(data);
            }
            Hasher::Blake2s(h) => {
                h.update(data);
            }
            Hasher::Sha256(h) => {
                h.update(data);
            }
        }
        self
    }

    /// Compresses a full buffered block before more input: Keccak and SHA-256 already have, BLAKE2s
    /// waits for more input.
    fn flush(&mut self) {
        if let Hasher::Blake2s(h) = self {
            h.flush();
        }
    }

    fn finalize(&self) -> [u8; 32] {
        match self {
            Hasher::Keccak(h) => h.finalize(),
            Hasher::Blake2s(h) => h.finalize(),
            Hasher::Sha256(h) => h.finalize(),
        }
    }
}

/// A hasher that has absorbed `P | address`.
fn start(pp: &Pp, tw: &Tweak) -> Hasher {
    #[cfg(test)]
    ADDRESSES.with(|log| {
        if let Some(log) = log.borrow_mut().as_mut() {
            log.push(adrs_c(tw));
        }
    });
    let mut hasher = pp.state.clone();
    hasher.update(&adrs_c(tw));
    hasher
}

thread_local! {
    static COMPRESSIONS: Cell<u64> = const { Cell::new(0) };
}

/// Compressions (Keccak-f permutations for Keccak-256) this thread has spent in [`th`],
/// [`th_pair`], [`th_digests`], [`Midstate`] and [`Pp::new`].
pub fn compressions() -> u64 {
    COMPRESSIONS.with(Cell::get)
}

fn count_blocks(n: u64) {
    COMPRESSIONS.with(|c| c.set(c.get() + n));
}

/// `Th(P, tw, payload)`, untruncated.
fn th_full(pp: &Pp, tw: &Tweak, parts: &[&[u8]]) -> [u8; 32] {
    let len: usize = parts.iter().map(|p| p.len()).sum();
    count_blocks(pp.hash.call(len));
    let mut hasher = start(pp, tw);
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize()
}

/// `Th(P, tw, payload)`: the hash of `P | ADRS | payload`, truncated.
pub fn th(pp: &Pp, tw: &Tweak, payload: &[u8]) -> Digest {
    th_full(pp, tw, &[payload])[..N].try_into().unwrap()
}

/// Two secrets for one hash: the two 16-byte halves of the untruncated hash of `P | address | payload`.
pub fn th_pair(pp: &Pp, tw: &Tweak, payload: &[u8]) -> [Digest; 2] {
    let out = th_full(pp, tw, &[payload]);
    [out[..N].try_into().unwrap(), out[N..].try_into().unwrap()]
}

/// `Th` over a concatenation of digests: a Merkle node or a one-time leaf.
pub fn th_digests(pp: &Pp, tw: &Tweak, values: &[Digest]) -> Digest {
    let parts: Vec<&[u8]> = values.iter().map(|v| &v[..]).collect();
    th_full(pp, tw, &parts)[..N].try_into().unwrap()
}

/// The state after the whole blocks of `P | ADRSc | fixed | pad`, for inputs that differ only in a
/// tail of `tail` bytes that follows, the pad being [`HashFn::tail_pad`]. Every whole block of the fixed
/// part is compressed here, once, and each [`Midstate::finish`] pays for the rest and the padding: one
/// compression.
#[derive(Clone)]
pub struct Midstate {
    hasher: Hasher,
    hash: HashFn,
    /// The end of the fixed part that is not a whole block, in bytes.
    rest: usize,
    tail: usize,
}

impl Midstate {
    pub fn new(pp: &Pp, tw: &Tweak, fixed: &[u8], tail: usize) -> Self {
        assert!(tail > 0);
        let pad = pp.hash.tail_pad(fixed.len(), tail);
        let mut hasher = start(pp, tw);
        hasher.update(fixed);
        hasher.update(&[0u8; keccak::RATE][..pad]);
        hasher.flush();
        let len = pp.hash.prefix() + fixed.len() + pad;
        let block = pp.hash.block();
        assert_eq!(pp.hash.cost(len % block + tail), 1, "a tail longer than a block");
        count_blocks((len / block) as u64);
        Self { hasher, hash: pp.hash, rest: len % block, tail }
    }

    /// The untruncated 32-byte hash of the input completed by `tail`, of the length given to [`Midstate::new`].
    pub fn finish(&self, tail: &[u8]) -> [u8; 32] {
        assert_eq!(tail.len(), self.tail);
        count_blocks(self.hash.cost(self.rest + tail.len()));
        let mut hasher = self.hasher.clone();
        hasher.update(tail);
        hasher.finalize()
    }
}

/// One-shot hash of `data` with `hash`, for the configured seed and tests (not counted).
pub fn hash_bytes(hash: HashFn, data: &[u8]) -> [u8; 32] {
    match hash {
        HashFn::Keccak256 => keccak::hash(data),
        HashFn::Blake2s => blake2s::hash(data),
        HashFn::Sha256 => sha256::hash(data),
    }
}

#[cfg(test)]
thread_local! {
    /// In tests, when set, the address of every hash call, in order ([`addresses_of`]).
    static ADDRESSES: std::cell::RefCell<Option<Vec<[u8; ADRSC_LEN]>>> = const { std::cell::RefCell::new(None) };
}

/// In tests: runs `f` and returns the address of every hash call it made, in order.
#[cfg(test)]
pub(crate) fn addresses_of(f: impl FnOnce()) -> Vec<[u8; ADRSC_LEN]> {
    ADDRESSES.with(|log| *log.borrow_mut() = Some(Vec::new()));
    f();
    ADDRESSES.with(|log| log.borrow_mut().take().unwrap())
}

/// In tests, a point from which to measure: the compressions the cost model counts ([`compressions`])
/// and those the three hashes actually compute (their `count` feature), which must agree.
#[cfg(test)]
pub(crate) struct Counted {
    model: u64,
    computed: u64,
}

#[cfg(test)]
impl Counted {
    pub(crate) fn start() -> Self {
        Self { model: compressions(), computed: Self::computed() }
    }

    fn computed() -> u64 {
        keccak::computed() + blake2s::computed() + sha256::computed()
    }

    /// The compressions counted since `start`, after checking that the hashes computed as many.
    pub(crate) fn spent(&self) -> u64 {
        self.spent_besides(0)
    }

    /// The same, when the hashes also computed `uncounted` compressions outside the cost model.
    pub(crate) fn spent_besides(&self, uncounted: u64) -> u64 {
        let model = compressions() - self.model;
        assert_eq!(Self::computed() - self.computed, model + uncounted, "compressions computed vs counted");
        model
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bytes each hash actually hashes for `Th(P, tw, payload)`.
    fn raw_input(hash: HashFn, pp: &PublicParam, tw: &Tweak, payload: &[u8]) -> Vec<u8> {
        let mut input = pp.to_vec();
        if hash.caches_p() {
            input.resize(64, 0);
        }
        input.extend_from_slice(&adrs_c(tw));
        input.extend_from_slice(payload);
        input
    }

    /// Pins the byte layout of the address (FIPS 205's `ADRSc`) and of a hash input for each hash.
    #[test]
    fn address_layout() {
        let tw = tweak(SUB_NODE).at(2, 0x0a0b0c0d).keypair(0x89abcdef).word2(0x123456).step(5);
        assert_eq!(adrs_c(&tw), [
            2, 0, 0, 0, 0, 0x0a, 0x0b, 0x0c, 0x0d, SUB_NODE, 0x89, 0xab, 0xcd, 0xef, 0, 0x12, 0x34, 0x56, 0, 0, 0, 5,
        ]);
        let bytes: PublicParam = std::array::from_fn(|i| i as u8 + 1);
        let payload = [9u8; N];
        for hash in HashFn::ALL {
            let pp = Pp::new(hash, bytes);
            let input = raw_input(hash, &bytes, &tw, &payload);
            assert_eq!(input.len(), if hash.caches_p() { 64 + 22 + N } else { 16 + 22 + N });
            assert_eq!(th(&pp, &tw, &payload)[..], hash_bytes(hash, &input)[..N], "{hash:?}");
        }
    }

    /// The costs of the calls the scheme makes, per hash: a chain step, a node, a forest WOTS leaf,
    /// a super-child, a one-time leaf. With Keccak-256 the forest WOTS leaf, `P | ADRSc` and 96 bytes,
    /// is 134 bytes: one permutation (two with the full 32-byte `ADRS`).
    #[test]
    fn call_costs() {
        let costs = |hash: HashFn| [16, 32, 96, 64, 1024].map(|payload| hash.call(payload));
        assert_eq!(costs(HashFn::Keccak256), [1, 1, 1, 1, 8]);
        assert_eq!(costs(HashFn::Blake2s), [1, 1, 2, 2, 17]);
        assert_eq!(costs(HashFn::Sha256), [1, 1, 2, 2, 17]);
        for hash in HashFn::ALL {
            let before = Counted::start();
            let pp = Pp::new(hash, [1; PUBLIC_PARAM_LEN]);
            assert_eq!(before.spent(), hash.caches_p() as u64, "the block of P, {hash:?}");
            for (payload, cost) in [16usize, 32, 96, 64, 1024].into_iter().zip(costs(hash)) {
                let before = Counted::start();
                th(&pp, &tweak(WOTS_PK), &vec![3u8; payload]);
                assert_eq!(before.spent(), cost, "{hash:?}, {payload} bytes");
            }
        }
    }

    /// A midstate gives the same hash as one pass over the fixed part, the tail pad and the tail, and
    /// pays for each whole block once, whether the fixed part ends on a block boundary, early in a
    /// block (no pad) or too late for the tail (zero bytes up to the block's end), and a try costs
    /// one compression; the pad does not change the cost of the whole input.
    #[test]
    fn midstate_matches_one_pass() {
        let bytes: PublicParam = std::array::from_fn(|i| 3 * i as u8);
        let tw = tweak(MSG).word3(1);
        for hash in HashFn::ALL {
            let pp = Pp::new(hash, bytes);
            let block = hash.block();
            for (fixed_len, pad) in [(block - hash.prefix(), 0), (2 * block - hash.prefix() - 32, 0), (block - hash.prefix() - 8, 8)] {
                assert_eq!(hash.tail_pad(fixed_len, 16), pad, "{hash:?}, {fixed_len} bytes");
                assert_eq!(hash.call_with_tail(fixed_len, 16), hash.call(fixed_len + 16), "{hash:?}");
                let (fixed, tail) = (vec![7u8; fixed_len], [9u8; 16]);
                let padded = [fixed.clone(), vec![0; pad]].concat();
                let input = [raw_input(hash, &bytes, &tw, &padded), tail.to_vec()].concat();
                let before = Counted::start();
                let state = Midstate::new(&pp, &tw, &fixed, tail.len());
                assert_eq!(before.spent(), (fixed_len + pad + hash.prefix()) as u64 / block as u64);
                let expected = hash_bytes(hash, &input);
                for _ in 0..3 {
                    let before = Counted::start();
                    assert_eq!(state.finish(&tail), expected, "{hash:?}");
                    assert_eq!(before.spent(), 1, "one compression per tail, {hash:?}");
                }
            }
        }
    }
}
