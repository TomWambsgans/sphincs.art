//! The XMSS layers, the message digest, and `Gen`, `Sign`, `Ver`.
//!
//! A pruned key has one tree of height `h`; it keeps one subtree of height `b` and replaces the
//! `h - b` siblings above it by pseudorandom surrogate nodes, and the signer grinds its randomizer
//! until the leaf index lands in the kept subtree. A full key is the pruned key with `b = h`. The
//! attempts `R_0 + i * delta` step by a secret odd `delta`, so a signature does not tell which
//! randomizers were rejected before it.
//!
//! A layered key is a hypertree: the index `idx` names a leaf of the bottom layer, and at each layer
//! a WOTS+C key signs the message of the layer below (the FORS key at the bottom, the root of the
//! tree below above it). The key builds the top layer only; the signer builds the trees below on the
//! way, and takes `R_0` as the randomizer.
//!
//! The key derivations, the randomizer and the digest have no address, after leanVM's leanSPHINCS
//! (FIPS 205's `slh_keygen_internal`, `PRF_msg` and `H_msg`): `P` and `SK.prf` from the seed `S`, `R_0`
//! from `SK.prf`, the message and `P`, and the digest from `P | root | m` and `R` in counter mode, the
//! index first.
//!
//! Layers are counted from the bottom. At layer `l`, index `idx` is at position `e = idx >> below(l)`
//! across the layer's trees: tree `e >> h_l` and leaf `e mod 2^(h_l)` in it ([`OtsKey`]). An address
//! carries the layer and the tree, and the leaf or the node index inside the tree.

use crate::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PublicKey {
    pub root: Digest,
    pub public_param: PublicParam,
}

impl PublicKey {
    /// `P | root`, FIPS 205's `PK.seed | PK.root`.
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0u8; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.public_param);
        out[N..].copy_from_slice(&self.root);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self { public_param: bytes[..N].try_into().unwrap(), root: bytes[N..].try_into().unwrap() }
    }
}

/// What a signature carries for one layer: the WOTS+C counter, the 64 chain values and the path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerSignature {
    pub counter: u32,
    pub wots: [Digest; V],
    pub path: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub randomizer: Randomizer,
    pub fors: ForsOpening,
    /// Bottom layer first.
    pub layers: Vec<LayerSignature>,
}

impl Signature {
    /// The randomizer, the FORS openings (per tree the secret, then the path), then each layer from
    /// the bottom up: its counter (big endian), chain values and path. leanVM's layout.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.randomizer);
        for tree in &self.fors {
            out.extend_from_slice(&tree.secret);
            for node in &tree.path {
                out.extend_from_slice(node);
            }
        }
        for layer in &self.layers {
            out.extend_from_slice(&layer.counter.to_be_bytes());
            for value in &layer.wots {
                out.extend_from_slice(value);
            }
            for node in &layer.path {
                out.extend_from_slice(node);
            }
        }
        out
    }

    pub fn from_bytes(cfg: &Config, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != cfg.sig_size() {
            return None;
        }
        let mut at = 0;
        let mut take = |len: usize| {
            at += len;
            &bytes[at - len..at]
        };
        let randomizer = take(RANDOMIZER_LEN).try_into().unwrap();
        let fors: ForsOpening = (0..cfg.k())
            .map(|_| ForsTreeOpening {
                secret: take(N).try_into().unwrap(),
                path: (0..cfg.a()).map(|_| take(N).try_into().unwrap()).collect(),
            })
            .collect();
        let layers = cfg
            .layers()
            .iter()
            .map(|&height| LayerSignature {
                counter: u32::from_be_bytes(take(COUNTER_LEN).try_into().unwrap()),
                wots: std::array::from_fn(|_| take(N).try_into().unwrap()),
                path: (0..height).map(|_| take(N).try_into().unwrap()).collect(),
            })
            .collect();
        Some(Self { randomizer, fors, layers })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VerifyError {
    /// The FORS opening, the layers or a path do not have the configuration's lengths.
    Malformed,
    /// A counter does not encode its message into a codeword.
    InadmissibleEncoding,
    RootMismatch,
}

/// The scheme's tag, hashed before the seed and the context of the randomizer's framing.
pub const SEED_TAG: &[u8] = b"leanSPHINCS";

/// Bytes of one digest call, `P | root | m | BE32(i) | R`.
pub const DIGEST_INPUT_LEN: usize = DIGEST_FIXED_LEN + DIGEST_TAIL_LEN;
/// Bytes every digest call of a message shares, `P | root | m`.
pub const DIGEST_FIXED_LEN: usize = PUBLIC_PARAM_LEN + N + MESSAGE_LEN;
/// Bytes of a call after them, `BE32(i) | R`.
pub const DIGEST_TAIL_LEN: usize = 4 + RANDOMIZER_LEN;

/// The digest calls of a message before their tails: `P | root | m` absorbed once, then each call
/// `BE32(i) | R` costs one permutation.
pub fn digest_state(pk: &PublicKey, m: &Message) -> Midstate {
    Midstate::raw(&[&pk.public_param, &pk.root, m], DIGEST_TAIL_LEN)
}

/// Call `i` of the digest of randomizer `rho`, `H(P | root | m | BE32(i) | R)`, whole.
pub fn digest_call(state: &Midstate, i: u32, rho: &Randomizer) -> [u8; 32] {
    state.finish(&[&i.to_be_bytes()[..], rho].concat())
}

/// `H_msg(R, P, root, m)` in counter mode: the calls `H(P | root | m | BE32(i) | R)`, whole, call 0
/// first, of which the first [`Config::digest_bytes`] are the digest. The randomizer comes last, so
/// every call of a message shares its first 64 bytes, and the message is not framed.
pub fn h_msg(cfg: &Config, state: &Midstate, rho: &Randomizer) -> Vec<u8> {
    (0..cfg.digest_calls() as u32).flat_map(|i| digest_call(state, i, rho)).collect()
}

/// The index alone, from the first `TB + LB` bytes of the digest: the bottom layer's tree, then its
/// leaf, each a big-endian integer cut to its bits. Call 0 holds them, so a grinding attempt computes
/// that call only.
pub fn digest_index(cfg: &Config, digest: &[u8]) -> u64 {
    let (_, tb, lb) = cfg.digest_parts();
    let bottom = cfg.layers()[0];
    let int = |bytes: &[u8], bits: usize| bytes.iter().fold(0u64, |v, &b| v << 8 | u64::from(b)) & ((1 << bits) - 1);
    int(&digest[..tb], cfg.h() - bottom) << bottom | int(&digest[tb..tb + lb], bottom)
}

/// The index and the FORS leaves a digest spells: the index first ([`digest_index`], the tree then
/// the leaf), then the `MD` bytes of the leaves, `a` bits a tree, most significant first (FIPS 205's
/// `base_2b`). FIPS 205's Algorithm 19 has the same fields with the leaves first; here the index leads
/// so that grinding reads one call.
pub fn digest_fields(cfg: &Config, digest: &[u8]) -> (u64, Vec<usize>) {
    let (_, tb, lb) = cfg.digest_parts();
    let a = cfg.a();
    let from = 8 * (tb + lb);
    let bit = |p: usize| usize::from(digest[p / 8] >> (7 - p % 8) & 1);
    let leaves = (0..cfg.k()).map(|c| (0..a).fold(0, |v, j| v << 1 | bit(from + a * c + j))).collect();
    (digest_index(cfg, digest), leaves)
}

/// The message digest read as the index and the FORS leaves.
pub fn message_digest(cfg: &Config, pk: &PublicKey, rho: &Randomizer, m: &Message) -> (u64, Vec<usize>) {
    digest_fields(cfg, &h_msg(cfg, &digest_state(pk, m), rho))
}

/// The node `j` of level `level` (counted from the one-time leaves) of tree `tree` at layer `layer`.
pub fn xmss_node(pp: &PublicParam, layer: usize, tree: u32, level: usize, j: u64, left: &Digest, right: &Digest) -> Digest {
    th_digests(pp, &tweak(TREE).at(layer, tree).word2(level as u32).word3(j as u32), &[*left, *right])
}

/// A tree of one layer: its kept subtree's levels and the surrogates above it.
#[derive(Clone, Debug)]
pub struct XmssTree {
    height: usize,
    /// Height of the kept subtree; `b = height` keeps the whole tree.
    b: usize,
    /// The first leaf of the kept subtree.
    start: u64,
    /// The kept subtree, level 0 being its `2^b` leaves.
    levels: Vec<Vec<Digest>>,
    /// The siblings of the path at levels `b..height`, surrogates (no secret below them).
    surrogates: Vec<Digest>,
    root: Digest,
}

impl XmssTree {
    /// `start` must be a multiple of `2^b`.
    pub fn from_leaves(
        pp: &PublicParam, layer: usize, tree: u32, height: usize, b: usize, start: u64, leaves: Vec<Digest>,
        surrogates: Vec<Digest>,
    ) -> Self {
        assert!(b <= height && start.is_multiple_of(1 << b));
        assert_eq!(leaves.len(), 1 << b);
        assert_eq!(surrogates.len(), height - b);
        let mut levels = vec![leaves];
        for level in 1..=b {
            let below = &levels[level - 1];
            let first = start >> level;
            let up = (0..below.len() / 2)
                .map(|j| xmss_node(pp, layer, tree, level, first + j as u64, &below[2 * j], &below[2 * j + 1]))
                .collect();
            levels.push(up);
        }
        let root = surrogates.iter().enumerate().fold(levels[b][0], |node, (t, sibling)| {
            let level = b + t;
            let j = start >> level;
            let (left, right) = if j & 1 == 0 { (node, *sibling) } else { (*sibling, node) };
            xmss_node(pp, layer, tree, level + 1, j >> 1, &left, &right)
        });
        Self { height, b, start, levels, surrogates, root }
    }

    pub fn root(&self) -> Digest {
        self.root
    }

    pub fn contains(&self, leaf: u64) -> bool {
        leaf >> self.b == self.start >> self.b
    }

    /// The authentication path of a leaf, which must be kept.
    pub fn path(&self, leaf: u64) -> Vec<Digest> {
        assert!(self.contains(leaf));
        let local = (leaf - self.start) as usize;
        (0..self.height)
            .map(|level| {
                if level < self.b { self.levels[level][(local >> level) ^ 1] } else { self.surrogates[level - self.b] }
            })
            .collect()
    }
}

/// `Tree.fold`: the node the leaf of a one-time key and its path reach.
pub fn tree_fold(pp: &PublicParam, key: &OtsKey, leaf: Digest, path: &[Digest]) -> Digest {
    let e = u64::from(key.leaf);
    path.iter().enumerate().fold(leaf, |current, (level, sibling)| {
        let (left, right) = if (e >> level) & 1 == 0 { (current, *sibling) } else { (*sibling, current) };
        xmss_node(pp, key.layer, key.tree, level + 1, e >> (level + 1), &left, &right)
    })
}

/// The whole tree of height `height` that holds a one-time key, built from the master secret.
pub fn layer_tree(pp: &PublicParam, master: &MasterSecret, key: &OtsKey, height: usize) -> XmssTree {
    let leaves = (0..1u32 << height)
        .map(|leaf| wots_leaf(pp, master, &OtsKey { leaf, ..*key }))
        .collect();
    XmssTree::from_leaves(pp, key.layer, key.tree, height, height, 0, leaves, Vec::new())
}

/// A secret key, made by [`key_gen`] only.
#[derive(Clone)]
pub struct SecretKey {
    cfg: Config,
    pp: PublicParam,
    /// `S`, FIPS 205's `SK.seed`.
    master: MasterSecret,
    /// `SK.prf`, the key of the randomizer.
    prf: [u8; 32],
    /// The top layer's tree (the only one for a pruned key).
    top: XmssTree,
}

impl SecretKey {
    pub fn cfg(&self) -> &Config {
        &self.cfg
    }

    pub fn pp(&self) -> &PublicParam {
        &self.pp
    }

    pub fn public_key(&self) -> PublicKey {
        PublicKey { root: self.top.root, public_param: self.pp }
    }
}

/// The first byte of the configuration bound into the seed ([`configured_seed`]). It numbered the hash
/// function when the scheme had a choice of three, 0 being Keccak-256, and it stays so that the keys do
/// not change.
pub const SEED_DOMAIN: u8 = 0;

/// The seed a key is built from, `H("leanSPHINCS seed" | configuration | seed)`: one seed used under
/// two configurations (in particular two pruning heights `b`, or two FORS shapes) gives unrelated
/// keys, which share no one-time key and no few-time signature. The configuration is the fixed domain
/// byte [`SEED_DOMAIN`], `h`, the shape and `b`, then `k` and `a` when they are not 24 and 10. One
/// hash, outside the cost model.
pub fn configured_seed(cfg: &Config, seed: &MasterSecret) -> MasterSecret {
    let (shape, b) = match cfg.shape() {
        Shape::Pruned { b } => (0, b),
        Shape::Layered => (1, cfg.h()),
    };
    let mut input = b"leanSPHINCS seed".to_vec();
    input.extend_from_slice(&[SEED_DOMAIN, cfg.h() as u8, shape, b as u8]);
    if (cfg.k(), cfg.a()) != (FORS_TREES, FORS_HEIGHT) {
        input.extend_from_slice(&[cfg.k() as u8, cfg.a() as u8]);
    }
    input.extend_from_slice(seed);
    keccak::hash(&input)
}

/// The two derivations of `slh_keygen_internal` from `S` (leanVM's): `P = Trunc_16(H(tag | S | 0))`
/// and `SK.prf = H(tag | S | 1)`, 32 bytes.
pub fn derive_key(sk_seed: &MasterSecret) -> (PublicParam, [u8; 32]) {
    let derive = |domain: u8| hash_raw(&[SEED_TAG, sk_seed, &[domain]]);
    (derive(0)[..N].try_into().unwrap(), derive(1))
}

/// `Gen`: the key of the configured seed ([`configured_seed`], [`key_gen_from_sk_seed`]).
pub fn key_gen(cfg: &Config, seed: &MasterSecret) -> (SecretKey, PublicKey) {
    key_gen_from_sk_seed(cfg, &configured_seed(cfg, seed))
}

/// `Gen` from `S` itself, as leanVM's `key_gen` (the configured seed is not taken): derive `P` and
/// `SK.prf`; for a pruned key the low bits of `P` place the kept subtree, and the surrogates are
/// derived from `S`. A layered key builds its top layer.
pub fn key_gen_from_sk_seed(cfg: &Config, sk_seed: &MasterSecret) -> (SecretKey, PublicKey) {
    let (pp, prf) = derive_key(sk_seed);
    let layers = cfg.layers();
    let (layer, height, b) = (layers.len() - 1, layers[layers.len() - 1], cfg.kept());
    let s = u64::from_le_bytes(pp[..8].try_into().unwrap()) & ((1 << (height - b)) - 1);
    let start = s << b;
    let leaves = (0..1u64 << b)
        .map(|j| wots_leaf(&pp, sk_seed, &OtsKey { layer, tree: 0, leaf: (start + j) as u32 }))
        .collect();
    let surrogates = (b..height).map(|level| th(&pp, &tweak(SURROGATE).word2(level as u32), sk_seed)).collect();
    let top = XmssTree::from_leaves(&pp, layer, 0, height, b, start, leaves, surrogates);
    let sk = SecretKey { cfg: *cfg, pp, master: *sk_seed, prf, top };
    let pk = sk.public_key();
    (sk, pk)
}

/// The walk of a message's randomizers, from one hash `PRF_msg(SK.prf, P, M')`: the first half is
/// the start `R_0`, the second half with its lowest bit set is the step `delta`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RandomizerWalk {
    pub base: Randomizer,
    pub step: Randomizer,
}

/// `M' = 0x00 | len(tag) | tag | m`, pure SLH-DSA's framing of the message under the tag (FIPS 205
/// Algorithms 22 and 24), 45 bytes.
pub fn framed_message(m: &Message) -> Vec<u8> {
    [&[0, SEED_TAG.len() as u8][..], SEED_TAG, m].concat()
}

/// `H(SK.prf | P | M')`, 93 bytes: FIPS 205's `PRF_msg` with `opt_rand = P`.
pub fn randomizer_walk(prf: &[u8; 32], public_param: &PublicParam, m: &Message) -> RandomizerWalk {
    let out = hash_raw(&[prf, public_param, &framed_message(m)]);
    let mut step: Randomizer = out[N..].try_into().unwrap();
    step[0] |= 1;
    RandomizerWalk { base: out[..N].try_into().unwrap(), step }
}

/// The randomizer of attempt `i`: `R_0 + i * delta`, as little-endian 128-bit numbers. No hash is
/// needed from one attempt to the next, and `delta` is odd, so the walk does not come back before
/// `2^128` attempts.
pub fn randomizer(walk: &RandomizerWalk, i: u32) -> Randomizer {
    let (base, step) = (u128::from_le_bytes(walk.base), u128::from_le_bytes(walk.step));
    base.wrapping_add(step.wrapping_mul(u128::from(i))).to_le_bytes()
}

/// `Sign`: take the least `i` whose randomizer `R_0 + i * delta` lands in the kept subtree (`i = 0`
/// for a full or layered key; an attempt is one permutation, call 0 of the digest), open
/// FORS, sign its key with WOTS+C, then at each layer above sign the root of the tree below. The
/// caller keeps the number of signatures within the limit of the configuration
/// (formal/sphincs/README.md); nothing here counts them.
pub fn sign(sk: &SecretKey, m: &Message) -> Signature {
    let (cfg, pp) = (&sk.cfg, &sk.pp);
    let pk = sk.public_key();
    let layers = cfg.layers();
    let top = layers.len() - 1;
    let below_top = cfg.below(top);
    let walk = randomizer_walk(&sk.prf, &pk.public_param, m);
    // `P | root | m` is absorbed once; an attempt is call 0 alone, which holds the index.
    let state = digest_state(&pk, m);
    let rho = (0u32..)
        .map(|i| randomizer(&walk, i))
        .find(|rho| sk.top.contains(digest_index(cfg, &digest_call(&state, 0, rho)) >> below_top))
        .unwrap();
    let (idx, leaves) = digest_fields(cfg, &h_msg(cfg, &state, &rho));
    // FORS's addresses are those of the bottom WOTS+C key that signs its key.
    let inst = OtsKey::at(0, layers[0], idx);
    let (mut message, fors) = fors_open(pp, &sk.master, &inst, cfg.a(), &leaves);
    let mut signed = Vec::with_capacity(layers.len());
    for (layer, &height) in layers.iter().enumerate() {
        let key = OtsKey::at(layer, height, idx >> cfg.below(layer));
        let (counter, wots) = wots_sign(pp, &sk.master, &key, &message).expect("no admissible WOTS+C encoding");
        let path = if layer == top {
            sk.top.path(u64::from(key.leaf))
        } else {
            let tree = layer_tree(pp, &sk.master, &key, height);
            message = tree.root;
            tree.path(u64::from(key.leaf))
        };
        signed.push(LayerSignature { counter, wots, path });
    }
    Signature { randomizer: rho, fors, layers: signed }
}

/// `Ver`. A pruned key's `b` plays no part: the same signature verifies under every `b`, and the
/// verifier cannot tell which limit the signer is under.
pub fn verify(cfg: &Config, pk: &PublicKey, m: &Message, sig: &Signature) -> Result<(), VerifyError> {
    let layers = cfg.layers();
    if sig.fors.len() != cfg.k()
        || sig.fors.iter().any(|tree| tree.path.len() != cfg.a())
        || sig.layers.len() != layers.len()
        || sig.layers.iter().zip(&layers).any(|(s, &h)| s.path.len() != h)
    {
        return Err(VerifyError::Malformed);
    }
    let pp = &pk.public_param;
    let (idx, leaves) = message_digest(cfg, pk, &sig.randomizer, m);
    let mut message = fors_recover(pp, &OtsKey::at(0, layers[0], idx), cfg.a(), &leaves, &sig.fors);
    for (layer, signed) in sig.layers.iter().enumerate() {
        let key = OtsKey::at(layer, layers[layer], idx >> cfg.below(layer));
        let leaf = wots_recover(pp, &key, &message, signed.counter, &signed.wots)
            .ok_or(VerifyError::InadmissibleEncoding)?;
        message = tree_fold(pp, &key, leaf, &signed.path);
    }
    if message == pk.root { Ok(()) } else { Err(VerifyError::RootMismatch) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seed(x: u8) -> MasterSecret {
        std::array::from_fn(|i| x.wrapping_mul(31).wrapping_add(i as u8))
    }

    fn pruned(h: usize, b: usize) -> Config {
        Config::new(h, Shape::Pruned { b })
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// The permutations of `Gen` from `S`: the two derivations, the kept subtree of the top layer and a
    /// derivation and a node per surrogate (`226 * 2^b + 2 (t - b) + 1` calls, FORS.md: 32 derivations,
    /// 192 chain steps and a leaf per one-time key, a node per leaf but one).
    fn keygen_permutations(cfg: &Config) -> u64 {
        let c = th_permutations;
        let leaf = (V / 2) as u64 * c(MASTER_SECRET_LEN) + (V * (CHAIN_LEN - 1)) as u64 * c(N) + c(V * N);
        let (b, height) = (cfg.kept(), *cfg.layers().last().unwrap());
        2 * keccak::permutations(SEED_TAG.len() + MASTER_SECRET_LEN + 1)
            + (1u64 << b) * leaf
            + ((1u64 << b) - 1) * c(2 * N)
            + (height - b) as u64 * (c(MASTER_SECRET_LEN) + c(2 * N))
    }

    /// Every configuration of the note: a pruned key per height (at `b = max(h / 2, 12)`, so that key
    /// generation and grinding both stay small) and every layered key, the lifetimes `2^24` and `2^26`
    /// with their lighter FORS included. A signature has the configuration's size, verifies at the
    /// configuration's cost, and is rejected under another message, a tampered value, or another
    /// public parameter.
    #[test]
    fn every_configuration_signs_and_verifies() {
        let pruned_keys = HEIGHTS.map(|h| pruned(h, (h / 2).max(12)));
        let layered_keys = UNIFORM.map(|(lifetime, ..)| Config::uniform(lifetime));
        for cfg in pruned_keys.into_iter().chain(layered_keys) {
            let before = Counted::start();
            let (sk, pk) = key_gen(&cfg, &seed(cfg.h() as u8 + cfg.k() as u8));
            // the configured seed is one hash outside the cost model
            assert_eq!(before.spent_besides(1), keygen_permutations(&cfg), "{cfg:?}");
            for t in 0..2u8 {
                let m: Message = std::array::from_fn(|i| t ^ i as u8);
                let before = Counted::start();
                let sig = sign(&sk, &m);
                before.spent();
                let bytes = sig.to_bytes();
                assert_eq!(bytes.len(), cfg.sig_size(), "{cfg:?}");
                assert_eq!(Signature::from_bytes(&cfg, &bytes).unwrap(), sig);
                let before = Counted::start();
                assert_eq!(verify(&cfg, &pk, &m, &sig), Ok(()), "{cfg:?}");
                assert_eq!(before.spent(), cfg.verify_permutations(), "{cfg:?}");
                let mut other = m;
                other[0] ^= 1;
                assert!(verify(&cfg, &pk, &other, &sig).is_err());
                let mut bad = sig.clone();
                bad.fors[3].secret[0] ^= 1;
                assert!(verify(&cfg, &pk, &m, &bad).is_err());
                for layer in 0..bad.layers.len() {
                    let mut bad = sig.clone();
                    bad.layers[layer].wots[11][5] ^= 4;
                    assert!(verify(&cfg, &pk, &m, &bad).is_err(), "{cfg:?} layer {layer}");
                    let mut bad = sig.clone();
                    bad.layers[layer].path[0][0] ^= 1;
                    assert!(verify(&cfg, &pk, &m, &bad).is_err(), "{cfg:?} layer {layer}");
                }
                let mut other = pk;
                other.public_param[0] ^= 1;
                assert!(verify(&cfg, &other, &m, &sig).is_err());
            }
        }
    }

    /// The sizes and verification costs of the ten shapes, as Lean proves them
    /// (formal/sphincs/FORS/Configurations.lean): `(h, layered, k, a, bytes, Keccak-f)`. The digest is
    /// 2 permutations with 24 trees of height 10 (two calls), 1 with 19 or 23 trees of height 9.
    #[test]
    fn sizes_and_verification_costs() {
        let table: [(usize, bool, usize, usize, usize, u64); 10] = [
            (20, false, 24, 10, 5588, 363),
            (22, false, 24, 10, 5620, 365),
            (24, false, 24, 10, 5652, 367),
            (26, false, 24, 10, 5684, 369),
            (28, false, 24, 10, 5716, 371),
            (24, true, 19, 9, 6524, 437),
            (24, true, 23, 9, 7164, 478),
            (24, true, 24, 10, 7708, 513),
            (26, true, 24, 10, 7740, 515),
            (28, true, 24, 10, 7772, 517),
        ];
        for (h, layered, k, a, bytes, cost) in table {
            let cfg = if layered {
                let lifetime = UNIFORM.iter().find(|u| (u.1, u.2, u.3) == (h, k, a)).unwrap().0;
                Config::uniform(lifetime)
            } else {
                pruned(h, h)
            };
            assert_eq!((cfg.h(), cfg.k(), cfg.a()), (h, k, a));
            assert_eq!(cfg.sig_size(), bytes, "{cfg:?}");
            assert_eq!(cfg.verify_permutations(), cost, "{cfg:?}");
        }
        let full = pruned(24, 24);
        assert_eq!((full.sig_size(), full.verify_permutations()), (BASELINE_SIG_SIZE, BASELINE_VERIFY_PERMUTATIONS));
        // The digest: two calls with 24 trees of height 10 (33 to 35 bytes), one with 19 or 23 trees of
        // height 9 (26 and 30 bytes).
        assert_eq!(pruned(24, 24).digest_parts(), (30, 0, 3));
        assert_eq!(pruned(28, 28).digest_parts(), (30, 0, 4));
        assert_eq!(Config::uniform(30).digest_parts(), (30, 3, 1));
        assert_eq!(Config::uniform(24).digest_bytes(), 26);
        assert_eq!(Config::uniform(26).digest_bytes(), 30);
        for (lifetime, h, ..) in UNIFORM {
            let layered = Config::uniform(lifetime);
            let heights = layered_heights(h);
            assert_eq!(heights.iter().sum::<usize>(), h);
            assert!(heights.len() == 3 && heights[1] == heights[2] && heights[1] >= 6 && heights[0] <= 12);
            assert_eq!(layered.digest_calls(), if layered.k() == FORS_TREES { 2 } else { 1 });
        }
    }

    /// Only the heights, the kept subtrees and the lifetimes of the note make a configuration.
    #[test]
    fn unsupported_configurations_are_rejected() {
        for (h, b, ok) in [(24, 11, false), (24, 25, false), (18, 10, false), (21, 21, false), (20, 20, true),
                           (20, 14, true), (22, 22, true), (28, 20, true), (28, 9, false)] {
            assert_eq!(std::panic::catch_unwind(|| pruned(h, b)).is_ok(), ok, "h = {h}, b = {b}");
        }
        for (h, ok) in [(20, false), (22, false), (24, true), (25, false), (26, true), (28, true)] {
            let layered = std::panic::catch_unwind(|| Config::new(h, Shape::Layered));
            assert_eq!(layered.is_ok(), ok, "layered h = {h}");
        }
        for (lifetime, ok) in [(22, false), (24, true), (25, false), (26, true), (28, true), (30, true), (32, true), (34, false)] {
            let uniform = std::panic::catch_unwind(|| Config::uniform(lifetime));
            assert_eq!(uniform.is_ok(), ok, "uniform 2^{lifetime}");
        }
        assert_eq!(Config::pruned(24, 12), pruned(20, 12));
        assert_eq!(Config::new(24, Shape::Layered), Config::uniform(28));
    }

    #[test]
    fn tampered_signatures_are_rejected() {
        let cfg = pruned(24, 10);
        let (sk, pk) = key_gen(&cfg, &seed(9));
        let m: Message = std::array::from_fn(|i| i as u8);
        let sig = sign(&sk, &m);
        assert_eq!(verify(&cfg, &pk, &m, &sig), Ok(()));
        let bytes = sig.to_bytes();
        for len in [0, cfg.sig_size() - 1, cfg.sig_size() + 1] {
            let mut b = bytes.clone();
            b.resize(len, 0);
            assert!(Signature::from_bytes(&cfg, &b).is_none(), "length {len}");
        }
        // Other counters: never accepted, and some encode no codeword at all.
        let mut inadmissible = 0;
        for delta in 1..=40u32 {
            let mut bad = sig.clone();
            bad.layers[0].counter = sig.layers[0].counter.wrapping_add(delta);
            match verify(&cfg, &pk, &m, &bad) {
                Err(VerifyError::InadmissibleEncoding) => inadmissible += 1,
                r => assert_eq!(r, Err(VerifyError::RootMismatch), "counter + {delta}"),
            }
        }
        assert!(inadmissible > 30, "{inadmissible} of 40 altered counters were inadmissible");
        let mut cases: Vec<(&str, Signature)> = Vec::new();
        let mut bad = sig.clone();
        bad.layers[0].path[7][3] ^= 1;
        cases.push(("auth path", bad));
        let mut bad = sig.clone();
        bad.layers[0].path[23][0] ^= 0x80;
        cases.push(("top of the auth path", bad));
        let mut bad = sig.clone();
        bad.fors[2].path[0][0] ^= 1;
        cases.push(("FORS path", bad));
        let mut bad = sig.clone();
        bad.fors[FORS_TREES - 1].path[FORS_HEIGHT - 1][0] ^= 1;
        cases.push(("FORS path, below the root", bad));
        let mut bad = sig.clone();
        bad.fors[FORS_TREES - 1].secret[N - 1] ^= 1;
        cases.push(("FORS secret", bad));
        let mut bad = sig.clone();
        bad.randomizer[0] ^= 1;
        cases.push(("randomizer", bad));
        for (what, bad) in cases {
            assert!(verify(&cfg, &pk, &m, &bad).is_err(), "tampered {what} accepted");
            assert_eq!(Signature::from_bytes(&cfg, &bad.to_bytes()).unwrap(), bad);
        }
        let mut short = sig.clone();
        short.layers[0].path.pop();
        assert_eq!(verify(&cfg, &pk, &m, &short), Err(VerifyError::Malformed));
        let mut short = sig.clone();
        short.fors[5].path.pop();
        assert_eq!(verify(&cfg, &pk, &m, &short), Err(VerifyError::Malformed));
        // A signature of another configuration of the same key bytes is not accepted.
        assert_eq!(verify(&pruned(26, 10), &pk, &m, &sig), Err(VerifyError::Malformed));
        assert_eq!(verify(&Config::uniform(28), &pk, &m, &sig), Err(VerifyError::Malformed));
    }

    /// Pins the key and the signature bytes of a small pruned key, and of the layered keys, so that a
    /// change to the addresses, the hash inputs or the serialization cannot pass unnoticed.
    #[test]
    fn known_answers() {
        let m: Message = std::array::from_fn(|i| (7 * i) as u8);
        // `b = 11` is not in `PRUNED`: a small key, quick to build.
        let cfg = Config { h: 24, shape: Shape::Pruned { b: 11 }, k: FORS_TREES, a: FORS_HEIGHT };
        let (sk, pk) = key_gen(&cfg, &seed(1));
        let sig = sign(&sk, &m);
        let digest = keccak::hash(&sig.to_bytes());
        assert_eq!(hex(&pk.to_bytes()), "5fe4fd0d83beacbe0dc121039f58372471b7f0aeb69520a5ef35474643dc1441");
        assert_eq!(hex(&digest), "908e271fdfd0c0c1684870b939fe1e28333f97d91997d61a74c963b8616a5ae3");
        assert_eq!(sig.layers[0].counter, 11145);
        // the layered key of height 24 with 24 trees, then the layered keys of 2^24 and 2^26
        let layered = [
            (28, "52f50eb113e6c24f2bfe87df6a36a2a6344d9aea3259bde83c6c9108106fc585",
             "02ed85f8f7fd7f3c61aea995519fe268068cd0cfabb346d2bb807a413cf86ae4"),
            (24, "c5923b02b58063ef22429eef8bdb033465b601a63de9d75d5fc38674c512d8c5",
             "903f65b2560c091f2e208a60b51a3f26e4634513f8afd0dff2fbde418261c79a"),
            (26, "9e04fe17e83b6e0bc05d0a28db245311b30b16daaaa1f393843e612bb1e92c0c",
             "f9552f1f72284e02c953ac851861c33d4a30b43db60820bcaca7a3498f472d2e"),
        ];
        for (lifetime, pk_hex, sig_hex) in layered {
            let cfg = Config::uniform(lifetime);
            let (sk, pk) = key_gen(&cfg, &seed(1));
            let digest = keccak::hash(&sign(&sk, &m).to_bytes());
            assert_eq!(hex(&pk.to_bytes()), pk_hex, "2^{lifetime}");
            assert_eq!(hex(&digest), sig_hex, "2^{lifetime}");
        }
    }

    /// Key generation hashes every call at its own address: the derivations, the chains, the leaves,
    /// the nodes and the surrogates of a pruned key do not collide.
    #[test]
    fn keygen_addresses_are_distinct() {
        let addresses = addresses_of(|| {
            key_gen(&pruned(20, 8), &seed(3));
        });
        let distinct: std::collections::BTreeSet<_> = addresses.iter().collect();
        assert_eq!(distinct.len(), addresses.len());
    }

    /// One seed under two configurations gives unrelated keys: two pruning heights, two heights, two
    /// shapes or two FORS shapes. Pins the configuration's bytes, the fixed domain byte first.
    #[test]
    fn configurations_do_not_share_keys() {
        let a = configured_seed(&pruned(24, 12), &seed(5));
        assert_ne!(a, configured_seed(&pruned(24, 13), &seed(5)));
        assert_ne!(a, configured_seed(&pruned(22, 12), &seed(5)));
        assert_ne!(a, configured_seed(&Config::new(24, Shape::Layered), &seed(5)));
        let layered = UNIFORM.map(|(lifetime, ..)| configured_seed(&Config::uniform(lifetime), &seed(5)));
        let distinct: std::collections::BTreeSet<_> = layered.iter().collect();
        assert_eq!(distinct.len(), UNIFORM.len(), "2^24, 2^26 and 2^28 share the height 24, not the key");
        let input = |configuration: &[u8]| [b"leanSPHINCS seed".as_slice(), configuration, &seed(5)].concat();
        assert_eq!(a, keccak::hash(&input(&[0, 24, 0, 12])));
        assert_eq!(layered[0], keccak::hash(&input(&[0, 24, 1, 24, 19, 9])), "2^24: 19 trees of height 9");
        assert_eq!(layered[2], keccak::hash(&input(&[0, 24, 1, 24])), "2^28: 24 trees of height 10");
    }

    /// The signature's randomizer is the first attempt of the message's walk that lands, and the
    /// attempts before it are not `R - 1, R - 2, ...`. A layered key takes `R_0`.
    #[test]
    fn the_signer_takes_the_first_landing_attempt() {
        let cfg = pruned(24, 10);
        let (sk, pk) = key_gen(&cfg, &seed(4));
        for t in 0..4u8 {
            let m: Message = std::array::from_fn(|i| t.wrapping_mul(17) ^ i as u8);
            let walk = randomizer_walk(&sk.prf, &pk.public_param, &m);
            assert_eq!(walk.step[0] & 1, 1);
            let lands = |rho: &Randomizer| sk.top.contains(message_digest(&cfg, &pk, rho, &m).0);
            let i = (0u32..).find(|&i| lands(&randomizer(&walk, i))).unwrap();
            let sig = sign(&sk, &m);
            assert_eq!(sig.randomizer, randomizer(&walk, i));
            if i > 0 {
                let previous = u128::from_le_bytes(sig.randomizer).wrapping_sub(u128::from_le_bytes(walk.step));
                assert_eq!(previous.to_le_bytes(), randomizer(&walk, i - 1));
                assert_ne!(previous, u128::from_le_bytes(sig.randomizer).wrapping_sub(1));
            }
        }
        let (sk, pk) = key_gen(&Config::uniform(24), &seed(4));
        let m = [3u8; MESSAGE_LEN];
        assert_eq!(sign(&sk, &m).randomizer, randomizer_walk(&sk.prf, &pk.public_param, &m).base);
    }

    /// A grinding attempt is one permutation with every FORS shape: call 0 alone, after `P | root | m`,
    /// absorbed once per message.
    #[test]
    fn a_randomizer_attempt_costs_one_permutation() {
        for cfg in [pruned(24, 12), Config::uniform(24)] {
            let pk = PublicKey { root: [1; N], public_param: [3; PUBLIC_PARAM_LEN] };
            let m = [5; MESSAGE_LEN];
            let walk = randomizer_walk(&[2; 32], &pk.public_param, &m);
            let before = Counted::start();
            let state = digest_state(&pk, &m);
            assert_eq!(before.spent(), 0, "`P | root | m` is less than a block");
            for i in 0..4 {
                let rho = randomizer(&walk, i);
                let before = Counted::start();
                let index = digest_index(&cfg, &digest_call(&state, 0, &rho));
                assert_eq!(before.spent(), 1);
                assert_eq!(index, message_digest(&cfg, &pk, &rho, &m).0);
            }
        }
    }

    /// Pins the inputs without an address (the key derivations, the randomizer, the digest calls),
    /// their lengths and their byte order, and the walk.
    #[test]
    fn derivation_randomizer_and_digest_inputs() {
        let s = seed(2);
        let (p, prf) = derive_key(&s);
        let input = |domain: u8| [b"leanSPHINCS".as_slice(), &s, &[domain]].concat();
        assert_eq!(input(0).len(), 44);
        assert_eq!(p[..], keccak::hash(&input(0))[..N]);
        assert_eq!(prf, keccak::hash(&input(1)));
        let m = [5u8; MESSAGE_LEN];
        let walk = randomizer_walk(&prf, &p, &m);
        let input = [&prf[..], &p, &[0, 11], b"leanSPHINCS", &m].concat();
        assert_eq!(input.len(), 93);
        let output = keccak::hash(&input);
        assert_eq!(walk.base[..], output[..N]);
        assert_eq!(walk.step[0], output[N] | 1, "the step is odd");
        assert_eq!(walk.step[1..], output[N + 1..]);
        assert_eq!(randomizer(&walk, 0), walk.base);
        let mut one = [0u8; N];
        one[0] = 1;
        let ones = RandomizerWalk { base: [0xff; N], step: one };
        assert_eq!(randomizer(&ones, 2), one, "wraps modulo 2^128");
        let mut carry = [0u8; N];
        carry[0] = 0xff;
        let mut three = [0u8; N];
        three[0] = 3;
        assert_eq!(randomizer(&RandomizerWalk { base: carry, step: three }, 1)[..2], [2, 1], "little endian");
        let rho = randomizer(&walk, 7);
        let (base, step) = (u128::from_le_bytes(walk.base), u128::from_le_bytes(walk.step));
        assert_eq!(rho, base.wrapping_add(step.wrapping_mul(7)).to_le_bytes(), "R_0 + 7 delta");
        let pk = PublicKey { root: [9; N], public_param: p };
        let cfg = pruned(24, 12);
        let call = |i: u32| [&p[..], &pk.root, &m, &i.to_be_bytes(), &rho].concat();
        assert_eq!((call(0).len(), DIGEST_INPUT_LEN, DIGEST_FIXED_LEN), (84, 84, 64));
        let expected = [keccak::hash(&call(0)), keccak::hash(&call(1))].concat();
        assert_eq!(h_msg(&cfg, &digest_state(&pk, &m), &rho), expected);
    }

    /// Pins where the digest's fields are: the bottom layer's tree and leaf first, as big-endian
    /// integers cut to their bits, then each tree's leaf, `a` bits most significant first.
    #[test]
    fn digest_fields_index_first() {
        let digest: Vec<u8> = (0..64u32).map(|i| (i * 37 + 11) as u8).collect();
        let bits = |from: usize, len: usize| -> u64 {
            (from..from + len).fold(0, |v, p| v << 1 | u64::from(digest[p / 8] >> (7 - p % 8) & 1))
        };
        for cfg in [pruned(24, 24), pruned(28, 12), Config::uniform(24), Config::uniform(30)] {
            let (md, tb, lb) = cfg.digest_parts();
            let bottom = cfg.layers()[0];
            let (idx, leaves) = digest_fields(&cfg, &digest);
            assert_eq!(leaves.len(), cfg.k());
            for (c, &leaf) in leaves.iter().enumerate() {
                assert_eq!(leaf as u64, bits(8 * (tb + lb) + cfg.a() * c, cfg.a()), "{cfg:?} tree {c}");
            }
            let tree = bits(0, 8 * tb) & ((1 << (cfg.h() - bottom)) - 1);
            let leaf = bits(8 * tb, 8 * lb) & ((1 << bottom) - 1);
            assert!(tb + lb <= 32 && tb + lb + md == cfg.digest_bytes(), "the index lies in call 0");
            assert_eq!(idx, tree << bottom | leaf, "{cfg:?}");
            assert!(idx < 1 << cfg.h());
        }
    }

    /// Pins the encoding's input, `P | ADRS(WOTS_ENC, e) | message | counter` (68 bytes), and its
    /// costs: the message and the counter share one block, so a counter costs one permutation.
    #[test]
    fn encoding_absorbs_the_message_and_the_counter() {
        let message = [7u8; N];
        let ots = OtsKey { layer: 1, tree: 3, leaf: 77 };
        let pp = [3u8; PUBLIC_PARAM_LEN];
        let input = [&pp[..], &adrs(&ots.tweak(WOTS_ENC)), &message, &5u32.to_be_bytes()].concat();
        assert_eq!(input.len(), 68);
        let expected = codeword(keccak::hash(&input)[..N].try_into().unwrap());
        let before = Counted::start();
        assert_eq!(encode(&pp, &ots, &message, 5), expected);
        assert_eq!(before.spent(), th_permutations(N + COUNTER_LEN));
        let before = Counted::start();
        let state = encoding_midstate(&pp, &ots, &message);
        assert_eq!(before.spent(), 0, "the message and the counter share one block");
        let before = Counted::start();
        assert_eq!(encode_from(&state, 5), expected);
        assert_eq!(before.spent(), 1, "one permutation per counter");
    }

    #[test]
    fn wots_encoding_takes_about_14670_tries() {
        let pp = [7u8; PUBLIC_PARAM_LEN];
        let tries: u64 = (0..100u32)
            .map(|e| u64::from(wots_encode(&pp, &OtsKey { layer: 0, tree: 0, leaf: e }, &[e as u8; N]).unwrap().0) + 1)
            .sum();
        let mean = tries as f64 / 100.0;
        assert!((7300.0..29300.0).contains(&mean), "mean tries {mean}");
    }
}
