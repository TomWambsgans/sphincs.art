//! The XMSS layers, the message digest, and `Gen`, `Sign`, `Ver`.
//!
//! A pruned key has one tree of height `h`; it keeps one subtree of height `b` and replaces the
//! `h - b` siblings above it by pseudorandom surrogate nodes, and the signer grinds its randomizer
//! until the leaf index lands in the kept subtree. A full key is the pruned key with `b = h`. The
//! attempts `R_0 + i * delta` step by a secret odd `delta`, so a signature does not tell which
//! randomizers were rejected before it.
//!
//! A layered key is a hypertree: the index `idx` names a leaf of the bottom layer, and at each layer
//! a WOTS+C key signs the message of the layer below (the forest key at the bottom, the root of the
//! tree below above it). The key builds the top layer only; the signer builds the trees below on the
//! way, and takes `R_0` as the randomizer.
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
    pub forest: ForestOpening,
    /// Bottom layer first.
    pub layers: Vec<LayerSignature>,
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.randomizer);
        for coord in &self.forest {
            for sub in &coord.sub {
                for value in &sub.values {
                    out.extend_from_slice(value);
                }
                for node in &sub.path {
                    out.extend_from_slice(node);
                }
            }
            for node in &coord.top {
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
        let forest: ForestOpening = (0..cfg.coords())
            .map(|_| CoordOpening {
                sub: std::array::from_fn(|_| SubOpening {
                    values: std::array::from_fn(|_| take(N).try_into().unwrap()),
                    path: std::array::from_fn(|_| take(N).try_into().unwrap()),
                }),
                top: std::array::from_fn(|_| take(N).try_into().unwrap()),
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
        Some(Self { randomizer, forest, layers })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VerifyError {
    /// The layers or a path do not have the configuration's lengths.
    Malformed,
    /// A counter does not encode its message into a codeword.
    InadmissibleEncoding,
    RootMismatch,
}

/// The state of the digest call after `P | ADRSc(MSG) | m`, and for BLAKE2s and SHA-256 10 zero bytes
/// ([`HashFn::tail_pad`]). With the randomizer the input is 86 bytes, one block of Keccak-256; with
/// BLAKE2s and SHA-256 the randomizer is alone in the last block (`ADRSc | m | 0^10` is one block
/// after the block of `P`). Grinding costs one compression per attempt.
pub fn digest_midstate(pp: &Pp, m: &Message) -> Midstate {
    Midstate::new(pp, &tweak(MSG), m, RANDOMIZER_LEN)
}

/// The message digest call, `P | ADRSc(MSG) | m | rho`, untruncated. `P` binds the key, so the root is
/// not hashed.
pub fn digest_block(pp: &Pp, rho: &Randomizer, m: &Message) -> [u8; 32] {
    digest_midstate(pp, m).finish(rho)
}

/// The leaf index alone (what grinding computes), for a forest of `coords` coordinates.
pub fn digest_index(pp: &Pp, h: usize, coords: usize, rho: &Randomizer, m: &Message) -> u64 {
    index_of_block(&digest_block(pp, rho, m), h, coords)
}

/// The `bits`-bit field of the digest from bit `offset`, the bits read little endian.
fn digest_field(d: &[u8; 32], offset: usize, bits: usize) -> usize {
    debug_assert!(bits <= 32 && offset + bits <= 256);
    let (start, mut word) = (offset / 8, [0u8; 8]);
    let end = (start + 8).min(32);
    word[..end - start].copy_from_slice(&d[start..end]);
    ((u64::from_le_bytes(word) >> (offset % 8)) & ((1 << bits) - 1)) as usize
}

/// The leaf index: `h` bits from bit [`index_offset`].
pub fn index_of_block(d0: &[u8; 32], h: usize, coords: usize) -> u64 {
    digest_field(d0, index_offset(coords), h) as u64
}

/// Bit offset of the leaf index in the digest: after the `2 coords` codeword indices, children and
/// the `coords` super-children, `26 coords` (208 with `COORDS = 8`).
pub const fn index_offset(coords: usize) -> usize {
    coords * COORD_BITS
}

/// Bit offset of the leaf index with `COORDS` coordinates.
pub const INDEX_OFFSET: usize = index_offset(COORDS);

/// The message digest, one call, its fields packed from bit 0 for a forest of `coords = C`
/// coordinates: the `2C` codeword indices are its first `2C` bytes (byte `2c + j` for sub-tree `j` of
/// coordinate `c`), then the `2C` children (3 bits each, in the order `2c + j`, from bit `16C`), the
/// `C` super-children (4 bits each, from bit `22C`) and the leaf index (from bit `26C`). With
/// `C = 8` these are bits 128, 176 and 208, and no field lies across two 64-bit words.
pub fn message_digest(pp: &Pp, h: usize, coords: usize, rho: &Randomizer, m: &Message) -> (u64, Vec<CoordMark>) {
    let d = digest_block(pp, rho, m);
    let children = 8 * SUBS * coords;
    let supers = children + SUBS * SUB_HEIGHT * coords;
    let marks = (0..coords)
        .map(|c| CoordMark {
            super_child: digest_field(&d, supers + TOP_HEIGHT * c, TOP_HEIGHT),
            child: std::array::from_fn(|j| digest_field(&d, children + SUB_HEIGHT * (SUBS * c + j), SUB_HEIGHT)),
            word: std::array::from_fn(|j| d[SUBS * c + j]),
        })
        .collect();
    (index_of_block(&d, h, coords), marks)
}

/// The node `j` of level `level` (counted from the one-time leaves) of tree `tree` at layer `layer`.
pub fn xmss_node(pp: &Pp, layer: usize, tree: u32, level: usize, j: u64, left: &Digest, right: &Digest) -> Digest {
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
        pp: &Pp, layer: usize, tree: u32, height: usize, b: usize, start: u64, leaves: Vec<Digest>,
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
pub fn tree_fold(pp: &Pp, key: &OtsKey, leaf: Digest, path: &[Digest]) -> Digest {
    let e = u64::from(key.leaf);
    path.iter().enumerate().fold(leaf, |current, (level, sibling)| {
        let (left, right) = if (e >> level) & 1 == 0 { (current, *sibling) } else { (*sibling, current) };
        xmss_node(pp, key.layer, key.tree, level + 1, e >> (level + 1), &left, &right)
    })
}

/// The whole tree of height `height` that holds a one-time key, built from the master secret.
pub fn layer_tree(pp: &Pp, master: &MasterSecret, key: &OtsKey, height: usize) -> XmssTree {
    let leaves = (0..1u32 << height)
        .map(|leaf| wots_leaf(pp, master, &OtsKey { leaf, ..*key }))
        .collect();
    XmssTree::from_leaves(pp, key.layer, key.tree, height, height, 0, leaves, Vec::new())
}

/// A secret key, made by [`key_gen`] only.
#[derive(Clone)]
pub struct SecretKey {
    cfg: Config,
    pp: Pp,
    master: MasterSecret,
    /// The top layer's tree (the only one for a pruned key).
    top: XmssTree,
}

impl SecretKey {
    pub fn cfg(&self) -> &Config {
        &self.cfg
    }

    pub fn pp(&self) -> &Pp {
        &self.pp
    }

    pub fn public_key(&self) -> PublicKey {
        PublicKey { root: self.top.root, public_param: self.pp.bytes() }
    }
}

/// The seed a key is built from, `H(tag | configuration | seed)`: one seed used under two
/// configurations (in particular two pruning heights `b`, or two forests) gives unrelated keys, which
/// share no one-time key and no few-time signature. The configuration is the hash, `h`, the shape and
/// `b`, then the number of coordinates when it is not `COORDS`. One hash, outside the cost model.
pub fn configured_seed(cfg: &Config, seed: &MasterSecret) -> MasterSecret {
    let (shape, b) = match cfg.shape() {
        Shape::Pruned { b } => (0, b),
        Shape::Layered => (1, cfg.h()),
    };
    let hash = HashFn::ALL.iter().position(|&f| f == cfg.hash()).unwrap() as u8;
    let mut input = b"leanSPHINCS seed".to_vec();
    input.extend_from_slice(&[hash, cfg.h() as u8, shape, b as u8]);
    if cfg.coords() != COORDS {
        input.push(cfg.coords() as u8);
    }
    input.extend_from_slice(seed);
    hash_bytes(cfg.hash(), &input)
}

/// `Gen`: the key is built from the configured seed. The public parameter is derived from it; for a
/// pruned key its low bits place the kept subtree, and the surrogates are derived from it. A layered
/// key builds its top layer.
pub fn key_gen(cfg: &Config, seed: &MasterSecret) -> (SecretKey, PublicKey) {
    let seed = &configured_seed(cfg, seed);
    let public_param = th(&Pp::new(cfg.hash(), [0; PUBLIC_PARAM_LEN]), &tweak(PARAMETER), seed);
    let pp = Pp::new(cfg.hash, public_param);
    let layers = cfg.layers();
    let (layer, height, b) = (layers.len() - 1, layers[layers.len() - 1], cfg.kept());
    let s = u64::from_le_bytes(public_param[..8].try_into().unwrap()) & ((1 << (height - b)) - 1);
    let start = s << b;
    let leaves = (0..1u64 << b)
        .map(|j| wots_leaf(&pp, seed, &OtsKey { layer, tree: 0, leaf: (start + j) as u32 }))
        .collect();
    let surrogates = (b..height).map(|level| th(&pp, &tweak(SURROGATE).word2(level as u32), seed)).collect();
    let top = XmssTree::from_leaves(&pp, layer, 0, height, b, start, leaves, surrogates);
    let sk = SecretKey { cfg: *cfg, pp, master: *seed, top };
    let pk = sk.public_key();
    (sk, pk)
}

/// The walk of a message's randomizers, from one hash `Th_pair(P, tw_rand, S | m)`: the first half
/// is the start `R_0`, the second half with its lowest bit set is the step `delta`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RandomizerWalk {
    pub base: Randomizer,
    pub step: Randomizer,
}

pub fn randomizer_walk(pp: &Pp, master: &MasterSecret, m: &Message) -> RandomizerWalk {
    let mut payload = [0u8; MASTER_SECRET_LEN + MESSAGE_LEN];
    payload[..MASTER_SECRET_LEN].copy_from_slice(master);
    payload[MASTER_SECRET_LEN..].copy_from_slice(m);
    let [base, mut step] = th_pair(pp, &tweak(RANDOMIZER), &payload);
    step[0] |= 1;
    RandomizerWalk { base, step }
}

/// The randomizer of attempt `i`: `R_0 + i * delta`, as little-endian 128-bit numbers. No hash is
/// needed from one attempt to the next, and `delta` is odd, so the walk does not come back before
/// `2^128` attempts.
pub fn randomizer(walk: &RandomizerWalk, i: u32) -> Randomizer {
    let (base, step) = (u128::from_le_bytes(walk.base), u128::from_le_bytes(walk.step));
    base.wrapping_add(step.wrapping_mul(u128::from(i))).to_le_bytes()
}

/// The flattened forest key, the message of the bottom layer's WOTS+C key.
pub fn forest_key_bytes(key: &[[Digest; 2]]) -> Vec<u8> {
    key.as_flattened().as_flattened().to_vec()
}

/// `Sign`: take the least `i` whose randomizer `R_0 + i * delta` lands in the kept subtree (`i = 0`
/// for a full or layered key), open the forest, sign its key with WOTS+C, then at each layer above
/// sign the root of the tree below. The caller keeps the number of signatures within the limit of the
/// configuration (formal/sphincs/README.md); nothing here counts them.
pub fn sign(sk: &SecretKey, m: &Message) -> Signature {
    let (cfg, pp) = (&sk.cfg, &sk.pp);
    let layers = cfg.layers();
    let top = layers.len() - 1;
    let below_top = cfg.below(top);
    // The digest's fixed part is absorbed once, and the randomizers are `R_0 + i * delta`: an
    // attempt costs one compression.
    let (walk, digests) = (randomizer_walk(pp, &sk.master, m), digest_midstate(pp, m));
    let rho = (0u32..)
        .map(|i| randomizer(&walk, i))
        .find(|rho| sk.top.contains(index_of_block(&digests.finish(rho), cfg.h(), cfg.coords()) >> below_top))
        .unwrap();
    let (idx, marks) = message_digest(pp, cfg.h(), cfg.coords(), &rho, m);
    // The forest's addresses are those of the bottom WOTS+C key that signs its key.
    let inst = OtsKey::at(0, layers[0], idx);
    let forest = Forest::new(pp, &sk.master, &inst, cfg.coords());
    let opening = forest.open(pp, &inst, &marks);
    let mut message = forest_key_bytes(forest.key());
    let mut signed = Vec::with_capacity(layers.len());
    for (layer, &height) in layers.iter().enumerate() {
        let key = OtsKey::at(layer, height, idx >> cfg.below(layer));
        let (counter, wots) = wots_sign(pp, &sk.master, &key, &message).expect("no admissible WOTS+C encoding");
        let path = if layer == top {
            sk.top.path(u64::from(key.leaf))
        } else {
            let tree = layer_tree(pp, &sk.master, &key, height);
            message = tree.root.to_vec();
            tree.path(u64::from(key.leaf))
        };
        signed.push(LayerSignature { counter, wots, path });
    }
    Signature { randomizer: rho, forest: opening, layers: signed }
}

/// `Ver`. A pruned key's `b` plays no part: the same signature verifies under every `b`, and the
/// verifier cannot tell which limit the signer is under.
pub fn verify(cfg: &Config, pk: &PublicKey, m: &Message, sig: &Signature) -> Result<(), VerifyError> {
    let layers = cfg.layers();
    if sig.forest.len() != cfg.coords()
        || sig.layers.len() != layers.len()
        || sig.layers.iter().zip(&layers).any(|(s, &h)| s.path.len() != h)
    {
        return Err(VerifyError::Malformed);
    }
    let pp = &Pp::new(cfg.hash(), pk.public_param);
    let (idx, marks) = message_digest(pp, cfg.h(), cfg.coords(), &sig.randomizer, m);
    let key = forest_recover(pp, &OtsKey::at(0, layers[0], idx), &marks, &sig.forest);
    let mut message = forest_key_bytes(&key);
    for (layer, signed) in sig.layers.iter().enumerate() {
        let key = OtsKey::at(layer, layers[layer], idx >> cfg.below(layer));
        let leaf = wots_recover(pp, &key, &message, signed.counter, &signed.wots)
            .ok_or(VerifyError::InadmissibleEncoding)?;
        message = tree_fold(pp, &key, leaf, &signed.path).to_vec();
    }
    if message[..] == pk.root[..] { Ok(()) } else { Err(VerifyError::RootMismatch) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seed(x: u8) -> MasterSecret {
        std::array::from_fn(|i| x.wrapping_mul(31).wrapping_add(i as u8))
    }

    fn keccak(h: usize, b: usize) -> Config {
        Config::new(HashFn::Keccak256, h, Shape::Pruned { b })
    }

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// The compressions of `Gen`: the parameter (and the block of `P` of SHA-256 and BLAKE2s under
    /// `P = 0` and under `P`), the kept subtree of the top layer and a derivation and a node per surrogate.
    fn keygen_compressions(cfg: &Config) -> u64 {
        let c = |payload: usize| cfg.hash.call(payload);
        let sha = 2 * cfg.hash.caches_p() as u64;
        let leaf = (V / 2) as u64 * c(MASTER_SECRET_LEN) + (V * (CHAIN_LEN - 1)) as u64 * c(N) + c(V * N);
        let (b, height) = (cfg.kept(), *cfg.layers().last().unwrap());
        sha + c(MASTER_SECRET_LEN)
            + (1u64 << b) * leaf
            + ((1u64 << b) - 1) * c(2 * N)
            + (height - b) as u64 * (c(MASTER_SECRET_LEN) + c(2 * N))
    }

    /// Every configuration of the note, per hash: a pruned key per height (at `b = max(h / 2, 12)`, so
    /// that key generation and grinding both stay small) and every layered key, the lifetimes `2^24`
    /// and `2^26` with their lighter forests included. A signature has the configuration's size,
    /// verifies at the configuration's cost, and is rejected under another message, a tampered value,
    /// or another public parameter.
    #[test]
    fn every_configuration_signs_and_verifies() {
        for hash in HashFn::ALL {
            let pruned = HEIGHTS.map(|h| Config::new(hash, h, Shape::Pruned { b: (h / 2).max(12) }));
            let layered = UNIFORM.map(|(lifetime, _, _)| Config::uniform(hash, lifetime));
            for cfg in pruned.into_iter().chain(layered) {
                let before = Counted::start();
                let (sk, pk) = key_gen(&cfg, &seed(cfg.h() as u8 + cfg.coords() as u8));
                // the configured seed is one hash outside the cost model
                assert_eq!(before.spent_besides(1), keygen_compressions(&cfg), "{cfg:?}");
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
                    assert_eq!(before.spent(), cfg.verify_compressions(), "{cfg:?}");
                    let mut other = m;
                    other[0] ^= 1;
                    assert!(verify(&cfg, &pk, &other, &sig).is_err());
                    let mut bad = sig.clone();
                    bad.forest[3].sub[0].values[0][0] ^= 1;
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
    }

    /// The baseline (Keccak-256, one tree of height 24): 4,244 bytes and 260 permutations, and a
    /// layer adds 1,028 bytes and 73 permutations; a forest coordinate is 352 bytes. The layered
    /// keys of `2^24` and `2^26` (height 24, 6 and 7 coordinates) are pinned with every hash.
    #[test]
    fn sizes_and_verification_costs() {
        let full = keccak(24, 24);
        assert_eq!(full.sig_size(), BASELINE_SIG_SIZE);
        assert_eq!(full.verify_compressions(), BASELINE_VERIFY_PERMUTATIONS);
        let layered = Config::new(HashFn::Keccak256, 24, Shape::Layered);
        assert_eq!(layered, Config::uniform(HashFn::Keccak256, 28));
        assert_eq!(layered.sig_size(), BASELINE_SIG_SIZE + 2 * 1028);
        assert_eq!(layered.verify_compressions(), BASELINE_VERIFY_PERMUTATIONS + 2 * 73);
        for h in HEIGHTS {
            assert_eq!(keccak(h, h).sig_size() + 24 * N, BASELINE_SIG_SIZE + h * N);
        }
        for (lifetime, h, coords) in UNIFORM {
            let layered = Config::uniform(HashFn::Keccak256, lifetime);
            assert_eq!((layered.h(), layered.coords()), (h, coords));
            let heights = layered_heights(h);
            assert_eq!(heights.iter().sum::<usize>(), h);
            assert!(heights.len() == 3 && heights[1] == heights[2] && heights[1] >= 6 && heights[0] <= 12);
            assert_eq!(layered.layers().len(), heights.len());
            assert_eq!(
                layered.sig_size(),
                keccak(h, h).sig_size() + (heights.len() - 1) * LAYER_SIZE - (COORDS - coords) * 352
            );
        }
        let light: Vec<(usize, usize, Vec<u64>)> = [24, 26]
            .map(|lifetime| {
                let cfg = Config::uniform(HashFn::Keccak256, lifetime);
                let costs = HashFn::ALL.map(|hash| Config::uniform(hash, lifetime).verify_compressions());
                (lifetime, cfg.sig_size(), costs.to_vec())
            })
            .to_vec();
        assert_eq!(light, vec![(24, 5596, vec![365, 414, 414]), (26, 5948, vec![385, 437, 438])]);
        let table: Vec<(HashFn, u64, u64)> = HashFn::ALL
            .iter()
            .map(|&hash| {
                (hash, Config::new(hash, 24, Shape::Pruned { b: 24 }).verify_compressions(),
                 Config::new(hash, 24, Shape::Layered).verify_compressions())
            })
            .collect();
        assert_eq!(table, vec![
            (HashFn::Keccak256, 260, 406),
            (HashFn::Blake2s, 297, 461),
            (HashFn::Sha256, 297, 461),
        ]);
    }

    /// Only the heights, the kept subtrees and the lifetimes of the note make a configuration.
    #[test]
    fn unsupported_configurations_are_rejected() {
        for (h, b, ok) in [(24, 11, false), (24, 25, false), (18, 10, false), (21, 21, false), (20, 20, true),
                           (20, 14, true), (22, 22, true), (28, 20, true), (28, 9, false)] {
            assert_eq!(std::panic::catch_unwind(|| keccak(h, b)).is_ok(), ok, "h = {h}, b = {b}");
        }
        for (h, ok) in [(20, false), (22, false), (24, true), (25, false), (26, true), (28, true)] {
            let layered = std::panic::catch_unwind(|| Config::new(HashFn::Keccak256, h, Shape::Layered));
            assert_eq!(layered.is_ok(), ok, "layered h = {h}");
        }
        for (lifetime, ok) in [(22, false), (24, true), (25, false), (26, true), (28, true), (30, true), (32, true), (34, false)] {
            let uniform = std::panic::catch_unwind(|| Config::uniform(HashFn::Keccak256, lifetime));
            assert_eq!(uniform.is_ok(), ok, "uniform 2^{lifetime}");
        }
        assert_eq!(Config::pruned(HashFn::Keccak256, 24, 12), keccak(20, 12));
    }

    #[test]
    fn tampered_signatures_are_rejected() {
        let cfg = keccak(24, 10);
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
        bad.forest[2].sub[1].path[SUB_HEIGHT - 1][0] ^= 1;
        cases.push(("sub-tree path", bad));
        let mut bad = sig.clone();
        bad.forest[COORDS - 1].top[TOP_HEIGHT - 1][0] ^= 1;
        cases.push(("top-tree path", bad));
        let mut bad = sig.clone();
        bad.forest[COORDS - 1].sub[1].values[CHILD_CHAINS - 1][N - 1] ^= 1;
        cases.push(("chain value", bad));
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
        // A signature of another configuration of the same key bytes is not accepted.
        let other = Config::new(HashFn::Blake2s, 24, Shape::Pruned { b: 10 });
        assert!(verify(&other, &pk, &m, &sig).is_err());
    }

    /// Pins the key and the signature bytes of one small pruned key per hash, and of a layered
    /// key, so that a change to the addresses, the hash inputs or the serialization cannot pass
    /// unnoticed.
    #[test]
    fn known_answers() {
        let m: Message = std::array::from_fn(|i| (7 * i) as u8);
        let pinned = [
            (HashFn::Keccak256, "d2635fbfb9d5437fe355253ecb48ce0cf8cb460d2d31947d293052ec9043aa80",
             "4eadd73f56f8579456fcab5047d3e759d7fd1b9489188b3ca7e92f66f07d1459", 35006),
            (HashFn::Blake2s, "d68cfa4c9208a64d6ee254d7510b0888d1db7d274507708bc6f3d00c933574d1",
             "1c313dae3782d8f34d6eb7af8870177f6836dd4f9b515cd83a7548fb17ae2ca6", 5683),
            (HashFn::Sha256, "6b32dd84b1e87118d246257185f98e6b590ed7339b1a5590f73ac24485b30737",
             "b518a49081462a7cb25eaf40bfda400a4cbf87e6efda0ecbf6e18e74d934afab", 52171),
        ];
        for (hash, pk_hex, sig_hex, counter) in pinned {
            // `b = 11` is not in `PRUNED`: a small key, quick to build.
            let cfg = Config { hash, h: 24, shape: Shape::Pruned { b: 11 }, coords: COORDS };
            let (sk, pk) = key_gen(&cfg, &seed(1));
            let sig = sign(&sk, &m);
            let digest = keccak::hash(&sig.to_bytes());
            assert_eq!(hex(&pk.to_bytes()), pk_hex, "{hash:?}");
            assert_eq!(hex(&digest), sig_hex, "{hash:?}");
            assert_eq!(sig.layers[0].counter, counter, "{hash:?}");
        }
        // the layered key of height 24 with 8 coordinates, then the layered keys of 2^24 and 2^26
        let layered = [
            (28, "2492dd3037f80e1b3faab766eb0e7c8c10bf8349ca6c28be341e0c6c46f6a3c2",
             "0a4261952fd31e43992807aaabdead9a52c32f852df8509db3100919fc25c861"),
            (24, "fb3aae0d8f9f3fda20922f979db339c95b988a6e371cd7b92746aa232a8709ca",
             "e1e7a263f67610465d124b803d3e4b95e51180799bcef7e4f252f80d26b098ee"),
            (26, "2dac2481768713609f51383dd77963cecb5874939f2fc7f1d8dcbed10eeabb9c",
             "ce3257f38d569c8ed1e79ffa7aa139a3253a0cd7fa34e073dc1ef95abb66fed4"),
        ];
        for (lifetime, pk_hex, sig_hex) in layered {
            let cfg = Config::uniform(HashFn::Keccak256, lifetime);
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
        for hash in HashFn::ALL {
            let addresses = addresses_of(|| {
                key_gen(&Config::new(hash, 20, Shape::Pruned { b: 8 }), &seed(3));
            });
            let distinct: std::collections::BTreeSet<_> = addresses.iter().collect();
            assert_eq!(distinct.len(), addresses.len(), "{hash:?}");
        }
    }

    /// One seed under two configurations gives unrelated keys: two pruning heights, or two heights.
    #[test]
    fn configurations_do_not_share_keys() {
        let a = configured_seed(&keccak(24, 12), &seed(5));
        assert_ne!(a, configured_seed(&keccak(24, 13), &seed(5)));
        assert_ne!(a, configured_seed(&keccak(22, 12), &seed(5)));
        assert_ne!(a, configured_seed(&Config::new(HashFn::Keccak256, 24, Shape::Layered), &seed(5)));
        assert_ne!(a, configured_seed(&Config::new(HashFn::Blake2s, 24, Shape::Pruned { b: 12 }), &seed(5)));
        let layered = UNIFORM.map(|(lifetime, _, _)| configured_seed(&Config::uniform(HashFn::Keccak256, lifetime), &seed(5)));
        let distinct: std::collections::BTreeSet<_> = layered.iter().collect();
        assert_eq!(distinct.len(), UNIFORM.len(), "2^24, 2^26 and 2^28 share the height 24, not the key");
    }

    /// The signature's randomizer is the first attempt of the message's walk that lands, and the
    /// attempts before it are not `R - 1, R - 2, ...`. A layered key takes `R_0`.
    #[test]
    fn the_signer_takes_the_first_landing_attempt() {
        let (sk, _) = key_gen(&keccak(24, 10), &seed(4));
        let pp = &sk.pp;
        for t in 0..4u8 {
            let m: Message = std::array::from_fn(|i| t.wrapping_mul(17) ^ i as u8);
            let walk = randomizer_walk(pp, &sk.master, &m);
            assert_eq!(walk.step[0] & 1, 1);
            let lands = |rho: &Randomizer| sk.top.contains(digest_index(pp, 24, COORDS, rho, &m));
            let i = (0u32..).find(|&i| lands(&randomizer(&walk, i))).unwrap();
            let sig = sign(&sk, &m);
            assert_eq!(sig.randomizer, randomizer(&walk, i));
            if i > 0 {
                let previous = u128::from_le_bytes(sig.randomizer).wrapping_sub(u128::from_le_bytes(walk.step));
                assert_eq!(previous.to_le_bytes(), randomizer(&walk, i - 1));
                assert_ne!(previous, u128::from_le_bytes(sig.randomizer).wrapping_sub(1));
            }
        }
        let (sk, _) = key_gen(&Config::uniform(HashFn::Sha256, 24), &seed(4));
        let m = [3u8; MESSAGE_LEN];
        assert_eq!(sign(&sk, &m).randomizer, randomizer_walk(&sk.pp, &sk.master, &m).base);
    }

    #[test]
    fn a_randomizer_attempt_costs_one_compression() {
        for hash in HashFn::ALL {
            let pp = Pp::new(hash, [3u8; PUBLIC_PARAM_LEN]);
            let m = [5u8; MESSAGE_LEN];
            let before = Counted::start();
            let (walk, digests) = (randomizer_walk(&pp, &seed(2), &m), digest_midstate(&pp, &m));
            let fixed = (hash.prefix() + MESSAGE_LEN + hash.tail_pad(MESSAGE_LEN, RANDOMIZER_LEN)) / hash.block();
            assert_eq!(before.spent(), hash.call(MASTER_SECRET_LEN + MESSAGE_LEN) + fixed as u64);
            for i in 0..4 {
                let before = Counted::start();
                let index = index_of_block(&digests.finish(&randomizer(&walk, i)), 24, COORDS);
                assert_eq!(before.spent(), 1, "{hash:?}");
                assert_eq!(index, digest_index(&pp, 24, COORDS, &randomizer(&walk, i), &m));
            }
        }
    }

    /// Pins the byte order of the randomizer derivation and of the digest, and the walk.
    #[test]
    fn randomizer_and_digest_inputs() {
        let pp = Pp::new(HashFn::Keccak256, [3u8; PUBLIC_PARAM_LEN]);
        let m = [5u8; MESSAGE_LEN];
        let walk = randomizer_walk(&pp, &seed(2), &m);
        let input = [&pp.bytes()[..], &adrs_c(&tweak(RANDOMIZER)), &seed(2), &m].concat();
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
        assert_eq!(randomizer(&RandomizerWalk { base: [0; N], step: [0xff; N] }, 5), 5u128.wrapping_neg().to_le_bytes(), "-5");
        let rho = randomizer(&walk, 7);
        let (base, step) = (u128::from_le_bytes(walk.base), u128::from_le_bytes(walk.step));
        assert_eq!(rho, base.wrapping_add(step.wrapping_mul(7)).to_le_bytes(), "R_0 + 7 delta");
        let input = [&pp.bytes()[..], &adrs_c(&tweak(MSG)), &m, &rho].concat();
        assert_eq!(input.len(), 86, "one block");
        assert_eq!(digest_block(&pp, &rho, &m), keccak::hash(&input));
        // BLAKE2s and SHA-256: the block of `P`, then `ADRSc | m | 0^10`, then the randomizer.
        let input = [&pp.bytes()[..], &[0; 48], &adrs_c(&tweak(MSG)), &m, &[0; 10], &rho].concat();
        assert_eq!(input.len(), 64 + 64 + 16);
        let blake = Pp::new(HashFn::Blake2s, pp.bytes());
        assert_eq!(digest_block(&blake, &rho, &m), blake2s::hash(&input));
        let sha = Pp::new(HashFn::Sha256, pp.bytes());
        assert_eq!(digest_block(&sha, &rho, &m), sha256::hash(&input));
    }

    /// Pins where the digest's fields are, and that none of them lies across two 64-bit words: the
    /// codeword indices are the first 16 bytes, then the children, the super-children and the index.
    #[test]
    fn digest_fields() {
        let pp = Pp::new(HashFn::Keccak256, [3u8; PUBLIC_PARAM_LEN]);
        let (m, rho) = ([5u8; MESSAGE_LEN], [7u8; N]);
        let d = digest_block(&pp, &rho, &m);
        let word = |w: usize| u64::from_le_bytes(d[8 * w..][..8].try_into().unwrap());
        for h in HEIGHTS {
            let (index, _) = message_digest(&pp, h, COORDS, &rho, &m);
            assert_eq!(index, word(3) >> 16 & ((1 << h) - 1));
            assert!(INDEX_OFFSET % 64 + h <= 64, "the index lies across two words");
        }
        let (_, marks) = message_digest(&pp, 24, COORDS, &rho, &m);
        for (c, mark) in marks.iter().enumerate() {
            assert_eq!(mark.super_child as u64, word(2 + (48 + 4 * c) / 64) >> ((48 + 4 * c) % 64) & 15);
            for j in 0..SUBS {
                let at = 3 * (2 * c + j);
                assert_eq!(mark.child[j] as u64, word(2) >> at & 7, "child {c} {j}");
                assert_eq!(mark.word[j], d[2 * c + j], "codeword index {c} {j}");
                assert!(at % 64 + SUB_HEIGHT <= 64, "a child lies across two words");
            }
            assert!((48 + 4 * c) % 64 + TOP_HEIGHT <= 64, "a super-child lies across two words");
        }
        assert_eq!(INDEX_OFFSET, 208);
        // With fewer coordinates the fields are packed the same way from bit 0, read bit by bit here.
        let bit = |i: usize| (d[i / 8] >> (i % 8) & 1) as usize;
        let field = |at: usize, bits: usize| (0..bits).map(|k| bit(at + k) << k).sum::<usize>();
        for coords in [6, 7] {
            let (index, marks) = message_digest(&pp, 24, coords, &rho, &m);
            assert_eq!(index as usize, field(26 * coords, 24), "{coords} coordinates");
            assert_eq!(marks.len(), coords);
            for (c, mark) in marks.iter().enumerate() {
                assert_eq!(mark.super_child, field(22 * coords + 4 * c, 4));
                for j in 0..SUBS {
                    assert_eq!(mark.child[j], field(16 * coords + 3 * (2 * c + j), 3));
                    assert_eq!(mark.word[j], d[2 * c + j]);
                }
            }
            assert!(digest_bits(24, coords) <= 256);
        }
    }

    /// Pins the encoding's input, `P | ADRSc(WOTS_ENC, e) | message | pad | counter`, and its costs:
    /// the verifier pays the whole input (as much as without the pad), the signer the whole blocks
    /// once and 1 per counter, for the forest key of 8, 7 and 6 coordinates at the bottom and for a
    /// 16-byte root above. The only pad is SHA-256's 10 zero bytes after a key of 7 coordinates.
    #[test]
    fn encoding_absorbs_the_message_and_the_counter() {
        let key: ForestKey = (0..COORDS).map(|c| std::array::from_fn(|half| [(2 * c + half) as u8; N])).collect();
        let pp = Pp::new(HashFn::Keccak256, [3u8; PUBLIC_PARAM_LEN]);
        let ots = OtsKey { layer: 0, tree: 0, leaf: 77 };
        let input = [&pp.bytes()[..], &adrs_c(&ots.tweak(WOTS_ENC)), &forest_key_bytes(&key), &5u32.to_be_bytes()].concat();
        assert_eq!(input.len(), 298);
        assert_eq!(encode(&pp, &OtsKey { layer: 0, tree: 0, leaf: 77 }, &forest_key_bytes(&key), 5), codeword(keccak::hash(&input)[..N].try_into().unwrap()));
        let seven = forest_key_bytes(&key[..7]);
        let sha = Pp::new(HashFn::Sha256, [3u8; PUBLIC_PARAM_LEN]);
        let input = [&sha.bytes()[..], &[0; 48], &adrs_c(&ots.tweak(WOTS_ENC)), &seven, &[0; 10], &5u32.to_be_bytes()].concat();
        assert_eq!(encode(&sha, &ots, &seven, 5), codeword(sha256::hash(&input)[..N].try_into().unwrap()));
        for hash in HashFn::ALL {
            let pp = Pp::new(hash, [3u8; PUBLIC_PARAM_LEN]);
            for (layer, message) in [(0, forest_key_bytes(&key)), (0, seven.clone()), (0, forest_key_bytes(&key[..6])), (1, vec![9u8; N])] {
                let pad = hash.tail_pad(message.len(), COUNTER_LEN);
                assert_eq!(pad, if hash == HashFn::Sha256 && message.len() == 7 * 32 { 10 } else { 0 });
                let ots = OtsKey { layer, tree: 3, leaf: 77 };
                let before = Counted::start();
                let expected = encode(&pp, &ots, &message, 5);
                assert_eq!(before.spent(), hash.call(message.len() + COUNTER_LEN));
                let before = Counted::start();
                let state = encoding_midstate(&pp, &ots, &message);
                assert_eq!(before.spent(), ((hash.prefix() + message.len() + pad) / hash.block()) as u64);
                let before = Counted::start();
                assert_eq!(encode_from(&state, 5), expected);
                assert_eq!(before.spent(), 1, "one compression per counter, {hash:?}");
            }
        }
    }

    #[test]
    fn wots_encoding_takes_about_14670_tries() {
        let pp = Pp::new(HashFn::Keccak256, [7u8; PUBLIC_PARAM_LEN]);
        let tries: u64 = (0..100u32)
            .map(|e| u64::from(wots_encode(&pp, &OtsKey { layer: 0, tree: 0, leaf: e }, &[e as u8; 256]).unwrap().0) + 1)
            .sum();
        let mean = tries as f64 / 100.0;
        assert!((7300.0..29300.0).contains(&mean), "mean tries {mean}");
    }
}
