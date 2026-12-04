// CREDIT: adapted from leanVM's SPHINCS crate (https://github.com/leanEthereum/leanVM, crates/lean_sphincs),
// MIT OR Apache-2.0, see licenses/leanVM-LICENSE-MIT and licenses/leanVM-LICENSE-APACHE.
// Re-parameterized to the leanSphincs candidate (leanSPHINCS.tex): FORS as the few-time signature,
// WOTS+C with 64 chains of length 4 and target sum 128, over Keccak-256, and two toggles: the lifetime
// (about 2^24 to 2^32 signatures) and the shape (one pruned tree of height 20 to 28, or a hypertree of
// height 24 to 28 whose key builds the top layer only).

//! The leanSphincs candidate.
//!
//! The one hash function is Keccak-256 (Ethereum's `keccak256`). Every tweakable hash is FIPS 205's
//! (SLH-DSA) `Th(P, ADRS, M)`, Keccak-256 of `P | ADRS | M` truncated to `n = 16` bytes, with the full
//! 32-byte address `ADRS` (FIPS 205's SHAKE layout). The key derivations, the randomizer and the
//! message digest have no address, after leanVM's leanSPHINCS, with two changes for speed: one
//! derivation gives two secrets (two WOTS+C chain starts, or the secrets of two sibling FORS leaves),
//! and the digest puts the index first and the randomizer last (the index first in its bytes, the
//! randomizer last in the input of its calls), so that a grinding attempt is one permutation.
//!
//! [`key_gen`] has one step that the specification does not have: it first hashes the configuration
//! into the seed ([`configured_seed`]), then runs the specification's key generation on the result
//! ([`key_gen_from_sk_seed`]).
//!
//! Every hash call goes through the module `hash`, which also counts the Keccak-f permutations of the
//! specification's calls (thread-local) so tests can check the note's costs. The configured seed is
//! one more hash, which the cost model does not count.

mod hash;
pub use hash::*;
mod wots;
pub use wots::*;
mod fors;
pub use fors::*;
mod scheme;
pub use scheme::*;

/// `n`: hash value and Merkle node length, in bytes.
pub const N: usize = 16;
pub type Digest = [u8; N];

pub const PUBLIC_PARAM_LEN: usize = 16;
pub type PublicParam = [u8; PUBLIC_PARAM_LEN];

/// The master secret of a key: FIPS 205's `SK.seed`.
pub const MASTER_SECRET_LEN: usize = 32;
pub type MasterSecret = [u8; MASTER_SECRET_LEN];

pub const RANDOMIZER_LEN: usize = 16;
pub type Randomizer = [u8; RANDOMIZER_LEN];

pub const MESSAGE_LEN: usize = 32;
pub type Message = [u8; MESSAGE_LEN];

pub const COUNTER_LEN: usize = 4;

/// Bits per WOTS chunk: chains of `2^W = 4` positions, i.e. 3 hash steps.
pub const W: usize = 2;
pub const CHAIN_LEN: usize = 1 << W;
/// Number of WOTS chains.
pub const V: usize = 64;
/// WOTS+C target sum of the signed positions.
pub const TARGET_SUM: usize = 128;

/// FORS of the pruned keys and of the layered keys of `2^28` to `2^32`: `k = 24` trees of height
/// `a = 10`.
pub const FORS_TREES: usize = 24;
pub const FORS_HEIGHT: usize = 10;

/// The heights `h` of a pruned key, one per lifetime: the full key is proved for about
/// `16.8 * 2^h` to `17.6 * 2^h` signatures; a pruned key lasts much less (6,036 to 24.71M
/// signatures, formal/sphincs/README.md).
pub const HEIGHTS: [usize; 5] = [20, 22, 24, 26, 28];
/// The layered keys, one per lifetime: `(log2 lifetime, h, k, a)`. The lifetimes `2^24` and `2^26`
/// share the height 24 with `2^28` and use a lighter FORS. A layered key ([`Shape::Layered`]) is also
/// called uniform (here, in [`Config::uniform`], and in scripts/scheme.py).
pub const UNIFORM: [(usize, usize, usize, usize); 5] =
    [(24, 24, 19, 9), (26, 24, 23, 9), (28, 24, 24, 10), (30, 26, 24, 10), (32, 28, 24, 10)];
/// The kept subtree heights `b` of a pruned key besides the full key `b = h`: those whose
/// lifetime is proved in Lean (`PRUNED` in scripts/scheme.py); `b = 20` at `h = 20` is the full key.
pub const PRUNED: [usize; 6] = [8, 10, 12, 13, 14, 20];

/// The layer heights of a layered key of height `h`, top layer first: three layers, a top layer of 10
/// (about 41 s of key generation on a Ledger) and two equal bottom layers of 7 to 9. Panics unless
/// `h` is 24, 26 or 28.
pub fn layered_heights(h: usize) -> &'static [usize] {
    match h {
        24 => &[10, 7, 7],
        26 => &[10, 8, 8],
        28 => &[10, 9, 9],
        _ => panic!("no layered split for h = {h}"),
    }
}

pub const MAX_ENCODING_ATTEMPTS: u64 = 1 << 32;

pub const PUB_KEY_SIZE: usize = N + PUBLIC_PARAM_LEN;
/// Bytes a tree layer adds besides its path: the WOTS+C counter and the 64 chain values.
pub const LAYER_SIZE: usize = COUNTER_LEN + V * N;

/// The shape of a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    /// One tree of height `h`; the key builds a kept subtree of `2^b` leaves (`b = h` is the full
    /// key) and the signer grinds its randomizer into it.
    Pruned { b: usize },
    /// A hypertree split by [`layered_heights`]; the key builds the top layer only, the signer
    /// the lower trees on the way, and no randomizer is ground.
    Layered,
}

/// One of the configurations: a height, a shape and the FORS shape (`k` trees of height `a`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Config {
    h: usize,
    shape: Shape,
    k: usize,
    a: usize,
}

impl Config {
    /// A key with FORS of 24 trees of height 10. Panics unless a pruned key has `h` in [`HEIGHTS`]
    /// and keeps `b = h` or `b` in [`PRUNED`], and a layered key has `h` = 24, 26 or 28.
    pub fn new(h: usize, shape: Shape) -> Self {
        match shape {
            Shape::Pruned { b } => {
                assert!(HEIGHTS.contains(&h), "h = {h}");
                assert!(b == h || PRUNED.contains(&b), "b = {b}");
            }
            Shape::Layered => {
                assert!(UNIFORM.iter().any(|&(_, hh, k, a)| hh == h && (k, a) == (FORS_TREES, FORS_HEIGHT)), "h = {h}")
            }
        }
        Self { h, shape, k: FORS_TREES, a: FORS_HEIGHT }
    }

    /// The pruned key of lifetime about `2^log2_lifetime` (`h = log2_lifetime - 4`) keeping `2^b` leaves.
    /// Panics as [`Config::new`] does: unless `h` is in [`HEIGHTS`], and `b = h` or `b` is in [`PRUNED`].
    pub fn pruned(log2_lifetime: usize, b: usize) -> Self {
        Self::new(log2_lifetime.checked_sub(4).expect("lifetime"), Shape::Pruned { b })
    }

    /// The layered key of lifetime about `2^log2_lifetime` ([`UNIFORM`]): `2^24` and `2^26` have
    /// height 24 and FORS of 19 and 23 trees of height 9. Panics unless `log2_lifetime` is 24, 26, 28,
    /// 30 or 32.
    pub fn uniform(log2_lifetime: usize) -> Self {
        let &(_, h, k, a) = UNIFORM.iter().find(|u| u.0 == log2_lifetime).expect("lifetime");
        Self { h, shape: Shape::Layered, k, a }
    }

    /// `k`, the number of FORS trees.
    pub fn k(&self) -> usize {
        self.k
    }

    /// `a`, the height of a FORS tree.
    pub fn a(&self) -> usize {
        self.a
    }

    pub fn h(&self) -> usize {
        self.h
    }

    pub fn shape(&self) -> Shape {
        self.shape
    }

    /// The layer heights, bottom layer first; one layer for a pruned key.
    pub fn layers(&self) -> Vec<usize> {
        match self.shape {
            Shape::Pruned { .. } => vec![self.h],
            Shape::Layered => layered_heights(self.h).iter().rev().copied().collect(),
        }
    }

    /// The height of the bottom layer: `h` for a pruned key.
    pub fn bottom(&self) -> usize {
        match self.shape {
            Shape::Pruned { .. } => self.h,
            Shape::Layered => *layered_heights(self.h).last().unwrap(),
        }
    }

    /// Bits of the index below layer `layer` (counted from the bottom), which must be a layer of the
    /// key.
    pub(crate) fn below(&self, layer: usize) -> usize {
        self.layers()[..layer].iter().sum()
    }

    /// Height of the kept subtree of the top layer.
    pub fn kept(&self) -> usize {
        match self.shape {
            Shape::Pruned { b } => b,
            Shape::Layered => layered_heights(self.h)[0],
        }
    }

    /// The digest's parts, in bytes (FIPS 205 Algorithm 19's, read index first): the FORS leaves
    /// `MD = ceil(k a / 8)`, the bottom layer's tree `TB = ceil((h - h_bottom) / 8)` and its leaf
    /// `LB = ceil(h_bottom / 8)`.
    pub fn digest_parts(&self) -> (usize, usize, usize) {
        let bottom = self.bottom();
        ((self.k * self.a).div_ceil(8), (self.h - bottom).div_ceil(8), bottom.div_ceil(8))
    }

    /// `DIGEST_BYTES = MD + TB + LB`, the bytes `H_msg` outputs.
    pub fn digest_bytes(&self) -> usize {
        let (md, tb, lb) = self.digest_parts();
        md + tb + lb
    }

    /// The digest calls that give them, 32 bytes each.
    pub fn digest_calls(&self) -> usize {
        self.digest_bytes().div_ceil(32)
    }

    /// Bytes of the FORS opening: per tree a secret and its path of `a` nodes.
    pub fn fors_size(&self) -> usize {
        self.k * (self.a + 1) * N
    }

    /// Bytes of a signature: the randomizer, the FORS opening, then per layer the counter, the chain
    /// values and the path.
    pub fn sig_size(&self) -> usize {
        RANDOMIZER_LEN + self.fors_size() + self.layers().len() * LAYER_SIZE + self.h * N
    }

    /// Permutations of one verification of an accepted signature: the digest (one per call), per FORS
    /// tree the leaf and `a` nodes, `T_k` over the roots, and per layer the encoding, the chain steps
    /// that complete the 128 signed positions, the one-time leaf and the path.
    pub fn verify_permutations(&self) -> u64 {
        let c = th_permutations;
        let digest = self.digest_calls() as u64 * keccak::permutations(DIGEST_INPUT_LEN);
        let fors = self.k as u64 * (c(N) + self.a as u64 * c(2 * N)) + c(self.k * N);
        let layers: u64 = self
            .layers()
            .iter()
            .map(|&height| {
                c(N + COUNTER_LEN) + (V * (CHAIN_LEN - 1) - TARGET_SUM) as u64 * c(N) + c(V * N) + height as u64 * c(2 * N)
            })
            .sum();
        digest + fors + layers
    }
}

/// The baseline: one tree of height 24, a full key.
pub const BASELINE_SIG_SIZE: usize = 5652;
/// Permutations of one baseline verification: digest 2, FORS 24 * 11 and `T_k` 4, encoding 1,
/// chains 192 - 128, leaf 8, path 24.
pub const BASELINE_VERIFY_PERMUTATIONS: u64 = 367;

const _: () = assert!(W * V == 8 * N);
const _: () = assert!(TARGET_SUM < V * (CHAIN_LEN - 1));
const _: () = assert!(RANDOMIZER_LEN + FORS_TREES * (FORS_HEIGHT + 1) * N + LAYER_SIZE + 24 * N == BASELINE_SIG_SIZE);
const _: () = assert!(PUB_KEY_SIZE == 32);
const _: () = assert!(PRUNED[PRUNED.len() - 1] <= HEIGHTS[0]); // b = 20 at h = 20 is the full key
