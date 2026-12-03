//! FORS (FIPS 205 section 8): the few-time signature under each bottom leaf.
//!
//! An instance has `k` trees of height `a` ([`Config::k`], [`Config::a`]): 24 trees of height 10, or
//! 19 and 23 trees of height 9 for the layered keys of the lifetimes `2^24` and `2^26` ([`UNIFORM`]).
//! A leaf hashes a secret; one derivation from the seed gives the secrets of two sibling leaves, `2u`
//! and `2u + 1`, the two halves of its output (FIPS 205's `fors_skGen` takes one per hash); a tree is
//! hashed up to its root, and the FORS key is `T_k` over the `k` roots, one 16-byte hash
//! (FIPS 205's `fors_pkFromSig`), which the bottom WOTS+C key signs. The digest picks a leaf in every
//! tree; the opening reveals its secret and its path.
//!
//! Every hash of an instance carries the address of the bottom WOTS+C key that signs its key (layer
//! 0, its tree and key pair, FIPS 205's split of the index).

use crate::*;

/// One tree's opening: the picked leaf's secret, then its path from the leaf up (`a` nodes, the last
/// one the other child of the root).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForsTreeOpening {
    pub secret: Digest,
    pub path: Vec<Digest>,
}

/// What a signature carries for FORS: one opening per tree.
pub type ForsOpening = Vec<ForsTreeOpening>;

/// The address of node `j` at height `z` of tree `c` (a leaf at `z = 0`): its tree index
/// `c 2^(a - z) + j` counts across the trees.
fn node_tweak(inst: &OtsKey, a: usize, c: usize, z: usize, j: usize) -> Tweak {
    inst.tweak(FORS_TREE).word2(z as u32).word3(((c << (a - z)) + j) as u32)
}

/// The secrets of the sibling leaves `2u` and `2u + 1` of tree `c`: the two halves of one derivation,
/// `P | ADRS(FORS_PRF, tree index c 2^a + 2u) | S`.
pub fn fors_secret_pair(pp: &Pp, master: &MasterSecret, inst: &OtsKey, a: usize, c: usize, u: usize) -> [Digest; 2] {
    th_pair(pp, &inst.tweak(FORS_PRF).word3(((c << a) + 2 * u) as u32), master)
}

/// The secret of leaf `s` of tree `c`: its half of its pair's derivation.
pub fn fors_secret(pp: &Pp, master: &MasterSecret, inst: &OtsKey, a: usize, c: usize, s: usize) -> Digest {
    fors_secret_pair(pp, master, inst, a, c, s / 2)[s & 1]
}

/// Leaf `s` of tree `c`: `F` of its secret.
fn fors_leaf(pp: &Pp, inst: &OtsKey, a: usize, c: usize, s: usize, secret: &Digest) -> Digest {
    th(pp, &node_tweak(inst, a, c, 0, s), secret)
}

/// Node `j` at height `z` of tree `c`, from its two children.
fn fors_node(pp: &Pp, inst: &OtsKey, a: usize, c: usize, z: usize, j: usize, left: &Digest, right: &Digest) -> Digest {
    th_digests(pp, &node_tweak(inst, a, c, z, j), &[*left, *right])
}

/// `T_k` over the roots, in tree order: the FORS key.
fn fors_key(pp: &Pp, inst: &OtsKey, roots: &[Digest]) -> Digest {
    th_digests(pp, &inst.tweak(FORS_ROOTS), roots)
}

/// `fors_sign` and the key it opens, each tree built once: the FORS key of the instance signed by the
/// bottom WOTS+C key `inst`, with `leaves.len()` trees of height `a`, and its opening at `leaves`.
pub fn fors_open(pp: &Pp, master: &MasterSecret, inst: &OtsKey, a: usize, leaves: &[usize]) -> (Digest, ForsOpening) {
    let (roots, opening): (Vec<Digest>, ForsOpening) = leaves
        .iter()
        .enumerate()
        .map(|(c, &s)| {
            let secrets: Vec<Digest> = (0..1 << (a - 1)).flat_map(|u| fors_secret_pair(pp, master, inst, a, c, u)).collect();
            let mut levels = vec![secrets.iter().enumerate().map(|(t, secret)| fors_leaf(pp, inst, a, c, t, secret)).collect::<Vec<_>>()];
            for z in 1..=a {
                let below = &levels[z - 1];
                let up = (0..below.len() / 2).map(|j| fors_node(pp, inst, a, c, z, j, &below[2 * j], &below[2 * j + 1])).collect();
                levels.push(up);
            }
            let path = (0..a).map(|z| levels[z][(s >> z) ^ 1]).collect();
            (levels[a][0], ForsTreeOpening { secret: secrets[s], path })
        })
        .unzip();
    (fors_key(pp, inst, &roots), opening)
}

/// `fors_pkFromSig`: the FORS key an opening reaches at `leaves`; one tree per leaf.
pub fn fors_recover(pp: &Pp, inst: &OtsKey, a: usize, leaves: &[usize], opening: &[ForsTreeOpening]) -> Digest {
    assert_eq!(leaves.len(), opening.len());
    let roots: Vec<Digest> = leaves
        .iter()
        .zip(opening)
        .enumerate()
        .map(|(c, (&s, tree))| {
            let leaf = fors_leaf(pp, inst, a, c, s, &tree.secret);
            tree.path.iter().enumerate().fold(leaf, |current, (z, sibling)| {
                let (left, right) = if (s >> z) & 1 == 0 { (current, *sibling) } else { (*sibling, current) };
                fors_node(pp, inst, a, c, z + 1, s >> (z + 1), &left, &right)
            })
        })
        .collect();
    fors_key(pp, inst, &roots)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An instance of 24 trees of height 10 costs `24 * (2^9 + 2^11 - 1) + 1` calls (per tree `2^(a-1)`
    /// derivations, `2^a` leaves and `2^a - 1` nodes, then `T_k`), and an opening costs per tree a leaf
    /// and `a` nodes, then `T_k`, to recover.
    #[test]
    fn fors_costs() {
        let master = [9u8; MASTER_SECRET_LEN];
        let inst = OtsKey { layer: 0, tree: 0, leaf: 3 };
        let (k, a) = (FORS_TREES, FORS_HEIGHT);
        for hash in HashFn::ALL {
            let pp = Pp::new(hash, [5u8; PUBLIC_PARAM_LEN]);
            let c = |payload: usize| hash.call(payload);
            let leaves: Vec<usize> = (0..k).map(|t| (t * 97 + 5) % (1 << a)).collect();
            let before = Counted::start();
            let (key, opening) = fors_open(&pp, &master, &inst, a, &leaves);
            let per_tree = (1u64 << (a - 1)) * c(MASTER_SECRET_LEN) + (1u64 << a) * c(N) + ((1u64 << a) - 1) * c(2 * N);
            assert_eq!(before.spent(), k as u64 * per_tree + c(k * N), "{hash:?}");
            if hash == HashFn::Keccak256 {
                assert_eq!(before.spent(), (k * (512 + 2 * 1024 - 1) + 1 + 3) as u64, "T_k over 24 roots is 4 permutations");
            }
            assert!(opening.iter().all(|tree| tree.path.len() == a));
            for (c, (tree, &s)) in opening.iter().zip(&leaves).enumerate() {
                assert_eq!(tree.secret, fors_secret(&pp, &master, &inst, a, c, s), "the opened secret, tree {c}");
            }

            let before = Counted::start();
            assert_eq!(fors_recover(&pp, &inst, a, &leaves, &opening), key);
            assert_eq!(before.spent(), k as u64 * (c(N) + a as u64 * c(2 * N)) + c(k * N), "{hash:?}");

            let mut bad = opening.clone();
            bad[2].secret[0] ^= 1;
            assert_ne!(fors_recover(&pp, &inst, a, &leaves, &bad), key);
            let mut bad = opening.clone();
            bad[k - 1].path[a - 1][0] ^= 1;
            assert_ne!(fors_recover(&pp, &inst, a, &leaves, &bad), key);
            let mut other = leaves.clone();
            other[0] ^= 1;
            assert_ne!(fors_recover(&pp, &inst, a, &other, &opening), key);
        }
    }

    /// Building an instance hashes every FORS call once, each at its own address (with the instance
    /// of a layered key, whose tree is not 0).
    #[test]
    fn fors_addresses_are_distinct() {
        let pp = Pp::new(HashFn::Keccak256, [5u8; PUBLIC_PARAM_LEN]);
        let inst = OtsKey { layer: 0, tree: 0x1234, leaf: 77 };
        let leaves = vec![0usize; FORS_TREES];
        let addresses = addresses_of(|| {
            fors_open(&pp, &[9u8; MASTER_SECRET_LEN], &inst, FORS_HEIGHT, &leaves);
        });
        let distinct: std::collections::BTreeSet<_> = addresses.iter().collect();
        assert_eq!(addresses.len(), FORS_TREES * (512 + 2 * 1024 - 1) + 1);
        assert_eq!(distinct.len(), addresses.len());
    }
}
