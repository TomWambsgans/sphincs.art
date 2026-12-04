# The scheme in Lean

`FORS` (`lakefile.toml`, namespace `FORS`) is the Lean library of leanSPHINCS: a hypertree of WOTS+C
keys with FORS as the few-time signature, with leanVM's leanSPHINCS layout (`P` and SK.prf from the
seed, FIPS 205's PRF, PRF_msg and H_msg) except for two changes: at 16 bytes the secrets are derived two per
hash (the WOTS+C chain starts and the FORS secrets), and the digest's order (its calls put the randomizer
last, its bytes the index first, so that a grinding attempt is one hash). This file documents the scheme as the library models it
([Scheme.lean](FORS/Scheme.lean)); the proof route is in [PROOF.md](PROOF.md).

## The three hash sizes

The scheme has a hash size `n` (`Params.hashBytes`): 16, 20 or 24 bytes, for the levels of 127, 159
and 191 bits. A hash output is 32 bytes (Keccak-256), and a hash value is its first `n` bytes
(`truncateHash`; `Digest` is a vector of `D = 8 n` bits, `digestBits`). Every node, chain value, secret
and randomizer and the public parameter `P` is a hash value; the public key is `P` and the root, `2 n`
bytes; the seed and SK.prf stay 32 bytes. The size comes with the WOTS+C code (`Params.code`):

| `n` | chains of length 4 | compact, chains of length 16 | secrets per derivation |
| ---: | --- | --- | ---: |
| 16 | 64 chains, target sum 128 (`Params.pruned`, `Params.layered`) | 32 chains, target sum 301 (`Params.compactPruned`, `Params.compactLayered`) | 2 |
| 20 | 80 chains, target sum 156 (`Params.pruned20`, `Params.layered20`) | 40 chains, target sum 367 (`Params.compactPruned20`, `Params.compactLayered20`) | 1 |
| 24 | 96 chains, target sum 183 (`Params.pruned24`, `Params.layered24`) | 48 chains, target sum 432 (`Params.compactPruned24`, `Params.compactLayered24`) | 1 |

Three rules depend on the size; the model has one definition for the three sizes in each case:

* **Derivations.** A derivation gives `secretsPerHash = ⌊32 / n⌋` secrets. At 16 bytes, two: the two
  halves of its output. At 20 and 24 bytes an output holds one secret, its first `n` bytes, and every
  chain start and every FORS secret has its own derivation (`hashHalf`, `chainPair`, `leafPair`,
  `keygenDomainFields`).
* **The randomizer.** One hash at every size: its first `n` bytes are the base randomizer `R0`, and its
  other `32 - n` bytes, zero-extended to `n` bytes, with the lowest bit set, the step `δ` (`upperHash`,
  `walkStep`, `deriveRandomizer`). At 16 bytes the step has 16 bytes; at 20 bytes it has 12, at 24
  bytes 8, and its upper bytes are zero.
* **The digest.** As many 32-byte calls as its fields need (`digestCalls`), at every size.

The sections below give the lengths with `n` and the figures of 16 bytes, those of the first code
(64 chains) unless said otherwise. The Rust crate implements the signer-friendly parameters at 16
bytes only; the two other sizes and the compact codes have EVM verifiers and a Python reference
([PROOF.md](PROOF.md)).

## The hypertree

The scheme has a height `h ≤ 28` (`totalHeight`) and a shape (`Params`): a pruned key
(`Params.pruned`) is one tree of height `h` of which key generation builds a kept subtree of height
`b` (`subtreeHeight`; `b = h` is the full key); a layered key (`Params.layered`) is a hypertree of `d`
layers (`numLayers`) whose layers below the top share one height `ℓ ≥ 6` (`lowerHeight`) and whose top
layer has the rest, all built (`b = h`): three layers at 127 bits, three or four (10 + 6 + 6 + 6) at 159
and 191 bits. Layers are numbered from the top (`topLayer = 0`); addresses
count them from the bottom (`layerAddress`).

Every leaf of a layer is a WOTS+C key of `v` chains of `2^w` positions and target sum `T`
(`numChains`, `chainLength`, `targetSum`), one of the six codes of the table above: at 16 bytes, 64
chains of 4 positions and target sum 128 (the compact code has 32
chains of 16 positions and target sum 301, read as `base_2b(d, 4, 32)`, and what follows gives the
figures of the 64 chains). A
key signs an `n`-byte message: the FORS key at the bottom layer, the root of the tree below at a layer
above (`rootPayload`). The encoding hashes `P || ADRS(WOTS_ENC) || message || BE32(counter)`
(`Concrete.encode`) and reads the `n`-byte output `d` as FIPS 205's `base_2b(d, w, v)` (`base_2b(d, 2, 64)`
at 16 bytes), most
significant first: with two-bit digits the digit of chain `i` is `(d[i / 4] >> (6 - 2 (i mod 4))) & 3`
(`TargetSum.digitOffset`), as in leanVM. The signer searches the counter until the digits sum to `T`,
at most `2^32` counters (`encodingAttemptLimit`); at 16 bytes the expected search is 14,670 calls (`2^128` over the
23,195,210,617,839,120,199,658,819,909,693,679 codewords of digit sum 128, about `2^114.16`). Each of
the six codes has at least `2^(D - 15)` codewords (`Completeness.two_pow_le_codeCount`): about `2^118.0` for the
compact code at 16 bytes, `2^145.9` and `2^150.0` at 20 bytes, `2^178.0` and `2^182.0` at 24 bytes
(`Scheme/Code.lean`).

Pruning: key generation builds the kept subtree of the top layer and, per level above it, a
surrogate sibling, one hash of the seed (`Seeded.surrogate`), and a node (`Seeded.spineNode`), up to
the root; the path of an index above the kept subtree is these surrogates. Verification does not
check that the index lies in the kept subtree: the computed subtree and the surrogate path recover
the root, at every layer (`Completeness.eval_treeFold_pruned_path`). The kept subtree is placed by
`P`: with `s` the `n` bytes of `P` read as a little-endian number, modulo `2^(h - b)`
(`subtreePosition`: the low `h - b` bits of the first bytes of `P`; 0 for a full or a layered key), it
is the leaves `s 2^b` to `(s + 1) 2^b - 1` of the tree, and an index lands when `idx >> b = s`
(`Landed`). The signer grinds its randomizer until the index lands in the kept subtree (next
sections).

## The few-time signature

FORS is `k` trees of `2^a` leaves (`Params.forsTrees`, `Params.forsHeight`); the library is generic
in `(k, a)` and only the certificates fix them. At 159 and 191 bits they are those of
[README.md](README.md): 32 and 39 trees of height 10 for the signer-friendly pruned keys, 19 to 27
trees of height 12 for the compact ones, and trees of height 9 to 11 for the layered keys. At 127
bits, for the signer-friendly parameters: `a = 10` and `k = 24`, the same for every pruning
of a height so that verification does not depend on it (24 is the fewest trees whose cover attack
reaches the `2^(h+4)` signatures of each lifetime), except the layered keys of the lifetimes `2^24`
and `2^26`, both at `h = 24`: 19 and 23 trees of height 9, the fewest of height 9 whose certificate
reaches `2^24` and `2^26` (18 trees do not even reach `2^24` in the cover attack). A leaf is the hash of one
secret. At 16 bytes the secrets are derived from the seed two per hash (FIPS 205's PRF, untruncated): the
derivation of the pair of sibling leaves `(2u, 2u + 1)` of tree `κ`, at `FORS_PRF` with
`word3 = κ 2^a + 2u` (`KeygenDomain.fors`, `leafPair`), gives leaf `2u` its first 16 bytes and leaf
`2u + 1` its last 16 bytes (`forsSecret`, `hashHalf`). Likewise the 64 chain starts of a WOTS+C key are
32 derivations: the derivation at `WOTS_PRF` with `word2 = 2t` gives chain `2t` (its first 16 bytes)
and chain `2t + 1` (its last 16 bytes) (`otsSecrets`). At 20 and 24 bytes every leaf `j` of tree `κ`
has its own derivation, at `word3 = κ 2^a + j`, and every chain `t` its own, at `word2 = t`: the
secret is the first `n` bytes of the output, and the `v` chain starts are `v` derivations. A surrogate
is one derivation, its first `n` bytes.

Every tree is hashed up to its root (levels `1 .. a`), and the few-time key of an instance is
T_k of the `k` roots, one `n`-byte hash (FIPS 205's fors_pkFromSig): `ForsKey` is a `Digest`,
`forsRootsHash` hashes `rootsPayload`, the roots in tree order. The bottom layer's WOTS+C key signs
this `n`-byte key as the layers above sign a root, so every encoding input is
`P || ADRS || n bytes || BE32(counter)`. A `forsNode` at level `j` is the node of tree level
`j + 1`, the root at `j = a - 1` (`rootLevel`).

**Addresses.** Every tweakable hash input is FIPS 205's `PK.seed || ADRS || M`: the `n`-byte `P`,
then the 32-byte address (`fieldBytes`: layer, tree on 12 bytes, type, key pair, `word2`, `word3`,
each big-endian), so the model prefix is `n + 32` bytes (48 at 16 bytes) and the type is bytes `n + 16`
to `n + 19` (32 to 35). The types are FIPS
205's: `WOTS_HASH = 0` (key pair the leaf, `word2` the chain, `word3` the step), `WOTS_PK = 1`,
`TREE = 2` (`word2` the level, `word3` the node), `FORS_TREE = 3`, `FORS_ROOTS = 4`, `WOTS_PRF = 5`
(key pair the leaf, `word2` the first chain of the derivation: `2t` for the pair `t` at 16 bytes, the
chain above), `FORS_PRF = 6`, then `WOTS_ENC = 7` and `SURROGATE = 11`
(`word2` the level) (`hashDomainFields`, `keygenDomainFields`); 8 to 10 are unused. The key, the
randomizer and the digest have no address (next section). A FORS address is at layer 0 with FIPS
205's split of the index at the bottom layer: tree `idx >> h_bottom` (`instanceTree`), key pair
`idx mod 2^h_bottom` (`instanceKeypair`), the bottom WOTS+C key that signs the instance's key
(`instanceFields`). FORS_TREE carries the height `z` (0 for a leaf) in `word2` and the tree index
`κ 2^(a - z) + j` in `word3` (`forsTreeIndex`); FORS_PRF carries in `word3` the first leaf of the
derivation, `κ 2^a + 2u` for the pair `u` at 16 bytes and the leaf's `κ 2^a + j` above. The address bytes determine the fields (`fieldBytes_injective`), the fields determine the
call among the in-range ones
(`hashFields_injective`, `HashDomain.InRange`: a node index below `2^(a - z)` at height `z`, which
every call of the scheme has; `deriveFields_injective`), and the types separate the seed derivations
from the verifier's hashes (`derive_tag_ne_hash_tag`).

An opening is one secret and its path of `a` nodes per tree, the siblings at heights `0 .. a - 1`,
the last one the other child of the root, so the signature carries `k` openings of `n (a + 1)`
bytes (`signature_size`: `n + n k (a + 1) + (4 + n v) d + n h` bytes in all). The verifier folds all
`a` levels of every tree and hashes the `k` roots
with T_k. The signer computes an instance's FORS key in
`forsKeyCost = k (c 2^(a-1) - 1) + 1` hashes, with `c = forsNodeFactor`: 5 at 16 bytes (per tree
`2^(a-1)` derivations, one per pair
of sibling leaves, `2^a` leaves and `2^a - 1` nodes, then T_k; `hashCalls_forsKey`), 61,417 for 24
trees of height 10, and 6 at 20 and 24 bytes (`2^a` derivations per tree), 98,273 for 32 trees of
height 10. It opens one tree in `treeOpenCost = c 2^(a-1) - a - 2` (2,548 for `a = 10` at 16 bytes,
3,060 above):
the derivation of the opened leaf, which at 16 bytes gives its sibling's secret too, the sibling
leaf (the path node at height 0: its hash at 16 bytes, its derivation and its hash above,
`forsSiblingCost`), then a path node at height `z ≥ 1` in `c 2^(z-1) - 1`
(`hashCalls_treeOpen_exact`).

**Verification cost** (`Scheme/VerificationCost.lean`, `Configurations.lean`). The hash is
Keccak-256, which hashes a model input as it is: an input of `n` bytes costs `n / 136 + 1` Keccak-f
permutations (`callCost`: the rate is 136 bytes and the padding takes at least one byte). A tweakable
input has `n + 32 + payload` bytes. A digest call has no address and `3 n + 36` bytes (84, 96, 108), 1
Keccak-f permutation,
so a digest of `c` calls costs `c`. An accepted signature costs `verifyCost`
(`Cost.verification_compressions`): the digest calls, per tree the leaf of `2 n + 32` bytes and `a`
nodes of `3 n + 32` bytes, T_k over `n + 32 + n k` bytes, and at every layer the encoding of
`2 n + 36` bytes, `v (2^w - 1) - T` chain steps of `2 n + 32` bytes, the one-time leaf of
`n + 32 + n v` bytes and one node per level. At 16 bytes these are 64, 80, `48 + 16 k`, 68, 64 steps
and a leaf of 1,072 bytes: with 24 trees of height 10, one layer of
height 24 and two digest calls that is 367 Keccak-f permutations (`keccak256_h24_pruned_k24`). At 20
bytes the chain steps, the nodes and the encoding still take one permutation each (72, 92 and 76
bytes), a key has 84 chain steps and a leaf of 1,652 bytes, 13 permutations: the pruned key of height
24 with 32 trees of height 10 costs 482 (`keccak256_l159_h24_pruned_k32`). At 24 bytes (80, 104 and
84 bytes, 105 chain steps, a leaf of 2,360 bytes, 18 permutations) the pruned key of height 24 with 39
trees costs 587 (`keccak256_l191_h24_pruned_k39`). `Configurations.lean` has the size and the cost of
each of the 60 shapes.

**Key generation** (`GraphView/HashCalls.lean`). The `v` chain starts of a one-time key are `v / s`
derivations, `s = secretsPerHash`, so a one-time key costs `v / s + v (2^w - 1)` hash calls
(`hashCalls_oneTimePublicKey`), and a one-time leaf with one node of its tree
`c = Prefix.leafCost = v / s + v (2^w - 1) + 2`: a tree node at level `l` costs `c 2^l - 1`
(`hashCalls_treeNode`). At 16 bytes the 64 chain starts are 32
derivations, a one-time key costs 224 hash calls (32 derivations and 192 chain steps), a one-time leaf
225, and `c = 226` (498 for the compact code); at 20 bytes `c = 322` (80 derivations and 240 chain
steps) and 642; at 24 bytes 386 and 770. The published values of a WOTS+C signature cost
`publishedCost = v / s + T` (160 at 16 bytes: 32 derivations and 128
chain steps, `hashCalls_published_values`) and a grinding attempt 1, its first digest call
(`hashCalls_signAttempt`). Key generation derives `P` and SK.prf, builds the kept subtree of the top
layer and a surrogate and a node per level above it: `Prefix.keygenHashCost`,
`c 2^b + 2 (t - b) + 1` calls for a top layer of height `t` with `b` of it kept
(`hashCalls_keygenFromSeed`). This is the key-generation credit `K` of the certificates. At 16 bytes:
`226 · 2^b + 2 (h - b) + 1` for a one-layer key (3,791,650,817 for the full key of `h = 24`),
`226 · 2^10 + 1 = 231,425` for a layered key.

## The leanSPHINCS layout

Three inputs have no address, as in leanVM's leanSPHINCS; tag is the 11 ASCII bytes of
"leanSPHINCS" (`seedTag`), and `S` is the 32-byte seed (FIPS 205's SK.seed).

* The key: `P` is the first `n` bytes of `H(tag || S || 0x00)` (`deriveParameter`, FIPS 205's
  PK.seed) and SK.prf all 32 bytes of `H(tag || S || 0x01)` (`derivePrf`), 44-byte inputs
  (`seedHashInput`). `keygenFromSeed` derives both, then builds the root of the top layer; the public
  key is `P || root` (FIPS 205's `PK.seed || PK.root`; the model keeps the pair, `PublicKey`). The
  model starts from `S`. The Rust crate's key_gen_from_sk_seed is `keygenFromSeed`; its key_gen makes
  one hash before it, which the model does not have: `S` is the configured seed, the hash of
  "leanSPHINCS seed", the configuration (4 bytes, and the 2 bytes of `k` and `a` when they are not 24
  and 10) and the user's seed, an input of 52 or 54 bytes ([PROOF.md](PROOF.md)). The crate is at
  16 bytes.
* The randomizer: `H(SK.prf || P || M')`, `n + 77` bytes (93 at 16 bytes; `randomizerHashInput`, FIPS 205's PRF_msg with
  `opt_rand = P`), with `M' = 0x00 || 11 || tag || m` pure SLH-DSA's framing of the message under the
  tag (`framedMessage`). Its first `n` bytes are the base randomizer `R0`; its other `32 - n` bytes,
  zero-extended to `n` bytes, with the lowest bit set, are the step `δ` (`deriveRandomizer`,
  `upperHash`, `walkStep`): the last 16 bytes at 16 bytes, 12 bytes at 20 bytes, 8 bytes at 24 bytes.
  Both are `D`-bit numbers, `D = 8 n`, in
  little-endian bytes, the first byte the least significant (`bytesLE`): the bit set in `δ` is the
  lowest bit of byte `n` of the hash output, the sum `R0 + i δ` is taken modulo `2^D`, and the
  randomizer is written in the same order in the digest calls and in the signature. A key that keeps
  every index signs with `R0`; a pruned key scans `R0 + i δ` (modulo `2^D`, `Seeded.signDigestLoop`, at most `2^32`
  attempts, `digestAttemptLimit`) and keeps the first whose index lands in the kept subtree, so a
  repeated request returns the same signature. The index lies in the first digest call, so an attempt
  computes that call alone (`Seeded.signAttempt`, `blockIndex`); the whole digest is computed once,
  for the landing randomizer. `δ` is odd, so
  the scan does not come back within `2^D` attempts (`walk_iterate_ne`, `GraphView.nextRand_pow_ne`),
  and secret, so a signature does not tell which randomizers were rejected before it.
* The digest calls: `P || root || m || BE32(i) || R`, `3 n + 36` bytes (84 at 16 bytes;
  `messageDigestInput`, next section).

Their lengths are not those of a tweakable input of the scheme (`n + 32 + payload`; at 16 bytes 64, 68,
80, `48 + 16 k` and
1,072 bytes, 560 for the compact code) nor of each other, which separates them (`seedHashInput_length`,
`randomizerHashInput_length`, `messageDigestInput_ne_tweakable`, `messageDigestInput_ne_keygen`).
The 52 or 54 bytes of the Rust crate's configured seed are none of these lengths either, but that
call is outside the model, which proves nothing about it.
The signature is the randomizer, the `k` openings, then per layer from the bottom up the 4-byte
big-endian counter, the `v` chain values and the path (`serializeSignature`, `serializeLayer`). At 16
bytes the
layout is leanVM's leanSPHINCS except for the two chain starts and the two FORS secrets per
derivation and the digest's order (next section), so the scheme no longer gives leanVM's keys and
signatures byte for byte.

## The digest

The digest is FIPS 205's H_msg in counter mode with the randomizer last: call `i` hashes
`P || root || m || BE32(i) || R` (`messageDigestInput`, `messageDigestCall`), and the untruncated
32-byte outputs, call 0 first (`digestValue`), are cut to `DIGEST_BYTES = TB + LB + MD` bytes
(`digestBytes`, `truncateMessageDigest`), so there are `digestCalls = ⌈DIGEST_BYTES / 32⌉` calls.
With `h_bottom` the height of the bottom layer (`bottomHeight`: `h` for a one-layer key,
`lowerHeight` for a layered one), `TB = ⌈(h - h_bottom) / 8⌉` (`treeIndexBytes`),
`LB = ⌈h_bottom / 8⌉` (`leafIndexBytes`) and `MD = ⌈k a / 8⌉` (`forsMessageBytes`). The fields are
FIPS 205 Algorithm 19's with the index first: the bottom layer's tree is the first `TB` bytes as a
big-endian integer mod `2^(h - h_bottom)` (`digestTree`), its leaf the next `LB` bytes, big-endian mod
`2^h_bottom` (`digestKeypair`), and `idx = tree · 2^h_bottom + leaf` (`digestIndex`); the leaf of tree
`κ` is bits `a κ .. a κ + a - 1` of the last `MD` bytes, most significant bit first
(`digestLeaves`). With 24 trees of height 10, `MD = 30` and the digest is 33 to 35 bytes: two calls.
With 19 and 23 trees of height 9 (10 + 7 + 7) it is 26 and 30 bytes: one call. The digest does not
depend on the hash size but through `k` and `a`. Of the 40 shapes of 159 and 191 bits, five have one
call, all at 159 bits: the compact layered keys 12 + 7 + 7 with 17 and 19 trees of height 11 (28 and 31
bytes), and three whose digest is exactly 32 bytes, the compact pruned keys of heights 22 and 24 with
19 trees of height 12 (3 bytes of index and 29 of leaves) and the signer-friendly layered key
10 + 6 + 6 + 6 with 22 trees of height 10 (4 and 28: its bottom layer is 6 high, and with a bottom
layer of 9 or more the index would take 5 bytes and the digest two calls, so the cost theorem of that
key, `keccak256_l159_h28_layered_k22`, assumes `lowerHeight = 6`). The others have two calls.

Why this order: `TB + LB ≤ 5` since `h ≤ 28` (`indexBytes_le`; 5 for the layers 10 + 9 + 9, at most 4
for the other configurations of [Main.lean](FORS/Main.lean)), so the index always lies in call 0
(`digestIndex_truncate`) and a grinding attempt computes call 0 alone and tests landing on it; the other calls are computed once, for the landing randomizer.
A call has `3 n + 36` bytes (84, 96 or 108), less than Keccak-256's rate of 136 bytes, wherever the
randomizer is: an attempt
is one Keccak-f permutation and a digest of `c` calls costs `c`.

The fields read disjoint bits, so the view (the index and the `k` leaves) and the unread bits are a
bijection of the digest (`digestSplit_bijective`): a uniform digest gives a uniform view
(`evalDist_fullDigestView_uniform`), and uniform calls give a uniform digest
(`evalDist_truncateMessageDigest_uniform`, `Security.evalDist_digestBlock_uniform`).
