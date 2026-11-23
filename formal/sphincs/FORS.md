# FORS in Lean

`FORS` (`lakefile.toml`, namespace `FORS`) is the Lean library of the FORS variant. It is
`LeanForest` with FORS as the few-time signature instead of the two-level WOTS forest, and
with leanVM's leanSPHINCS derivations and message digest: from the same 32-byte seed it gives
leanVM's keys and signatures (one PRF call per secret, `P` and SK.prf from the seed, FIPS 205's
PRF_msg and H_msg). The hypertree, the WOTS+C chains and encoding, the pruning, the scan signer and
the SUF-CMA statement are the same, so this file only records what FORS changes; the rest is in
[FOREST.md](FOREST.md) and [PROOF.md](PROOF.md).

## The few-time signature

FORS is `k` trees of `2^a` leaves (`Params.forsTrees`, `Params.forsHeight`); the library is generic
in `(k, a)` and only the certificates fix them: `a = 10` and `k = 24`, the same for every pruning
of a height so that verification does not depend on it (24 is the fewest trees whose cover attack
reaches the `2^(h+4)` signatures of each lifetime), except the layered keys of the lifetimes `2^24`
and `2^26`, both at `h = 24`: 19 and 23 trees of height 9, the fewest of height 9 whose certificate
reaches `2^24` and `2^26` (18 trees do not even reach `2^24` in the cover attack). A leaf is the hash of one
secret, and every secret is its own derivation from the seed, FIPS 205's PRF truncated to 16 bytes
(`forsSecret`); so is every chain start of a WOTS+C key (`otsSecrets`), where the forest gives two
secrets per hash.

Every tree is hashed up to its root (levels `1 .. a`), and the few-time key of an instance is
T_k of the `k` roots, one 16-byte hash (FIPS 205's fors_pkFromSig): `ForsKey` is a `Digest`,
`forsRootsHash` hashes `rootsPayload`, the roots in tree order. The bottom layer's WOTS+C key signs
this 16-byte key as the layers above sign a root, so every encoding input is
`P || ADRS || 16 bytes || BE32(counter)`. A `forsNode` at level `j` is the node of tree level
`j + 1`, the root at `j = a - 1` (`rootLevel`).

**Addresses.** Every tweakable hash input is FIPS 205's `PK.seed || ADRS || M`: the 16-byte `P`,
then the 32-byte address (`fieldBytes`: layer, tree on 12 bytes, type, key pair, `word2`, `word3`,
each big-endian), so the model prefix is 48 bytes and the type is bytes 32 to 35. The types are FIPS
205's: `WOTS_HASH = 0` (key pair the leaf, `word2` the chain, `word3` the step), `WOTS_PK = 1`,
`TREE = 2` (`word2` the level, `word3` the node), `FORS_TREE = 3`, `FORS_ROOTS = 4`, `WOTS_PRF = 5`
(key pair the leaf, `word2` the chain), `FORS_PRF = 6`, then `WOTS_ENC = 7` and `SURROGATE = 11`
(`word2` the level) (`hashDomainFields`, `keygenDomainFields`); 8 to 10 are unused. The key, the
randomizer and the digest have no address (next section). A FORS address is at layer 0 with FIPS
205's split of the index at the bottom layer: tree `idx >> h_bottom` (`instanceTree`), key pair
`idx mod 2^h_bottom` (`instanceKeypair`), the bottom WOTS+C key that signs the instance's key
(`instanceFields`). FORS_TREE carries the height `z` (0 for a leaf) in `word2` and the tree index
`κ 2^(a - z) + j` in `word3` (`forsTreeIndex`); FORS_PRF carries `κ 2^a + s`, the leaf `s`, in
`word3`. The address bytes determine the fields (`fieldBytes_injective`), the fields determine the
call among the in-range ones
(`hashFields_injective`, `HashDomain.InRange`: a node index below `2^(a - z)` at height `z`, which
every call of the scheme has; `deriveFields_injective`), and the types separate the seed derivations
from the verifier's hashes (`derive_tag_ne_hash_tag`).

An opening is one secret and its path of `a` nodes per tree, the siblings at heights `0 .. a - 1`,
the last one the other child of the root, so the signature carries `k` openings of `16 (a + 1)`
bytes (`signature_size`). The verifier folds all `a` levels of every tree and hashes the `k` roots
with T_k. The signer computes an instance's FORS key in `forsKeyCost = k (3 · 2^a - 1) + 1`
hashes (per tree `2^a` derivations, `2^a` leaves and `2^a - 1` nodes, then T_k) and opens one tree in
`treeOpenCost` (the derivation of the opened secret, then a path node at height `z` in
`3 · 2^z - 1`).

**Verification cost** (`Scheme/VerificationCost.lean`, `Configurations.lean`). A tweakable model
input of `n` bytes costs `n / 136 + 1` Keccak-f permutations; SHA-256 and BLAKE2s take FIPS 205's SHA2
layout, `P || 0^48` compressed once per key and verification, then the 22-byte compressed address
ADRSc and the payload: `⌈(n - 26 + 9) / 64⌉` SHA-256 compressions per call (its padding takes at
least 9 bytes), `⌈(n - 26) / 64⌉` BLAKE2s compressions. A digest call has no address and starts with
the randomizer, so no cached block serves it: every hash takes its 84 bytes as they are
(`HashFn.rawCost`), 1 Keccak-f permutation, 2 SHA-256 and 2 BLAKE2s compressions; no tweakable input
has 84 bytes, so the length tells a digest call (`HashFn.callCost`). An accepted signature costs
`verifyCost`: the key's block of `P` (SHA-256, BLAKE2s), the 84-byte digest calls, per tree the
64-byte leaf and `a` 80-byte nodes, T_k over `48 + 16 k` bytes, and at every layer the 68-byte
encoding, 64 chain steps of 64 bytes, the 1,072-byte one-time leaf and one 80-byte node per level.
With 24 trees of height 10, one layer of height 24 and two digest calls that is 367 Keccak-f
permutations, 382 BLAKE2s and 382 SHA-256 compressions.

**Key generation** (`GraphView/HashCalls.lean`). Every secret is one derivation, so a one-time key
costs 256 hash calls (64 derivations and 192 chain steps, `hashCalls_oneTimePublicKey`), a one-time
leaf 257 and a tree node at level `l` `258 · 2^l - 1` (`hashCalls_treeNode`); the published values of
a WOTS+C signature cost 192 (`hashCalls_published_values`) and a grinding attempt `digestCalls`
(`hashCalls_signAttempt`). Key generation derives `P` and SK.prf, builds the kept subtree of the top
layer and a surrogate and a node per level above it: `Prefix.keygenHashCost`,
`258 · 2^b + 2 (t - b) + 1` calls for a top layer of height `t` with `b` of it kept
(`hashCalls_keygenFromSeed`). This is the key-generation credit `K` of the certificates:
`258 · 2^b + 2 (h - b) + 1` for a one-layer key (4,328,521,729 for the full key of `h = 24`),
`258 · 2^10 + 1 = 264,193` for a layered key.

## The leanSPHINCS layout

Three inputs have no address, as in leanVM's leanSPHINCS; tag is the 11 ASCII bytes of
"leanSPHINCS" (`seedTag`), and `S` is the 32-byte seed (FIPS 205's SK.seed).

* The key: `P` is the first 16 bytes of `H(tag || S || 0x00)` (`deriveParameter`, FIPS 205's
  PK.seed) and SK.prf all 32 bytes of `H(tag || S || 0x01)` (`derivePrf`), 44-byte inputs
  (`seedHashInput`). `keygenFromSeed` derives both, then builds the root of the top layer; the public
  key is `P || root` (FIPS 205's `PK.seed || PK.root`; the model keeps the pair, `PublicKey`).
* The randomizer: `H(SK.prf || P || M')`, 93 bytes (`randomizerHashInput`, FIPS 205's PRF_msg with
  `opt_rand = P`), with `M' = 0x00 || 11 || tag || m` pure SLH-DSA's framing of the message under the
  tag (`framedMessage`). Its first 16 bytes are the base randomizer `R0`, its last 16 bytes with the
  lowest bit set the step `δ` (`deriveRandomizer`, `walkStep`). A key that keeps every index signs
  with `R0`; a pruned key scans `R0 + i δ` and grinds the whole digest per attempt.
* The digest calls: `R || P || root || m || BE32(i)`, 84 bytes (`messageDigestInput`, next section).

Their lengths are not those of a tweakable input (`48 + payload`: 64, 68, 80, `48 + 16 k` and
1,072 bytes) nor of each other, which separates them (`seedHashInput_length`,
`randomizerHashInput_length`, `messageDigestInput_ne_tweakable`, `messageDigestInput_ne_keygen`).
The signature is the randomizer, the `k` openings, then per layer from the bottom up the 4-byte
big-endian counter, the 64 chain values and the path (`serializeSignature`, `serializeLayer`). With
the same seed the scheme gives leanVM's keys and signatures for its configuration, the layered key of
`h = 26` (10 + 8 + 8) with 24 trees of height 10 and Keccak-256.

## The digest

The digest is FIPS 205's H_msg in counter mode, as in leanVM: call `i` hashes
`R || P || root || m || BE32(i)` (`messageDigestInput`, `messageDigestCall`), and the untruncated
32-byte outputs, call 0 first (`digestValue`), are cut to `DIGEST_BYTES = MD + TB + LB` bytes
(`digestBytes`, `truncateMessageDigest`), so there are `digestCalls = ⌈DIGEST_BYTES / 32⌉` calls.
With `h_bottom` the height of the bottom layer (`bottomHeight`: `h` for a one-layer key,
`lowerHeight` for a layered one), `MD = ⌈k a / 8⌉` (`forsMessageBytes`),
`TB = ⌈(h - h_bottom) / 8⌉` (`treeIndexBytes`) and `LB = ⌈h_bottom / 8⌉` (`leafIndexBytes`). The
fields are FIPS 205 Algorithm 19's: the leaf of tree `κ` is bits `a κ .. a κ + a - 1` of the first
`MD` bytes, most significant bit first (`digestLeaves`); the bottom layer's tree is the next `TB`
bytes as a big-endian integer mod `2^(h - h_bottom)` (`digestTree`), its leaf the last `LB` bytes,
big-endian mod `2^h_bottom` (`digestKeypair`), and `idx = tree · 2^h_bottom + leaf`
(`digestIndex`). With 24 trees of height 10, `MD = 30` and the digest is 33 to 35 bytes: two calls,
the index in bytes 30 and up, across both. With 19 and 23 trees of height 9 (10 + 7 + 7) it is 26
and 30 bytes: one call.

The fields read disjoint bits, so the view (the index and the `k` leaves) and the unread bits are a
bijection of the digest (`digestSplit_bijective`): a uniform digest gives a uniform view
(`evalDist_fullDigestView_uniform`), and uniform calls give a uniform digest
(`evalDist_truncateMessageDigest_uniform`, `Security.evalDist_digestBlock_uniform`).

## Proved lifetimes

Signature limits `N` with 127 bits, one theorem each in [Main.lean](FORS/Main.lean) (e.g.
`h24_pruned12`), collected by `requestedSecurity`; layered keys: 10 + 7 + 7, 10 + 8 + 8 and 10 + 9 + 9,
at `h = 24` also with 19 and 23 trees of height 9 (`h24_layered_k19`, `h24_layered_k23`).

| h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 17,650,000 | — | 327,400 | 168,300 | 86,430 | 22,850 | 6,036 | — |
| 22 | 72,220,000 | 19,240,000 | 356,000 | 182,800 | 93,890 | 24,790 | 6,547 | — |
| 24 | 293,000,000 | 20,920,000 | 387,200 | 198,700 | 101,900 | 26,860 | 7,099 | 293,000,000 |
| 26 | 1,182,000,000 | 22,750,000 | 419,700 | 215,400 | 110,500 | 29,130 | 7,677 | 1,182,000,000 |
| 28 | 4,731,000,000 | 24,710,000 | 455,600 | 233,500 | 119,800 | 31,600 | 8,313 | 4,731,000,000 |

As a share of the lifetime in the FORS cover model (the attack that covers every one of the `k`
trees; `scripts/scheme.py`, `fors_log2_lifetime`):

| h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 93.9% | — | 88.0% | 87.1% | 86.1% | 84.4% | 82.7% | — |
| 22 | 96.0% | 94.5% | 88.7% | 87.7% | 86.7% | 84.9% | 83.2% | — |
| 24 | 97.4% | 95.0% | 89.4% | 88.4% | 87.3% | 85.4% | 83.9% | 97.4% |
| 26 | 98.2% | 95.6% | 89.9% | 88.9% | 87.9% | 86.1% | 84.3% | 98.2% |
| 28 | 98.3% | 96.2% | 90.6% | 89.5% | 88.5% | 86.8% | 84.9% | 98.3% |

The layered keys with lighter FORS, at `h = 24` (10 + 7 + 7):

| FORS | lifetime | limit | cover attack | share |
| --- | ---: | ---: | ---: | ---: |
| 19 trees of height 9 | `2^24` | 16,777,216 | 19,630,036 | 85.5% |
| 23 trees of height 9 | `2^26` | 73,380,000 | 82,781,654 | 88.6% |

With 1 and 4.4 signatures per instance, their limits are a smaller share of the cover attack than
the 24×10 layered key of the same height (97.4%). Every limit, these two included, is a larger share of its
own cover attack than the forest's is of the forest's (60.0–97.8%, [README.md](README.md)).

**A third route for the 19×9 key.** The two routes of [PROOF.md](PROOF.md) certify the 19×9 key only up
to about 15.2 million signatures. The survival-weighted route ([SWRoute/](FORS/SWRoute),
`SWRoute.detSW`) closes the gap. It keeps the survival weight of the large route but raises it to a
state-dependent exponent: `ρ` until a marker, a contact or a near cover arms the run, then 2, more
after contacts. It applies to keys that keep every index (`b = h`) with `b + a ≥ 31` and one digest
call. `ForsPotential.det_bitsF3` combines the three routes: the small route up to `q_h ≈ 2^119.25`,
the SW route up to about `2^121.97`, the large route above. The SW route's certificate
([Certificates/H24SW](FORS/Certificates/H24SW.lean), `SWRoute.checkCoverSW`) is 7 entries, each with
its rate `ρ`, its cover and near options, and a certified tail of the near forecast.

At 100 bits (`Secure100`, collected by `requestedSecurity100`, e.g. `h24_pruned12_100`) every
configuration takes the small route alone up to `q_h = 2^100`: `ForsPotential.det_bitsS`
([Certificates/ClosingBits](FORS/Certificates/ClosingBits.lean)) with one option of one Chernoff factor
per configuration ([Certificates/Bits100](FORS/Certificates/Bits100)). The limits, in
[README.md](README.md), are 99.9% to 100% of the FORS cover attack at 100 bits (exact binomial loads).

## What the proof changes

The route of [PROOF.md](PROOF.md) is unchanged. Three steps differ (the secrets and the seed
elimination, the grinding signer, the cover bound), and the classification follows a forged FORS key
through T_k and the roots.

**The secrets and SK.prf.** Every secret is one derivation, so the prepared key material is the
256-bit answer of `tag || S || 0x00` (its first 16 bytes are `P`) and one 256-bit answer per secret,
at the secret's derivation input under `P`, the secret its first 16 bytes (`SeedModel.Material`),
where step 0 of PROOF.md joins two halves. SK.prf, the answer of `tag || S || 0x01`, is itself a
seed derivation and is programmed beside them as an independent uniform 256-bit value
(`SeedModel.programCache`, `SeedCoupling.evalDist_prepareTable`); the seed-free game never reads it.
Seed elimination
(`Det.forgeAdvantage_le_seedFree`, [Reduction/SeedElimination.lean](FORS/Reduction/SeedElimination.lean))
splits the eager table at the randomizer inputs `SK.prf || P || M'` of that SK.prf into an independent
uniform randomizer table (`Det.evalDist_table_split`), and the two runs agree until a query names the
hidden key (`Det.Marked`): the seed, in a derivation input, or SK.prf, in a randomizer input, each
with probability at most `2^-256` per query, so the term is `2 q / 2^256` (`Det.marked_hit_le`).
A randomizer input (93 bytes) is no canonical graph input (`48 + 16 n` bytes,
`Det.randomizer_ne_canonical`).

**T_k and the roots.** When the bottom WOTS+C key signs the honest FORS key, the forged opening
recovers it: its T_k input is the honest one, so all `k` roots are honest, or its T_k query is
another input with the honest output (`RootsMatch`, a first-order hit at the instance's `froots`
position, whose label is the FORS key: `GraphCorrectness.froots_value`). An honest root is reached
by the honest opening, or a node query on the path hits an honest node, the root's included
(`NodeMatch` at levels `0 .. a - 1`, a hit at an `fnode` position), or the leaf query is a leaf match
(`Fors.recover_classification`, `Fors.recovered_classification`), as for a root signed by WOTS+C in
the hypertree. The cover event (every tree's selected leaf already revealed) is unchanged.

**The grinding signer reads the whole digest of a (message, randomizer) pair.** The index ends the
digest, so a trial computes every digest call of its pair (`trialReads`, the blocks `pblk`) and tests
landing on their tuple (`pairIndex`); the final assembly reads them again. The fair-share argument
runs over the tuple ([ScanSigner/FairShare.lean](FORS/ScanSigner/FairShare.lean): `pcache`, `viewOf`,
`fresh_view_mean`). The run keeps a pair's blocks together (`PairInv`), so a pair is fresh or cached
as a whole, and its first block (`blk`) stands for it in the pool counts. `all_read_bound` is the
ingredient: a family of cached entries, read in order, is left untouched, so a value that only reads
them is its value at their cached answers. A query of one call of a fresh pair is treated as a query
of all its calls, so the whole tuple is uniform at once
([CoverPotential/Presample.lean](FORS/CoverPotential/Presample.lean): `storeAll`,
`interp_presample_new`).

**The cover bound is over `k` independent trees.** The cover event: in every tree, the forgery's digest
selects a leaf the run has already revealed (`TreeCov`, `Covered`). The first two moments of the per-tree cover fraction have closed
forms in `A = 2^a` — `1 - (1 - 1/A)^n` and its second-moment companion
([CoverBound/FirstMoment.lean](FORS/CoverBound/FirstMoment.lean),
[CoverBound/SecondMoment.lean](FORS/CoverBound/SecondMoment.lean)) — which replace the forest's
codeword tables; [CoverBound/MomentBounds.lean](FORS/CoverBound/MomentBounds.lean) turns them
into kernel-checked rational tables and
[CoverBound/HTermOption.lean](FORS/CoverBound/HTermOption.lean) raises them to the k-th power. A
tighter option ([CoverBound/HTermOptionJ.lean](FORS/CoverBound/HTermOptionJ.lean)) splits by the number of
indices with many views (none, one, more; each with its own Chernoff parameter), bounds the cover
fraction by its support with `n` views, and at a few view counts uses the exact law of the trees with
no, one or more repeated leaves ([CoverBound/ClassLaw.lean](FORS/CoverBound/ClassLaw.lean)); each
certificate uses the option with the lower bound.
