# leanSPHINCS proofs in Lean 4

**Status: the leanSphincs signer has 127 bits of classical SUF-CMA security in the random-oracle
model in each of its configurations, at the signature limits below: one theorem per height, shape, kept
subtree height and FORS shape, stated together in [Main.lean](FORS/Main.lean): 39 for the signer-friendly
parameters and 20 for the compact ones. It also has 100 bits at larger limits (59 more theorems, below).** The
proof uses only `propext`, `Classical.choice` and `Quot.sound`: [Axioms.lean](FORS/Axioms.lean)
pins the main theorems to their axioms and checks that no declaration of the library uses another.

The WOTS+C code is a parameter of the proof (`Params.code`, [Scheme.lean](FORS/Scheme.lean)): the
signer-friendly parameters have 64 chains of length 4 and target sum 128 (`Params.pruned`,
`Params.layered`), the site's compact parameters 32 chains of length 16 and target sum 301, with FORS trees
of height up to 13 (`Params.compactPruned`, `Params.compactLayered`).

**What q counts.** In every theorem q bounds, in every run, the hash calls of the whole experiment
(`HasHashQueryBound`, [Statement.lean](FORS/Statement.lean)): the adversary's, those of key generation
(K = `Prefix.keygenHashCost`) and those of the model's signer and verifier, repeated calls included.
The model's signer keeps no tree. At every signature it recomputes the kept subtree of its top layer
(`Seeded.treePath`): c·(2^b − 1) + h − 2b calls for a one-layer key that keeps 2^b leaves
(`GraphView.hashCalls_treePath_exact`; c = `Prefix.leafCost`, 226, or 498 for the compact code). And q
must cover the worst case of its searches, up to 2^32 calls each (`digestAttemptLimit`,
`encodingAttemptLimit`). A run with many signatures therefore has a large q by itself, and the
theorems read as follows.

- An adversary that asks for few signatures and makes many hash queries has a q close to its own
  number of queries: it forges with probability at most about that number over 2^127, the full 127
  bits per query.
- An adversary that asks for all N signatures has q ≥ K + N · (the cost of a signature), whatever it
  computes itself, so the bound q / 2^127 is at least this honest work over 2^127: about 2^68.0 calls
  and 2^-59.0 for `h28_full` (N = 4,731,000,000), about 2^69.7 and 2^-57.3 for `compact_h28_full_k16`
  (N = 7,116,000,000), and for a small subtree, `h24_pruned12` (N = 101,900), 2^36.6 and 2^-90.4 from
  the subtrees alone, 2^49.6 and 2^-77.4 with the worst case of the searches. At 100 bits, with their
  larger N, the same three keys give at least 2^-30.6, 2^-28.4 and 2^-61.8 (2^-48.8 with the searches).
  For such an adversary the theorems give no probability below these figures: they give q / 2^127
  with its own queries added to this work.

An implementation that keeps its tree does far less work per signature than the model, but the
theorems count the model's work. The limits N are not affected: each theorem holds at its N, which is
below the cover attack (the shares below).

**Proof of seed.** No one finds a seed of a public key, its own or another: in every configuration,
an adversary with the public key and a signing oracle outputs a seed x with Gen(x) = pk with
probability at most q / 2^250, where q bounds the hash calls of the whole game in every run (the
adversary's, those of key generation and of signing, and those of the final Gen(x)): `seed_secure`,
[SeedGame/Main.lean](FORS/SeedGame/Main.lean); the game is
[SeedGame/Statement.lean](FORS/SeedGame/Statement.lean). The seed is the model's S, the input of
`Seeded.keygenFromSeed`. The Rust crate's key_gen first hashes the configuration and the user's seed
into S (configured_seed), a call the model does not contain: the theorem is about S, and carrying it
over to the user's seed is a random-oracle argument on that hash, outside Lean.

**To audit the statement**, read three files: [Main.lean](FORS/Main.lean) (what is proved,
`Secure127`, and the theorems, e.g. `h24_pruned12` or `compact_h22_pruned12_k13`, then
`requestedSecurity` and `requestedSecurityCompact`, which collect them), [Scheme.lean](FORS/Scheme.lean) (the scheme and its parameters, `Params.pruned`,
`Params.layered` and their compact counterparts) and [Statement.lean](FORS/Statement.lean) (the SUF-CMA game). Every
other file is proof: [PROOF.md](PROOF.md) maps it.

`FORS/` models the scheme for every height `h ≤ 28`, number of layers `d`, kept subtree height `b`
and FORS shape (`Params`, [Scheme.lean](FORS/Scheme.lean)): an index of `h` bits; a hypertree of
`d` layers of WOTS+C keys (64 chains of four positions, target sum 128, or the compact code, 32 chains
of sixteen positions, target sum 301: `Params.code`), whose layers below the top
share one height `ℓ ≥ 6` (`lowerHeight`) and whose top layer has the rest; FORS of `k` trees of `2^a`
leaves (`forsTrees`, `forsHeight`) as the few-time signature, its key one hash of the `k` roots; a
message digest of one or two calls (FIPS 205's H_msg in counter mode, the index first); and pruning of
the top layer with surrogate siblings. A pruned key is `d = 1`, `b ≤ h` (`b = h` is the full key); a layered key
keeps everything, `b = h`, `d ≥ 2`. Every tweakable hash input is in the layout of FIPS 205: the
16-byte public parameter P (FIPS 205's PK.seed), FIPS 205's 32-byte address ADRS (big endian: the
layer counted from the bottom, the tree, the type, the key pair, the chain address or tree height,
the hash address or tree index) and the payload; types 0 to 6 are FIPS 205's, 7 is the WOTS+C
encoding, 11 the surrogate. The key derivations, the randomizer and the digest calls have no address,
as in leanVM's leanSPHINCS. The layout is leanVM's leanSPHINCS (PK.seed and SK.prf from the seed,
FIPS 205's PRF, PRF_msg and H_msg) except for two changes: the secrets are derived two per hash
(the WOTS+C chain starts, 32 derivations per one-time key or 16 for the compact code, and the FORS
secrets, `2^(a-1)` derivations per tree), and the digest's order: its calls are
P ‖ root ‖ m ‖ BE32(i) ‖ R, the randomizer last, and its bytes put the index first, so that a grinding
attempt is one hash
([FORS.md](FORS.md)). The signer derives R0 and the step δ from
one randomizer hash H(SK.prf ‖ P ‖ M') per message and tries R0, R0 + δ, R0 + 2δ, … until the digest
index lands in the kept subtree, so a repeated request returns the same signature. δ is odd, so the
walk does not come back within 2^128 attempts (`walk_iterate_ne`), and secret, so a signature does
not tell which randomizers were rejected before it. The SUF-CMA game is
[Statement.lean](FORS/Statement.lean): for every adversary, if the whole game makes q ≥ 1 hash
queries in total (the adversary's, and those of keygen, signing and verification), a forgery has
probability at most q / 2^127 (what q counts, above).

The hash is Keccak-256: the random oracle stands for it, and the verification costs count its
Keccak-f permutations ([Scheme/VerificationCost.lean](FORS/Scheme/VerificationCost.lean),
[Configurations.lean](FORS/Configurations.lean)). The 10 configurations of the signer-friendly
parameters (5 lifetimes, 2 shapes) take 39 lifetime theorems (per lifetime: the full key, six kept subtree
heights, five at 2^24, and the layered key, below), 10 size theorems and 10 cost theorems. The 10 configurations
of the compact parameters (5 lifetimes, 2 shapes) take 20 lifetime theorems (per lifetime: the
full key, the kept subtrees of height 20 and 12, and the layered key), 10 size theorems and 10 cost theorems.

The scheme, its hash inputs, the digest layout and the costs are documented in [FORS.md](FORS.md);
the proof route and the modeling differences are in [PROOF.md](PROOF.md).

## Proved lifetimes

Signature limits N with 127 bits (one theorem each in [Main.lean](FORS/Main.lean), e.g.
`h24_pruned12`, collected by `requestedSecurity`): the bound is q / 2^127 with q the hash calls of the
whole experiment, the model signer's included (what q counts, above). A pruned key has height
h = log2(lifetime) − 4 and FORS of 24 trees of height 10; the layered key of each lifetime is 10 + 7 + 7 (h = 24) up to 2^28, then
10 + 8 + 8 and 10 + 9 + 9, with 19 and 23 trees of height 9 at 2^24 and 2^26 (`h24_layered_k19`,
`h24_layered_k23`) and 24 trees of height 10 otherwise.

| lifetime | h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered (h ≥ 24) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^24 | 20 | 17,650,000 | — | 327,400 | 168,300 | 86,430 | 22,850 | 6,036 | 16,777,216 |
| 2^26 | 22 | 72,220,000 | 19,240,000 | 356,000 | 182,800 | 93,890 | 24,790 | 6,547 | 73,380,000 |
| 2^28 | 24 | 293,000,000 | 20,920,000 | 387,200 | 198,700 | 101,900 | 26,860 | 7,099 | 293,000,000 |
| 2^30 | 26 | 1,182,000,000 | 22,750,000 | 419,700 | 215,400 | 110,500 | 29,130 | 7,677 | 1,182,000,000 |
| 2^32 | 28 | 4,731,000,000 | 24,710,000 | 455,600 | 233,500 | 119,800 | 31,600 | 8,313 | 4,731,000,000 |

As a share of the lifetime in the FORS cover model (the attack that covers every one of the `k`
trees; `scripts/scheme.py`, `fors_log2_lifetime`):

| lifetime | h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered (h ≥ 24) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^24 | 20 | 93.9% | — | 88.0% | 87.1% | 86.1% | 84.4% | 82.7% | 85.5% |
| 2^26 | 22 | 96.0% | 94.5% | 88.7% | 87.7% | 86.7% | 84.9% | 83.2% | 88.6% |
| 2^28 | 24 | 97.4% | 95.0% | 89.4% | 88.4% | 87.3% | 85.4% | 83.9% | 97.4% |
| 2^30 | 26 | 98.2% | 95.6% | 89.9% | 88.9% | 87.9% | 86.1% | 84.3% | 98.2% |
| 2^32 | 28 | 98.3% | 96.2% | 90.6% | 89.5% | 88.5% | 86.8% | 84.9% | 98.3% |

A layered key of 24 trees of height 10 has the full key's limit, since the proof only charges its
smaller key generation. The layered keys of 2^24 and 2^26, with lighter FORS at h = 24 (10 + 7 + 7):

| FORS | lifetime | limit | cover attack | share |
| --- | ---: | ---: | ---: | ---: |
| 19 trees of height 9 | `2^24` | 16,777,216 | 19,630,036 | 85.5% |
| 23 trees of height 9 | `2^26` | 73,380,000 | 82,781,654 | 88.6% |

With 1 and 4.4 signatures per instance, their limits are a smaller share of the cover attack than
the 24×10 layered key of the same height (97.4%). The layered key of 2^24 is proved through a third
route between the small and the large one, the survival-weighted route (`ForsPotential.det_bitsF3`,
[PROOF.md](PROOF.md)). A pruned key loses less than its pruning factor 2^(h−b): the forger must land
in the kept subtree as well.

These figures do not depend on how the signer picks its randomizer. The proof fixes the steps δ of
all messages and averages only the starts R0 (`Det.forgeAdvantage_le_seedFree`): the bound holds
for every table of steps, as if the forger knew them.

## Proved lifetimes at 100 bits

The same claim at a lower target, `Secure100` (forgery probability at most `q / 2^100`), for the same 39
configurations: `requestedSecurity100` in [Main.lean](FORS/Main.lean), one theorem each
(e.g. `h24_pruned12_100`). A target of 100 bits constrains only the budgets `q < 2^100`, which the
small route alone covers: `ForsPotential.det_bitsS`
([Certificates/ClosingBits](FORS/Certificates/ClosingBits.lean)) is the small-route bound `det_smallF`
compared with `q / 2^bits` instead of `q / 2^127`, with one rational check per configuration
(`checkSmallS`, [Certificates/Bits100](FORS/Certificates/Bits100)). The generic searches of the
127-bit proofs (about `2^-127` per query) are `2^-27` of this budget, so the limits are the cover
attack at 100 bits to within 0.1%: the signature count at which one digest query covers an instance
with probability `2^-100` (exact binomial loads). The moment tables reach `n ≤ 255` signatures per
instance for these loads.

| lifetime | h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered (h ≥ 24) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^24 | 20 | 51,330,000 | — | 987,800 | 511,100 | 264,400 | 70,800 | 18,940 | 126,800,000 |
| 2^26 | 22 | 205,300,000 | 55,040,000 | 1,057,000 | 547,400 | 283,200 | 75,780 | 20,270 | 296,100,000 |
| 2^28 | 24 | 821,300,000 | 59,000,000 | 1,132,000 | 586,000 | 303,100 | 81,090 | 21,690 | 821,300,000 |
| 2^30 | 26 | 3,285,000,000 | 63,210,000 | 1,212,000 | 627,100 | 324,300 | 86,760 | 23,200 | 3,285,000,000 |
| 2^32 | 28 | 13,140,000,000 | 67,710,000 | 1,297,000 | 671,000 | 347,000 | 92,800 | 24,810 | 13,140,000,000 |

As a share of the FORS cover attack at 100 bits:

| lifetime | h | full key (b = h) | b = 20 | b = 14 | b = 13 | b = 12 | b = 10 | b = 8 | layered (h ≥ 24) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^24 | 20 | 99.99% | — | 100.00% | 99.98% | 99.96% | 99.99% | 99.92% | 99.98% |
| 2^26 | 22 | 99.98% | 99.99% | 99.90% | 100.00% | 100.00% | 99.98% | 99.94% | 99.99% |
| 2^28 | 24 | 99.99% | 99.99% | 99.93% | 100.00% | 99.99% | 99.98% | 99.96% | 99.99% |
| 2^30 | 26 | 99.99% | 99.98% | 99.96% | 99.99% | 99.97% | 99.99% | 99.96% | 99.99% |
| 2^32 | 28 | 99.99% | 100.00% | 99.96% | 99.99% | 99.99% | 99.99% | 99.96% | 99.99% |

## Proved lifetimes, compact parameters

The same two claims for the compact parameter set (WOTS+C of 32 chains of length 16, target sum 301, so
key generation makes 498 hash calls per leaf where the signer-friendly code makes 226): 20 theorems at 127
bits and 20 at 100 bits in [Main.lean](FORS/Main.lean) (e.g. `compact_h22_pruned12_k13`,
`compact_h28_layered_k21_100`), collected by `requestedSecurityCompact` and `requestedSecurityCompact100`.
A pruned key has height h = log2(lifetime) − 2, at most 28, and FORS of 13 trees of height 13 (16 at the
lifetime 2^32); a layered key has three layers, 10 + 8 + 8 at the lifetime 2^24 and 12 + 8 + 8 above, and FORS
trees of height 11. Signature limits N with 127 bits:

| lifetime | h | FORS | full key (b = h) | b = 20 | b = 12 | layered key | its limit |
| ---: | ---: | --- | ---: | ---: | ---: | --- | ---: |
| 2^24 | 22 | 13×13 | 21,550,000 | 6,274,000 | 39,830 | 10+8+8, 13×11 | 17,950,000 |
| 2^26 | 24 | 13×13 | 86,380,000 | 7,404,000 | 47,120 | 12+8+8, 13×11 | 78,380,000 |
| 2^28 | 26 | 13×13 | 345,500,000 | 8,626,000 | 55,120 | 12+8+8, 15×11 | 543,300,000 |
| 2^30 | 28 | 13×13 | 1,382,000,000 | 9,997,000 | 64,190 | 12+8+8, 17×11 | 1,648,000,000 |
| 2^32 | 28 | 16×13 | 7,116,000,000 | 41,810,000 | 179,200 | 12+8+8, 21×11 | 6,122,000,000 |

As a share of the lifetime in the FORS cover model:

| lifetime | h | FORS | full key (b = h) | b = 20 | b = 12 | layered key | its limit |
| ---: | ---: | --- | ---: | ---: | ---: | --- | ---: |
| 2^24 | 22 | 13×13 | 96.4% | 95.7% | 85.7% | 10+8+8, 13×11 | 85.3% |
| 2^26 | 24 | 13×13 | 96.6% | 96.7% | 88.2% | 12+8+8, 13×11 | 93.2% |
| 2^28 | 26 | 13×13 | 96.6% | 96.9% | 90.0% | 12+8+8, 15×11 | 96.3% |
| 2^30 | 28 | 13×13 | 96.6% | 96.9% | 91.6% | 12+8+8, 17×11 | 97.3% |
| 2^32 | 28 | 16×13 | 97.8% | 97.9% | 72.6% | 12+8+8, 21×11 | 98.2% |

The key of 2^32 that keeps 2^12 leaves signs over 40 times per instance, where the proof loses more.
Limits at 100 bits (the small route alone, as above). They are at least 99.95% of the cover attack at
100 bits, except those of the two keys of 2^32 that keep a subtree: 79.9% with 2^20 leaves kept and
57.8% with 2^12. These two sign over 100 times per instance at their limit, where the single option
of the small route and its tables (n ≤ 255) certify less.

| lifetime | h | FORS | full key (b = h) | b = 20 | b = 12 | layered key | its limit |
| ---: | ---: | --- | ---: | ---: | ---: | --- | ---: |
| 2^24 | 22 | 13×13 | 144,000,000 | 40,650,000 | 254,700 | 10+8+8, 13×11 | 389,100,000 |
| 2^26 | 24 | 13×13 | 576,200,000 | 45,830,000 | 286,000 | 12+8+8, 13×11 | 1,556,000,000 |
| 2^28 | 26 | 13×13 | 2,305,000,000 | 51,600,000 | 320,800 | 12+8+8, 15×11 | 3,956,000,000 |
| 2^30 | 28 | 13×13 | 9,220,000,000 | 58,040,000 | 359,600 | 12+8+8, 17×11 | 7,589,000,000 |
| 2^32 | 28 | 16×13 | 27,180,000,000 | 122,700,000 | 499,400 | 12+8+8, 21×11 | 18,250,000,000 |

## Checked claims

| Claim | Theorem / file |
| --- | --- |
| **127-bit SUF-CMA security at the limits above** | `requestedSecurity`, [Main](FORS/Main.lean) |
| **100-bit SUF-CMA security at the limits at 100 bits** | `requestedSecurity100`, [Main](FORS/Main.lean) |
| **Proof of seed: a seed of a given public key is found with probability at most q / 2^250** | `seed_secure`, [SeedGame/Main](FORS/SeedGame/Main.lean) |
| At `bits ≤ 127` bits, one small-route check at `qh ≥ 2^bits − 1` suffices | `ForsPotential.det_bitsS`, [Certificates/ClosingBits](FORS/Certificates/ClosingBits.lean); certificates in [Certificates/Bits100](FORS/Certificates/Bits100) |
| The bound follows from rational checks on two budget routes, for any height, shape, FORS shape and hash | `ForsPotential.det_bitsFH`, [Certificates/Closing](FORS/Certificates/Closing.lean); certificates in [Certificates](FORS/Certificates) |
| … or on three routes, the survival-weighted one between them | `ForsPotential.det_bitsF3`, [SWRoute/Closing](FORS/SWRoute/Closing.lean); certificate [Certificates/H24SW](FORS/Certificates/H24SW.lean) |
| The deterministic signer reduces to a seed-free game of an adversary that never repeats a message | `Det.forgeAdvantage_le_seedFree`, [Reduction/SeedElimination](FORS/Reduction/SeedElimination.lean) |
| An accepted forgery is classified layer by layer, from the top | `SignatureWitness.accepted_full_classification`, [Classification/Accepted](FORS/Classification/Accepted.lean) |
| Key generation makes exactly c·2^k + 2(t − k) + 1 hash calls (top layer of height t, kept height k; c = 226, or 498 for the compact code: `Prefix.leafCost`) | `Prefix.hashCalls_keygenFromSeed`, [GraphView/HashCalls](FORS/GraphView/HashCalls.lean) |
| The digest's index, its `k` leaves and its unread bits are a bijection of the digest | `digestSplit_bijective`, [Scheme/DigestView](FORS/Scheme/DigestView.lean) |
| A successful seeded signature verifies | `Completeness.correct`, [Scheme/Correctness](FORS/Scheme/Correctness.lean) |
| Computed subtree and surrogate path recover the root, at every layer | `Completeness.eval_treeFold_pruned_path`, [Scheme/Pruning](FORS/Scheme/Pruning.lean) |
| Serialized signature length = 16 + 16·k·(a + 1) + (4 + 16·v)·d + 16·h bytes (v = 64 chains: 1028·d) | `signature_size`, [Scheme/Layout](FORS/Scheme/Layout.lean) |
| An accepted verification costs exactly `verifyCost` Keccak-f permutations (at most that for any signature) | `Cost.verification_compressions`, [Scheme/VerificationCost](FORS/Scheme/VerificationCost.lean) |
| The size and the verification cost of each of the 10 signer-friendly shapes and of each of the 10 compact shapes | [Configurations](FORS/Configurations.lean) |

## Build

```sh
cd formal/sphincs
env LEAN_NUM_THREADS=1 nice -n 19 lake exe cache get
env LEAN_NUM_THREADS=1 nice -n 19 lake build FORS
```

No `sorry`, `native_decide`, or new axioms are used. A build from scratch takes about 3 min on 64
threads (75 CPU-minutes, both parameter sets): the certificate checks depend only on the checker definitions
([Checkers/](FORS/Checkers)), not on the proof, and each configuration's checks are split into small
modules (`Certificates/H<h>/<config>/{Data,Small,Checks<i>,SW}.lean`, collected by
`Certificates/H<h>.lean`), so they run in parallel with the proof chain.

The numeric certificates are generated by `python3 scripts/fors_certificates.py regen [ROOT] [--jobs N]`
(Python with numpy and scipy for the float searches; the certificates are exact rationals, from the
closed-form moments of a FORS tree). It writes `FORS/Certificates/H*`, the three-route certificate
`FORS/Certificates/H24SW*` (its chain is pinned in `scripts/sw_chains.json`), the certificates at 100
bits (`Certificates/Bits100/`) and `FORS/Lifetimes.lean`, `FORS/Lifetimes100.lean` (one proof per
configuration; [Main.lean](FORS/Main.lean), written by hand, states them); and, for the 20 configurations
of the compact parameter set (chains of length 16: 498 hash calls of key generation per leaf, other
layers and FORS shapes, all pinned in the script), the same under other names: `FORS/Certificates/Compact/H*`,
`FORS/Certificates/Compact/Bits100/`, `FORS/Certificates/Compact.lean`, which only imports these
certificate modules (`FORS.lean` imports it; the two files that follow import the certificates
themselves), and `FORS/LifetimesCompact.lean`, `FORS/LifetimesCompact100.lean` (`--set signer` or `--set compact` writes one
set only). The whole takes about 1.5 min on 128
cores; the searches are cached in scripts/.fors_cache.json (not committed), so after a change of a constant such as
the key-generation credit only the cover chains are redone. The float searches can pick different (equally
valid) options on another machine, so the files may differ byte for byte; the kernel re-checks them
with `decide +kernel` during the build. The subcommands emit, emit-lifetimes and emit-bits write parts of
the same output; maxn and maxn-bits find the limits.

Imports between `FORS` modules are kept minimal by `python3 scripts/shake_fors.py --run` (after a
`lake build`; it builds `scripts/shake/`, a shake that also reads proofs, and leaves Mathlib and VCVio
imports alone); rerun it after adding modules, and record any import it gets wrong in
`scripts/shake_fors.json`. `python3 scripts/critpath.py . TIMES` gives the build's critical path from
the per-module times of a `lake build` log.

`lake env lean scripts/Reach.lean` writes `reach.txt`, which declarations the pinned theorems and the
cited names reach; `python3 scripts/doc_check.py` then checks that these docs cite only existing files
and Lean names.

## Credit

`FORS` adapts the security proof of leanVM's three-layer scheme
([leanVM](https://github.com/leanEthereum/leanVM) at commit `b7a107256`, MIT OR Apache-2.0, see
[licenses](../../licenses)); that proof, the `SphincsSecurity` library, is in this repository's
history at commit `7269bd3`.
