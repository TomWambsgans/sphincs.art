# Proof route

`FORS.requestedSecurity` ([Main.lean](FORS/Main.lean)) proves 127 bits of SUF-CMA security for `Seeded.sign` in
each configuration of [README.md](README.md), and `FORS.requestedSecurity100` 100 bits at larger limits (step 7). This file documents the route. Everything below holds
for every `Params` (height `h ≤ 28`, `d` layers, kept subtree height `b`, FORS of `k` trees of height `a`,
signature limit `N`, and either WOTS+C code: 64 chains of length 4 or the compact 32 chains of length 16);
only the last step, the certificates, is numeric.

Units: S = 2^128 digests, a budget of q hash queries is x = q/S, and the target is q/2^127 = 2x.
The layers below the top have height ℓ = `lowerHeight` ≥ 6 (7, 8, 9 for the signer-friendly layered
keys of h = 24, 26, 28; 8 for the compact ones, 10 + 8 + 8 at h = 26 and 12 + 8 + 8 at h = 28). The
top layer has height t = h − ℓ(d − 1) and keeps a subtree of height k = b − ℓ(d − 1) (k = t for a
layered key, k = b for a pruned one). K = c·2^k + 2(t − k) + 1 is the key-generation cost in hash calls, with c = 226 hash calls per one-time
leaf and its node (498 for the compact code, `Prefix.leafCost`)
(`keygenCost`, `Prefix.keygenHashCost`, `Prefix.hashCalls_keygenFromSeed`) and q' = q − K. The
landing probability of a digest is p = 2^-(h−b).

## Map of the files

The statement is three files: [Main.lean](FORS/Main.lean) (the claim `Secure127` and one
theorem per configuration), [Scheme.lean](FORS/Scheme.lean) (the scheme) and
[Statement.lean](FORS/Statement.lean) (the game). The proof follows the steps below, one
directory each:

| Step | Directory | Contents |
| --- | --- | --- |
| | [Scheme/](FORS/Scheme) | facts about the scheme: lemmas of the specification, correctness, byte layout, sizes and costs, digest fields, encoding searches |
| | [Base/](FORS/Base) | generic probability: sampling lemmas, virtual futures, Poisson domination, the split majorant |
| 0 | [Seed/](FORS/Seed) | secrets as independent material; guessing the seed |
| 1 | [Reduction/](FORS/Reduction) | from the game to the seed-free game of a memoizing adversary |
| 1 | [ScanSigner/](FORS/ScanSigner) | the randomizer walk of the signer, the group of a message |
| 2 | [GraphView/](FORS/GraphView) | the graph of the honest values, its signer and its exact hash costs |
| 2 | [LazyRun/](FORS/LazyRun) | the interpreted lazy run over the hidden coordinates |
| 3 | [Classification/](FORS/Classification) | accepted forgeries, from the verifier's trace to the events of a win |
| 4, 5 | [CoverPotential/](FORS/CoverPotential) | the one-coin FORS cover potential, used by every route |
| 4, 5 | [CoverBound/](FORS/CoverBound) | its H-term: mark averages, per-tree moments, certificates |
| 4 | [SmallBudget/](FORS/SmallBudget) | the linear potential (`SmallBudget/Linear/`), the contact bound A4 (`SmallBudget/Contact/`), the closing |
| 5 | [LargeBudget/](FORS/LargeBudget) | the survival weight, the covers, the heavy message |
| 5' | [SWRoute/](FORS/SWRoute) | the survival-weighted route between the two |
| 6 | [Certificates/](FORS/Certificates) | the closing theorem, the certificate checkers and the generated certificates; [Lifetimes.lean](FORS/Lifetimes.lean) applies them |
| | [SeedGame/](FORS/SeedGame) | the proof of seed (`seed_secure`), apart from the route |

## Steps

0. **Secrets.** A surrogate is one derivation from the seed, the first 16 bytes of one hash (FIPS
   205's PRF); the starts of chains `2t` and `2t + 1` of a WOTS+C key are the two halves of one
   derivation, at `word2 = 2t`, and the secrets of the sibling leaves `2u` and `2u + 1` of FORS tree
   `κ` the two halves of one derivation, at `word3 = κ 2^a + 2u` ([Scheme](FORS/Scheme.lean):
   `keygenDomainFields`, `Seeded.otsSecrets`, `hashHalf`, `Seeded.forsSecret`). The prepared key
   material is the 256-bit answer of `tag || S || 0x00` (its first 16 bytes are `P`) and one uniform
   256-bit value per secret, whose first 16 bytes are the secret (`SeedModel.Material`,
   [Seed/Model](FORS/Seed/Model.lean)); the answer of a derivation at its input under `P` is the value
   of its surrogate, or the two secrets of its pair of chains or of FORS leaves side by side
   (`SeedModel.derivedOutput`). Every table of answers comes from the same number of materials (one
   free second half per chain start and per FORS secret), so uniform material gives independent
   uniform answers
   (`SeedCoupling.evalDist_derivedOutput_uniform`) and every secret reads its half back
   (`SeedModel.secret_prepared`). SK.prf, the answer of `tag || S || 0x01`, is itself a seed
   derivation and is programmed beside them as an independent uniform 256-bit value
   (`SeedModel.programCache`); the seed-free game never reads it. Distinct derivations have distinct
   inputs, so the programmed answers are independent uniform outputs and the game is unchanged
   (`SeedCoupling.evalDist_prepareTable`, `SeedCoupling.evalDist_prepared_continuation`,
   [Seed/Coupling](FORS/Seed/Coupling.lean)). Every secret is then read only
   through a hash input that contains the 256-bit seed, guessed with probability 2^-256 per query
   ([Seed/Guess](FORS/Seed/Guess.lean)).

1. **Statement and memo reduction.** [Statement](FORS/Statement.lean) is the SUF-CMA game,
   with the signing oracle `Seeded.sign`.
   `Det.forgeAdvantage_le_seedFree` ([Reduction/SeedElimination](FORS/Reduction/SeedElimination.lean)) bounds the advantage
   by the seed-free win of the memoizing adversary, which never asks for the same message twice, plus
   2q/2^256. It splits the eager table at the randomizer inputs `SK.prf || P || M'` of that SK.prf into
   an independent uniform randomizer table (`Det.evalDist_table_split`), and the two runs agree until a
   query names the hidden key (`Det.Marked`): the seed, in a derivation input, or SK.prf, in a
   randomizer input, each with probability at most 2^-256 per query (`Det.marked_hit_le`). A randomizer
   input (93 bytes) is no canonical graph input (`48 + 16 n` bytes, `Det.randomizer_ne_canonical`). The
   uniform randomizer of each message is split into a table of
   steps and an independent table of starts R0 (`Det.evalDist_rtable_split`). The steps are fixed (the
   seed-free game takes them as a parameter, `PublicData.steps`, and is bounded for every table) and
   the starts averaged (`DetValue.avg_advDet`, [Reduction/WinValue](FORS/Reduction/WinValue.lean)).
   - **The walk.** The signer tries R0, R0 + δ, … with the odd step δ of the message
     (`walk_iterate_ne`). For one unsigned message a randomizer is fresh, cached and rejected, or cached
     and landing; the law of the signed pair is the walk value of [ScanSigner/LoopWalk](FORS/ScanSigner/LoopWalk.lean)
     over these statuses (`GraphView.scan_boundW`, [ScanSigner/Scan](FORS/ScanSigner/Scan.lean)), and one digest query raises the selection mass of
     the adversary's pairs by at most (2 − p)/2^128 (`LoopWalk.creation_le`).
   - **The index block.** The index lies in the first digest call of a (message, randomizer) pair
     (`digestIndex_truncate`), so a trial reads that block alone (`blk`, the first of the pair's
     blocks `pblk`) and tests landing on it (`blockIndex`); the final assembly reads every block of
     the landing pair. The run keeps the pair invariant (`PairInv`): a pair whose index block is
     uncached is wholly uncached, and a pair whose index block lands is wholly cached; a trial only
     adds a rejected index block. A query of one call of a fresh pair is treated as a query of all its
     calls, so the whole tuple is uniform at once
     ([CoverPotential/Presample](FORS/CoverPotential/Presample.lean): `storeAll`,
     `interp_presample_new`). The fair-share argument runs over the tuple of a landed pair
     ([ScanSigner/FairShare](FORS/ScanSigner/FairShare.lean): `pcache`, `viewOf`, `fresh_view_mean`);
     `all_read_bound` is the ingredient: a family of cached entries, read in order, is left untouched,
     so a value that only reads them is its value at their cached answers.
   - **One group per message.** The potentials keep the cached pairs of each unsigned message as one
     exclusive group (`LoopWalk.grp`, [ScanSigner/Group](FORS/ScanSigner/Group.lean); `ForsPotential.grpAll`) applied to a one-coin future of the
     pairs still to come: a new pair is paid by one coin `H0.wbarOf` ([CoverPotential/FairCoin](FORS/CoverPotential/FairCoin.lean))
     while the group of its message keeps enough mass on the identity (`FairS`); the number of cached
     landed pairs is capped by an exact martingale (`lam`, at most (64/65)^(2^15) at the start,
     `H0.lam_start`); a signing call is paid by one fresh slot and the group of its message
     (`ForsPotential.sign_term`, [CoverPotential/Groups](FORS/CoverPotential/Groups.lean)). A message with more than half of the budget is heavy
     ([LargeBudget/HeavyTerm](FORS/LargeBudget/HeavyTerm.lean)) and uses one spare slot instead
     (`ForsPotential.det_largeH`).

2. **Graph view and lazy comparison.** The seed-free game is rewritten over a graph of all the honest
   values ([GraphView/Graph](FORS/GraphView/Graph.lean),
   [GraphView/Pruned](FORS/GraphView/Pruned.lean)): the kept subtree and the spine of the
   top layer, every tree of a lower layer on the path of a landed index (`TreeActive`), every WOTS+C
   key of such a tree that a landed index uses (`KeyActive`, `keyActive_iff`), and every FORS
   instance. The signer of the graph view (`GraphView.finishSource`,
   [GraphView/Signer](FORS/GraphView/Signer.lean)) searches the WOTS+C counters of all
   layers first (`layerSearch`), each key signing its message read from the public data (the root of
   the tree below, or the FORS key at the bottom: `PublicData.keyMessage`), and reveals its chain
   values only once every layer succeeded; its hash calls are ticked exactly
   (`hashCalls_finishSign_exact`, [GraphView/Cost](FORS/GraphView/Cost.lean)). It is then
   one interpreted lazy run over the hidden coordinates
   ([LazyRun/Interpreter](FORS/LazyRun/Interpreter.lean), [LazyRun/Debt](FORS/LazyRun/Debt.lean)). The
   preparation searches the counter of every WOTS+C key before the run (`searchAll`,
   [LazyRun/PreparedEncodings](FORS/LazyRun/PreparedEncodings.lean)), and the chain values at and above the
   prepared word of every retained key are exposed at the start (`AboveWord`,
   [LazyRun/Expose](FORS/LazyRun/Expose.lean)). An index whose search fails at any of its layers is
   charged as failing (`failSet`); all searches together fail with probability at most 2^-201
   (`expectedFail_le`, [LazyRun/PreparedRun](FORS/LazyRun/PreparedRun.lean)).

3. **Classification.** The verifier walks the layers from the top
   (`verified_layers`, [Classification/Verifier](FORS/Classification/Verifier.lean)).
   `SignatureWitness.accepted_full_classification` ([Classification/Accepted](FORS/Classification/Accepted.lean))
   classifies an accepted forgery layer by layer, from the top: at each layer either the layer's key
   is opened canonically at the canonical message of its key, or the tree of the layer has a hit (a
   Merkle match against a retained reference leaf, or, in the top layer, a match at the boundary of a
   surrogate), or the key has a WOTS exception (an encoding match, a leaf output match or a chain
   exception). When every layer is canonical, the bottom key signed the honest FORS key and the
   forged opening recovers it: its T_k input is the honest one, so all `k` roots are honest, or its T_k
   query is another input with the honest output (`RootsMatch`, a first-order hit at the instance's
   `froots` position, whose label is the FORS key: `GraphCorrectness.froots_value`). An honest root is
   reached by the honest opening, or a node query on the path hits an honest node, the root's included
   (`NodeMatch` at levels `0 .. a - 1`, a hit at an `fnode` position), or the leaf query is a leaf match
   (`Fors.recover_classification`, [Classification/Fors](FORS/Classification/Fors.lean);
   `Fors.recovered_classification`, [Classification/RecoveredFors](FORS/Classification/RecoveredFors.lean)).
   Every target sits at a fixed address; the encoding target of a key reads its message off the graph
   labels (`labelMessage`), which is the canonical message of every retained key. `win_implies_badA`
   ([Classification/WinRefined](FORS/Classification/WinRefined.lean)) shows a win is one of
   (`badA`, [Classification/RefinedEvents](FORS/Classification/RefinedEvents.lean)):
   - a first-order target hit or a correct guess of a hidden value;
   - a WOTS second-order event at a retained key: a two-edge completion, a contact with a
     unit-neighbour encoding marker, or two contacts;
   - a FORS leaf contact whose secret the run revealed (`RevealedContact`);
   - two FORS leaf contacts at different leaves of one index (`TwoForsContacts`);
   - a near cover (`ForsNear`: covered at every tree but one, which is contacted) or a cover
     (`ForsCover`: in every tree the selected leaf already revealed) of a cached, landed, unsigned digest.

4. **Small budgets (q' ≤ q_h).**
   - **Linear potential** ([SmallBudget/Linear](FORS/SmallBudget/Linear), from
     [Potential](FORS/SmallBudget/Linear/Potential.lean) to
     [ForsSteps](FORS/SmallBudget/Linear/ForsSteps.lean)): charges ρ/2^128 per query, with
     ρ = max(3/2, 2 − 1/(1 + 4032x), 1 + 66x) (a codeword has at most 63 unit neighbours at one chain and
     4032 = 64 · 63 in all, under 64 chains as under the 32 of the compact code:
     `EncodingCode.unitNeighborBound_le`, `neighborBound_le`). It pays first-order hits, WOTS events, unrecorded and
     paired contacts and correct guesses, passes ρ/2^128 per digest query to the cover potential and
     leaves (ρ − 1 − x)/2^128 per FORS leaf query (`smallRoute_potentialF`). A FORS leaf query whose
     written coordinate is still unexposed is latent: it becomes a contact with chance 2^-128 when that
     coordinate is exposed.
   - **Cover potential:** the one-coin FORS potential at baseline ρ/2^128 with the exact cover
     indicator as witness ([CoverPotential/OneCoin](FORS/CoverPotential/OneCoin.lean),
     [CoverPotential/OneCoinGame](FORS/CoverPotential/OneCoinGame.lean)); its H-term is certified by
     Poissonization, splitting into independent indices and moments of the per-tree cover fraction
     ([CoverBound/HTerm](FORS/CoverBound/HTerm.lean), [CoverBound/HTermOption](FORS/CoverBound/HTermOption.lean),
     [Base/Split](FORS/Base/Split.lean)), with the per-index weight 2^-h. The cover event is over `k`
     independent trees: in every tree, the forgery's digest selects a leaf the run has already revealed
     (`TreeCov`, `Covered`). The first two moments of the per-tree cover fraction have closed forms in
     `A = 2^a` — `1 - (1 - 1/A)^n` and its second-moment companion
     ([CoverBound/FirstMoment](FORS/CoverBound/FirstMoment.lean),
     [CoverBound/SecondMoment](FORS/CoverBound/SecondMoment.lean));
     [CoverBound/MomentBounds](FORS/CoverBound/MomentBounds.lean) turns them into kernel-checked
     rational tables and [CoverBound/HTermOption](FORS/CoverBound/HTermOption.lean) raises them to
     the k-th power. A tighter option ([CoverBound/HTermOptionJ](FORS/CoverBound/HTermOptionJ.lean))
     splits by the number of indices with many views (none, one, more; each with its own Chernoff
     parameter), bounds the cover fraction by its support with `n` views, and at a few view counts uses
     the exact law of the trees with no, one or more repeated leaves
     ([CoverBound/ClassLaw](FORS/CoverBound/ClassLaw.lean)); each certificate uses the option with the
     lower bound.
   - **Contact bound A4** ([SmallBudget/Contact/Potential](FORS/SmallBudget/Contact/Potential.lean),
     [SmallBudget/Contact/Signing](FORS/SmallBudget/Contact/Signing.lean), [SmallBudget/Contact/Bound](FORS/SmallBudget/Contact/Bound.lean)): a
     recorded contact is settled once a reveal opens its secret; the signer queries no FORS leaf
     input, and a signing call opens a given leaf with chance at most 2^-b·2^-a plus the mass of the
     cached landed pairs of its message (`hitMass`; `reveal_le_all`,
     [SmallBudget/Contact/RevealRate](FORS/SmallBudget/Contact/RevealRate.lean)), and the near
     forecast is capped at one ([SmallBudget/Contact/NearWitness](FORS/SmallBudget/Contact/NearWitness.lean),
     [CoverBound/NearOption](FORS/CoverBound/NearOption.lean)). A FORS leaf query costs 2^-128(N·rate + 1 − κ),
     rate = 2^-b·2^-a, paid by the slack of the linear potential once κ ≥ 2 − ρ + x + N·rate (`arm_paysF`).
   - **Closing:** `sample_boundF` ([SmallBudget/SampleBound](FORS/SmallBudget/SampleBound.lean)),
     `det_smallF` and the rational check `checkSmallF`
     ([SmallBudget/Closing](FORS/SmallBudget/Closing.lean)):
     ρ + 2^128·B + (2M − 1)·q_h/(M·2^129) + κ·q_h·c + 2^-60 ≤ 2, with M = 2^(h−b), B and c the
     certified cover and near terms.

5. **Large budgets (q' > q_h).** Every digest query pays the baseline times the current survival
   weight ([LargeBudget/SurvivalWeight](FORS/LargeBudget/SurvivalWeight.lean), [LargeBudget/WeightedPotential](FORS/LargeBudget/WeightedPotential.lean)),
   so the baseline is about 2^-127(1 − x); hits cost at most 1 − (1 − x)^2 in total
   (`det_largeW`, [LargeBudget/Route](FORS/LargeBudget/Route.lean)). A chain of Chernoff-split covers
   (`checkCoverW`, [LargeBudget/Covers](FORS/LargeBudget/Covers.lean)) followed by heavy covers
   (`checkCoverH`, N + 1 signatures, [Certificates/Closing](FORS/Certificates/Closing.lean)) bounds
   every budget from q_h to 2^127. The keygen credit K enters the entries of a cover: q' + K is the
   actual budget.

5'. **Survival-weighted route (the 19×9 key of 2^24 only).** The two routes certify that key only up
   to about 15.2 million signatures. Between them, `SWRoute.detSW`
   ([SWRoute/](FORS/SWRoute)) bounds the advantage by `1 − (1 − x)^ρ` plus the weighted cover and near
   start values, the coin and the tail of the own-cell near forecast: it keeps the survival weight of
   the large route but runs it at a state-dependent exponent (`ρ` until a marker, a contact or a near
   cover arms the run, then `2`, more after contacts). It holds for keys that keep every index (b = h)
   with b + a ≥ 31 and one digest call. The rational check `checkCoverSW`
   ([SWRoute/Closing](FORS/SWRoute/Closing.lean)) certifies it entry by entry on [q_h + 1, q_top], and
   `ForsPotential.det_bitsF3` combines the small route up to q_h ≈ 2^119.25, the SW route up to about
   2^121.97 and the large route's covers above. Its certificate
   ([Certificates/H24SW](FORS/Certificates/H24SW.lean)) is 7 entries, each with its rate `ρ`, its cover
   and near options, and a certified tail of the near forecast.

6. **Closing.** `ForsPotential.det_bitsFH` ([Certificates/Closing](FORS/Certificates/Closing.lean))
   combines the two routes from checks parameterized by the total height H, the kept subtree height b,
   the FORS shape k and a, the keygen credit K and the limit N (hypotheses `totalHeight = H`,
   `subtreeHeight = b`, `forsTrees = k`, `forsHeight = a`, `keygenHashCost = K`, `signatureLimit = N`),
   so one checker serves every configuration. The certificates
   ([Certificates/H20](FORS/Certificates/H20.lean) … [H28](FORS/Certificates/H28.lean)),
   generated by `scripts/fors_certificates.py`, are checked by the kernel (`decide +kernel`, exact
   rationals) with q_h ≈ 2^(128+lx):

   | h | full key | b = 20 | 14 | 13 | 12 | 10 | 8 | layered |
   | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
   | 20 | −8.5 | — | −7.375 | −7.25 | −7.125 | −7.0 | −6.875 | — |
   | 22 | −8.875 | −8.5 | −7.5 | −7.375 | −7.25 | −7.0 | −6.875 | — |
   | 24 | −9.125 | −8.625 | −7.5 | −7.375 | −7.25 | −7.0 | −6.875 | −9.125 (19×9: −8.75, three routes; 23×9: −7.875) |
   | 26 | −9.375 | −8.625 | −7.625 | −7.375 | −7.25 | −7.125 | −7.0 | −9.375 |
   | 28 | −11.25 | −8.75 | −7.625 | −7.5 | −7.375 | −7.125 | −7.0 | −11.25 |

   Each limit is the largest N both routes certify on a grid of lx of step 1/8, rounded down to four
   significant digits. A layered key with 24 trees of height 10 is certified like the full key of its
   height with its own, smaller, keygen credit, which does not change the limit; the layered keys with
   19 and 23 trees of height 9 have their own search. The 20 compact configurations are certified the
   same way, on the two routes ([Certificates/Compact](FORS/Certificates/Compact),
   [LifetimesCompact.lean](FORS/LifetimesCompact.lean)); the table above is that of the
   signer-friendly ones.

7. **Fewer bits.** At a target of `bits ≤ 127` bits only the budgets q < 2^bits matter: above, q / 2^bits
   ≥ 1. `ForsPotential.det_bitsS` ([Certificates/ClosingBits](FORS/Certificates/ClosingBits.lean))
   takes the small route alone, at q_h = 2^bits, and compares its closed form with q / 2^bits:
   `checkSmallS` is `checkSmallF` with the right-hand side 2^(128 − bits) in place of 2. At 100 bits
   (`requestedSecurity100`, [Certificates/Bits100](FORS/Certificates/Bits100),
   [Lifetimes100.lean](FORS/Lifetimes100.lean)) every configuration takes the small route with one
   option of one Chernoff factor, and the generic terms of the small route (ρ ≈ 3/2, the coin and the
   near term) are small against the budget 2^28, so every limit is within 0.1% of the cover attack at
   100 bits (exact binomial loads). The moment tables run to n = 255. The compact configurations
   (`requestedSecurityCompact100`, [LifetimesCompact100.lean](FORS/LifetimesCompact100.lean)) are
   certified the same way, and 18 of their 20 limits are at least 99.95% of the cover attack at 100
   bits. The two others are the keys of 2^32 that keep a subtree (16 trees of height 13), which sign
   over 100 times per instance at their limit: there the one option and the tables certify 79.9% of
   the cover attack (2^20 leaves kept) and 57.8% (2^12).

## Gap to the best known attack

At 127 bits, the proved limits of the signer-friendly parameters are 93.9% to 98.3% of the cover
lifetime for the full keys and the layered keys with 24 trees of height 10, 85.5% and 88.6% for the
layered keys with 19 and 23 trees of height 9, and 82.7% to 96.2% for pruned keys. Those of the
compact parameters are 96.4% to 97.8% for the full keys, 85.3% to 98.2% for the layered keys, and
72.6% to 97.9% for pruned keys: 85.7% or more, except the key of 2^32 that keeps 2^12 leaves (72.6%),
which signs over 40 times per instance ([README.md](README.md)). The limits at 100 bits are in step 7.
The remaining loss is structural:

- **Added strategies.** The potentials charge each attack strategy separately and add the charges,
  while an attacker gets only the best one: the linear potential charges a FORS leaf query as a guess
  plus a recorded contact, and the cover, near and contact terms add up.
- **Correct guesses.** The lazy comparison counts a correct guess of a hidden value as a
  failure, although in the scheme it is only as useful as a contact.

## Modeling differences and obligations

- The model input of a tweakable hash is P ‖ ADRS ‖ payload with FIPS 205's 32-byte address; the
  key derivations, the randomizer and the digest calls have no address. Keccak-256 hashes each of
  these inputs as it is (FIPS 205's SHAKE instance, Keccak-256 standing in for SHAKE256): the bytes
  hashed are the model's input, with no re-encoding.
- Strong unforgeability is stated over the model's signatures. It carries over to byte strings for a
  deserializer that inverts `serializeSignature` at the configuration's length (fixed widths, no
  padding, every counter value accepted).
- The signer of the security statement is `Seeded.sign`, which derives the base randomizer and the
  step from SK.prf and the message (`deriveRandomizer`); a successful signature verifies
  (`Completeness.correct`).
- The formal signer returns `none` after 2^32 randomizer trials (`digestAttemptLimit`), or when a
  counter search fails after 2^32 counters (`encodingAttemptLimit`); these never happen in practice.
- The functional model recomputes tree and FORS nodes from the seed. The hash-call counts are those of
  the model; the byte inputs follow FIPS 205 and leanVM's leanSPHINCS (except for the two chain starts
  and the two FORS secrets per derivation and the digest's order, [FORS.md](FORS.md)) by source
  inspection; this is not a
  mechanized refinement of an implementation or an exact hash-trace equivalence.
- **What q counts.** The q of the theorems bounds, in every run, all the hash calls of the experiment
  (`HasHashQueryBound`): the adversary's, the K of key generation, those of the model's signer,
  which keeps no tree, and those of its verifier. A signature costs the randomizer hash, the attempts
  of the walk, the digest calls, the opening of every FORS tree (`treeOpenCost`) and, per layer, the
  message of its key (`keyMessageCost`), the counter search, the published values (`publishedCost`)
  and the path (`treePathCost`): `hashCalls_signLayer_exact`, `hashCalls_finishSign_exact`. The path
  of the top layer rebuilds the kept subtree, c·(2^b − 1) + h − 2b calls for a one-layer key that
  keeps 2^b leaves (`GraphView.hashCalls_treePath_exact`); and a search may run to its limit of 2^32
  calls (`digestAttemptLimit`, `encodingAttemptLimit`), which a bound on every run has to cover. So an
  adversary that asks for all N signatures has q ≥ K + N·T, T the least cost of a signature, and the
  bound q / 2^127 is at least this honest work over 2^127, whatever the adversary computes:

  | theorem | N | T | K + N·T | q / 2^127 at least | with the searches at their limit |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | `h28_full` | 4,731,000,000 | 60,666,535,536 | 2^67.96 | 2^-59.04 | 2^68.06, 2^-58.94 |
  | `compact_h28_full_k16` | 7,116,000,000 | 133,681,511,988 | 2^69.69 | 2^-57.31 | 2^69.73, 2^-57.27 |
  | `h24_pruned12` | 101,900 | 1,048,204 | 2^36.64 | 2^-90.36 | 2^49.64, 2^-77.36 |

  (The last column adds 2^32 − 1 calls per signature for the counter search of each layer and, for a
  pruned key, for the walk.) At 100 bits, with the limits N of that target, q / 2^100 is at least
  2^-30.57, 2^-28.38 and 2^-61.79 for the same three keys (2^-30.47, 2^-28.33 and 2^-48.79 with the
  searches). So the theorems give the full 127 bits per query to an adversary that asks for few
  signatures and makes many hash queries, since its q is then close to its own number of queries;
  for an adversary that asks for all N signatures they give q / 2^127 with its queries added to the
  honest work, and no probability below the figures above. An implementation that keeps its tree does
  far less work per signature than the model; the theorems count the model's. The limits N are not
  affected: each theorem holds at its N, which is below the cover attack.
- The Rust crate ([crates/sphincs](../../crates/sphincs)) implements `Seeded.keygenFromSeed` (its
  key_gen_from_sk_seed), `Seeded.sign` and the verifier for the signer-friendly parameters only (64
  chains of length 4); its tests check its sizes and verification costs against
  [Configurations.lean](FORS/Configurations.lean) and its Keccak-f permutation counts against the
  hashes it computes. Its key_gen first hashes the configuration and the user's seed into the seed
  (configured_seed, an input of 52 or 54 bytes), so that one seed under two configurations gives
  unrelated keys. That call is not in the model: the model's seed S is the configured seed. S is
  uniform, as the model takes it, when the user's seed is uniform and that hash is a random oracle
  apart from the model's (no input of the model has its length), an argument that is not in Lean.
  The Rust signer panics where the formal one returns `none`, after 2^32 randomizers that do not
  land or 2^32 counters that do not encode.
- The compact code has no implementation of the model's signer. [evm/](../../evm) holds the EVM
  verifiers of both parameter sets and a Python reference ([gen.py](../../evm/gen.py)) whose signer
  draws its randomizers its own way, not by `deriveRandomizer`. The digit order of the compact code,
  the more significant nibble of each byte first, is pinned on values in
  [Scheme/Code.lean](FORS/Scheme/Code.lean) (`TargetSum.digitOffset` of chains 0 to 3 is 4, 0, 12, 8).
- The configuration of a verifier (the height, the shape and its layers, the FORS shape, the WOTS+C
  code) is not part of the public key, which is P and the root: the model's verifier takes it from
  `Params`, the Rust one as an argument. The configured seed binds it on the signer's side only. An
  application must bind the configuration to the key, so that a key is never verified under another
  configuration than its own; the theorems say nothing of that case.
- The signature limit N is a condition of the game (`SigningTranscript.Valid`: a forgery counts only
  if at most N signatures were asked for), not something the signer enforces: `Seeded.sign` and the
  Rust signer keep signing past it. The application must count the signatures of a key and stop at N.
- Verification does not enforce membership in the retained subtree. The proof accounts for forgeries
  entering through a surrogate sibling.
- The random oracle stands for the hash: its outputs are uniform 32-byte strings, of which the scheme
  keeps 16 bytes for a tweakable hash and a surrogate, both halves (two secrets) of a WOTS+C or FORS
  derivation, and the digest all 32 bytes of each call.
  `Scheme/VerificationCost.lean` counts Keccak-f permutations on the model inputs ([FORS.md](FORS.md)).
- Every tweakable hash input is P ‖ ADRS ‖ payload, with FIPS 205's 32-byte address
  ADRS = layer ‖ tree ‖ type ‖ key pair ‖ chain address or tree height ‖ hash address or tree index, big
  endian (`fieldBytes`), the layer counted from the bottom (`layerAddress`). The FORS addresses are
  those of the bottom WOTS+C key that signs its key (FIPS 205's split of the index). An input
  determines P, the address and the payload (`fieldInput_injective`,
  [Scheme/Domains](FORS/Scheme/Domains.lean)), and in-range domains have distinct addresses
  (`hashFields_injective`, [GraphView/Position](FORS/GraphView/Position.lean)), so separating
  inputs costs no probability term.
- The digest is FIPS 205's H_msg in counter mode, whose index and `k` leaves read disjoint bits: with
  the unread bits they are a bijection of the digest (`digestSplit_bijective`,
  [Scheme/DigestView](FORS/Scheme/DigestView.lean)), so uniform calls give a uniform index and `k`
  independent uniform leaves (`evalDist_truncateMessageDigest_uniform`,
  `evalDist_fullDigestView_uniform`).

`Axioms.lean` pins the main theorems to their exact axiom lists with `#guard_msgs` and checks that
every declaration of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
