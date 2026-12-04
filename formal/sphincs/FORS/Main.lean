import FORS.Lifetimes
import FORS.Lifetimes100
import FORS.LifetimesCompact
import FORS.LifetimesCompact100

/-!
# leanSPHINCS: every security theorem

This file states every security theorem of the library: one theorem per configuration (parameter
set, height, shape, kept subtree and FORS) and per target. At 127 bits there are 39 for the
signer-friendly parameters, collected by `requestedSecurity`, and 20 for the compact parameters,
collected by `requestedSecurityCompact`; at 100 bits, at larger limits, as many again
(`requestedSecurity100`, `requestedSecurityCompact100`): 118 in all. The proofs live elsewhere
(`Lifetimes.lean`, `Lifetimes100.lean`, `LifetimesCompact.lean`, `LifetimesCompact100.lean`, from the
certificates of `Certificates/`); here each one is a single reference, so a statement below that is
not exactly the one proved does not typecheck.

**What is proved.** `Secure127 P` (below) for the scheme with parameters `P`: in the SUF-CMA game
(`Statement.lean`), the adversary gets the public key, the hash (a random oracle) and a signing
oracle that it may ask for at most `N` signatures (the signature limit of `P`); it wins if it
outputs a message and a signature that verify, other than a pair the signing oracle answered. If
every run of the game makes at most `q ≥ 1` hash queries in total (the adversary's, and those of key
generation, signing and verification), it wins with probability at most `q / 2^127`. The signer of
the game is the model's, which recomputes the kept subtree of its top layer at every signature
(`Seeded.treePath`), so `q` is at least that work for every signature a run asks for: with few
signatures and many hash queries of the adversary the bound is 127 bits per query, and with all `N`
signatures it is at least the honest work over `2^127` (README.md, "What q counts", has the figures).

**The parameters** (`Scheme.lean`) of the signer-friendly set; the compact set is described at its
section below. Every key has an index of `h` bits, `h ∈ {20, 22, 24, 26, 28}`,
and a few-time signature of `k` FORS trees of height `a`: `k = 24` and `a = 10`, the same for every
pruning of a height so that verification does not depend on it, except the layered keys of the
lifetimes `2^24` and `2^26`, both at `h = 24`, with 19 and 23 trees of height 9 (`scripts/scheme.py`).
Layered keys are at `h ∈ {24, 26, 28}`:
* `.pruned (h := h) (b := h) (k := k) (a := a) (N := N)`: the **full key**, one tree of height `h`,
  all built;
* `.pruned (h := h) (b := b) (k := k) (a := a) (N := N)`: a **pruned key**, the same tree, of which
  key generation builds only a subtree of height `b`; the signer grinds its randomizer until the
  index lands in it;
* `.layered (h := h) (d := 3) (ℓ := ℓ) (k := k) (a := a) (N := N)`: a **layered key**, three layers,
  the two lower ones of height `ℓ` and the top one of height `h - 2ℓ`.

**The hash** is Keccak-256: the random oracle stands for it. Signature sizes and verification costs
(Keccak-f permutations) are in `Configurations.lean`.
-/

namespace FORS

open Security ENNReal

/-- **The claim**, for the scheme with parameters `P`: every adversary whose runs of the SUF-CMA game
make at most `q ≥ 1` hash queries in total forges with probability at most `q / 2^127`. -/
def Secure127 (P : Params) : Prop :=
  letI := P
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ 127 : ℕ) : ℝ≥0∞)

/-! ## h = 20 -/

/-- Full key: 17,650,000 signatures. -/
theorem h20_full : Secure127 (.pruned (h := 20) (b := 20) (k := 24) (a := 10) (N := 17_650_000)) :=
  Lifetimes.h20_full_bits
/-- Pruned key, kept subtree of height 14: 327,400 signatures. -/
theorem h20_pruned14 : Secure127 (.pruned (h := 20) (b := 14) (k := 24) (a := 10) (N := 327_400)) :=
  Lifetimes.h20_pruned14_bits
/-- Pruned key, kept subtree of height 13: 168,300 signatures. -/
theorem h20_pruned13 : Secure127 (.pruned (h := 20) (b := 13) (k := 24) (a := 10) (N := 168_300)) :=
  Lifetimes.h20_pruned13_bits
/-- Pruned key, kept subtree of height 12: 86,430 signatures. -/
theorem h20_pruned12 : Secure127 (.pruned (h := 20) (b := 12) (k := 24) (a := 10) (N := 86_430)) :=
  Lifetimes.h20_pruned12_bits
/-- Pruned key, kept subtree of height 10: 22,850 signatures. -/
theorem h20_pruned10 : Secure127 (.pruned (h := 20) (b := 10) (k := 24) (a := 10) (N := 22_850)) :=
  Lifetimes.h20_pruned10_bits
/-- Pruned key, kept subtree of height 8: 6,036 signatures. -/
theorem h20_pruned8 : Secure127 (.pruned (h := 20) (b := 8) (k := 24) (a := 10) (N := 6_036)) :=
  Lifetimes.h20_pruned8_bits

/-! ## h = 22 -/

/-- Full key: 72,220,000 signatures. -/
theorem h22_full : Secure127 (.pruned (h := 22) (b := 22) (k := 24) (a := 10) (N := 72_220_000)) :=
  Lifetimes.h22_full_bits
/-- Pruned key, kept subtree of height 20: 19,240,000 signatures. -/
theorem h22_pruned20 : Secure127 (.pruned (h := 22) (b := 20) (k := 24) (a := 10) (N := 19_240_000)) :=
  Lifetimes.h22_pruned20_bits
/-- Pruned key, kept subtree of height 14: 356,000 signatures. -/
theorem h22_pruned14 : Secure127 (.pruned (h := 22) (b := 14) (k := 24) (a := 10) (N := 356_000)) :=
  Lifetimes.h22_pruned14_bits
/-- Pruned key, kept subtree of height 13: 182,800 signatures. -/
theorem h22_pruned13 : Secure127 (.pruned (h := 22) (b := 13) (k := 24) (a := 10) (N := 182_800)) :=
  Lifetimes.h22_pruned13_bits
/-- Pruned key, kept subtree of height 12: 93,890 signatures. -/
theorem h22_pruned12 : Secure127 (.pruned (h := 22) (b := 12) (k := 24) (a := 10) (N := 93_890)) :=
  Lifetimes.h22_pruned12_bits
/-- Pruned key, kept subtree of height 10: 24,790 signatures. -/
theorem h22_pruned10 : Secure127 (.pruned (h := 22) (b := 10) (k := 24) (a := 10) (N := 24_790)) :=
  Lifetimes.h22_pruned10_bits
/-- Pruned key, kept subtree of height 8: 6,547 signatures. -/
theorem h22_pruned8 : Secure127 (.pruned (h := 22) (b := 8) (k := 24) (a := 10) (N := 6_547)) :=
  Lifetimes.h22_pruned8_bits

/-! ## h = 24 (layered: 10 + 7 + 7) -/

/-- Full key: 293,000,000 signatures. -/
theorem h24_full : Secure127 (.pruned (h := 24) (b := 24) (k := 24) (a := 10) (N := 293_000_000)) :=
  Lifetimes.h24_full_bits
/-- Pruned key, kept subtree of height 20: 20,920,000 signatures. -/
theorem h24_pruned20 : Secure127 (.pruned (h := 24) (b := 20) (k := 24) (a := 10) (N := 20_920_000)) :=
  Lifetimes.h24_pruned20_bits
/-- Pruned key, kept subtree of height 14: 387,200 signatures. -/
theorem h24_pruned14 : Secure127 (.pruned (h := 24) (b := 14) (k := 24) (a := 10) (N := 387_200)) :=
  Lifetimes.h24_pruned14_bits
/-- Pruned key, kept subtree of height 13: 198,700 signatures. -/
theorem h24_pruned13 : Secure127 (.pruned (h := 24) (b := 13) (k := 24) (a := 10) (N := 198_700)) :=
  Lifetimes.h24_pruned13_bits
/-- Pruned key, kept subtree of height 12: 101,900 signatures. -/
theorem h24_pruned12 : Secure127 (.pruned (h := 24) (b := 12) (k := 24) (a := 10) (N := 101_900)) :=
  Lifetimes.h24_pruned12_bits
/-- Pruned key, kept subtree of height 10: 26,860 signatures. -/
theorem h24_pruned10 : Secure127 (.pruned (h := 24) (b := 10) (k := 24) (a := 10) (N := 26_860)) :=
  Lifetimes.h24_pruned10_bits
/-- Pruned key, kept subtree of height 8: 7,099 signatures. -/
theorem h24_pruned8 : Secure127 (.pruned (h := 24) (b := 8) (k := 24) (a := 10) (N := 7_099)) :=
  Lifetimes.h24_pruned8_bits
/-- Layered key, 10 + 7 + 7: 293,000,000 signatures. -/
theorem h24_layered : Secure127 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 24) (a := 10) (N := 293_000_000)) :=
  Lifetimes.h24_layered_bits
/-- Layered key, 10 + 7 + 7, 23 FORS trees of height 9 (the lifetime `2^26`): 73,380,000 signatures. -/
theorem h24_layered_k23 : Secure127 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 23) (a := 9) (N := 73_380_000)) :=
  Lifetimes.h24_layered_k23_bits
/-- Layered key, 10 + 7 + 7, 19 FORS trees of height 9 (the lifetime `2^24`): 16,777,216 signatures. -/
theorem h24_layered_k19 : Secure127 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 19) (a := 9) (N := 16_777_216)) :=
  Lifetimes.h24_layered_k19_bits

/-! ## h = 26 (layered: 10 + 8 + 8) -/

/-- Full key: 1,182,000,000 signatures. -/
theorem h26_full : Secure127 (.pruned (h := 26) (b := 26) (k := 24) (a := 10) (N := 1_182_000_000)) :=
  Lifetimes.h26_full_bits
/-- Pruned key, kept subtree of height 20: 22,750,000 signatures. -/
theorem h26_pruned20 : Secure127 (.pruned (h := 26) (b := 20) (k := 24) (a := 10) (N := 22_750_000)) :=
  Lifetimes.h26_pruned20_bits
/-- Pruned key, kept subtree of height 14: 419,700 signatures. -/
theorem h26_pruned14 : Secure127 (.pruned (h := 26) (b := 14) (k := 24) (a := 10) (N := 419_700)) :=
  Lifetimes.h26_pruned14_bits
/-- Pruned key, kept subtree of height 13: 215,400 signatures. -/
theorem h26_pruned13 : Secure127 (.pruned (h := 26) (b := 13) (k := 24) (a := 10) (N := 215_400)) :=
  Lifetimes.h26_pruned13_bits
/-- Pruned key, kept subtree of height 12: 110,500 signatures. -/
theorem h26_pruned12 : Secure127 (.pruned (h := 26) (b := 12) (k := 24) (a := 10) (N := 110_500)) :=
  Lifetimes.h26_pruned12_bits
/-- Pruned key, kept subtree of height 10: 29,130 signatures. -/
theorem h26_pruned10 : Secure127 (.pruned (h := 26) (b := 10) (k := 24) (a := 10) (N := 29_130)) :=
  Lifetimes.h26_pruned10_bits
/-- Pruned key, kept subtree of height 8: 7,677 signatures. -/
theorem h26_pruned8 : Secure127 (.pruned (h := 26) (b := 8) (k := 24) (a := 10) (N := 7_677)) :=
  Lifetimes.h26_pruned8_bits
/-- Layered key, 10 + 8 + 8: 1,182,000,000 signatures. -/
theorem h26_layered : Secure127 (.layered (h := 26) (d := 3) (ℓ := 8) (k := 24) (a := 10) (N := 1_182_000_000)) :=
  Lifetimes.h26_layered_bits

/-! ## h = 28 (layered: 10 + 9 + 9) -/

/-- Full key: 4,731,000,000 signatures. -/
theorem h28_full : Secure127 (.pruned (h := 28) (b := 28) (k := 24) (a := 10) (N := 4_731_000_000)) :=
  Lifetimes.h28_full_bits
/-- Pruned key, kept subtree of height 20: 24,710,000 signatures. -/
theorem h28_pruned20 : Secure127 (.pruned (h := 28) (b := 20) (k := 24) (a := 10) (N := 24_710_000)) :=
  Lifetimes.h28_pruned20_bits
/-- Pruned key, kept subtree of height 14: 455,600 signatures. -/
theorem h28_pruned14 : Secure127 (.pruned (h := 28) (b := 14) (k := 24) (a := 10) (N := 455_600)) :=
  Lifetimes.h28_pruned14_bits
/-- Pruned key, kept subtree of height 13: 233,500 signatures. -/
theorem h28_pruned13 : Secure127 (.pruned (h := 28) (b := 13) (k := 24) (a := 10) (N := 233_500)) :=
  Lifetimes.h28_pruned13_bits
/-- Pruned key, kept subtree of height 12: 119,800 signatures. -/
theorem h28_pruned12 : Secure127 (.pruned (h := 28) (b := 12) (k := 24) (a := 10) (N := 119_800)) :=
  Lifetimes.h28_pruned12_bits
/-- Pruned key, kept subtree of height 10: 31,600 signatures. -/
theorem h28_pruned10 : Secure127 (.pruned (h := 28) (b := 10) (k := 24) (a := 10) (N := 31_600)) :=
  Lifetimes.h28_pruned10_bits
/-- Pruned key, kept subtree of height 8: 8,313 signatures. -/
theorem h28_pruned8 : Secure127 (.pruned (h := 28) (b := 8) (k := 24) (a := 10) (N := 8_313)) :=
  Lifetimes.h28_pruned8_bits
/-- Layered key, 10 + 9 + 9: 4,731,000,000 signatures. -/
theorem h28_layered : Secure127 (.layered (h := 28) (d := 3) (ℓ := 9) (k := 24) (a := 10) (N := 4_731_000_000)) :=
  Lifetimes.h28_layered_bits

/-! ## All together -/

/-- The 39 configurations above. -/
def configurations : List Params := [
  .pruned 20 20 24 10 17_650_000, .pruned 20 14 24 10 327_400, .pruned 20 13 24 10 168_300,
  .pruned 20 12 24 10 86_430, .pruned 20 10 24 10 22_850, .pruned 20 8 24 10 6_036,
  .pruned 22 22 24 10 72_220_000, .pruned 22 20 24 10 19_240_000,
  .pruned 22 14 24 10 356_000, .pruned 22 13 24 10 182_800, .pruned 22 12 24 10 93_890,
  .pruned 22 10 24 10 24_790, .pruned 22 8 24 10 6_547,
  .pruned 24 24 24 10 293_000_000, .pruned 24 20 24 10 20_920_000, .pruned 24 14 24 10 387_200,
  .pruned 24 13 24 10 198_700, .pruned 24 12 24 10 101_900, .pruned 24 10 24 10 26_860,
  .pruned 24 8 24 10 7_099, .layered 24 3 7 24 10 293_000_000, .layered 24 3 7 23 9 73_380_000,
  .layered 24 3 7 19 9 16_777_216, .pruned 26 26 24 10 1_182_000_000,
  .pruned 26 20 24 10 22_750_000, .pruned 26 14 24 10 419_700, .pruned 26 13 24 10 215_400,
  .pruned 26 12 24 10 110_500, .pruned 26 10 24 10 29_130, .pruned 26 8 24 10 7_677,
  .layered 26 3 8 24 10 1_182_000_000, .pruned 28 28 24 10 4_731_000_000,
  .pruned 28 20 24 10 24_710_000, .pruned 28 14 24 10 455_600, .pruned 28 13 24 10 233_500,
  .pruned 28 12 24 10 119_800, .pruned 28 10 24 10 31_600, .pruned 28 8 24 10 8_313,
  .layered 28 3 9 24 10 4_731_000_000]

/-- **Main theorem**: every configuration has 127 bits of SUF-CMA security. -/
theorem requestedSecurity : ∀ P ∈ configurations, Secure127 P := by
  simp only [configurations, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨h20_full, h20_pruned14, h20_pruned13, h20_pruned12, h20_pruned10, h20_pruned8,
    h22_full, h22_pruned20, h22_pruned14, h22_pruned13, h22_pruned12, h22_pruned10, h22_pruned8,
    h24_full, h24_pruned20, h24_pruned14, h24_pruned13, h24_pruned12, h24_pruned10,
    h24_pruned8, h24_layered, h24_layered_k23, h24_layered_k19, h26_full, h26_pruned20, h26_pruned14, h26_pruned13, h26_pruned12,
    h26_pruned10, h26_pruned8, h26_layered, h28_full, h28_pruned20, h28_pruned14, h28_pruned13,
    h28_pruned12, h28_pruned10, h28_pruned8, h28_layered⟩

/-! # The compact parameter set

WOTS+C with 32 chains of length 16 and target sum 301 (`.compactPruned`, `.compactLayered`), with taller
FORS trees: a pruned key of height 22 to 28 with 13 trees of height 13 (16 at the lifetime `2^32`), keeping a
subtree of height 12 or 20 or all of it, and a layered key of three layers, 10 + 8 + 8 or 12 + 8 + 8, with 13
to 21 trees of height 11 (`scripts/scheme.py`). 20 configurations, then `requestedSecurityCompact`. -/

/-! ## Compact, h = 22 -/

/-- Full key, 13 FORS trees of height 13: 21,550,000 signatures. -/
theorem compact_h22_full_k13 : Secure127 (.compactPruned (h := 22) (b := 22) (k := 13) (a := 13) (N := 21_550_000)) :=
  LifetimesCompact.h22_full_k13_bits
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 6,274,000 signatures. -/
theorem compact_h22_pruned20_k13 : Secure127 (.compactPruned (h := 22) (b := 20) (k := 13) (a := 13) (N := 6_274_000)) :=
  LifetimesCompact.h22_pruned20_k13_bits
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 39,830 signatures. -/
theorem compact_h22_pruned12_k13 : Secure127 (.compactPruned (h := 22) (b := 12) (k := 13) (a := 13) (N := 39_830)) :=
  LifetimesCompact.h22_pruned12_k13_bits

/-! ## Compact, h = 24 -/

/-- Full key, 13 FORS trees of height 13: 86,380,000 signatures. -/
theorem compact_h24_full_k13 : Secure127 (.compactPruned (h := 24) (b := 24) (k := 13) (a := 13) (N := 86_380_000)) :=
  LifetimesCompact.h24_full_k13_bits
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 7,404,000 signatures. -/
theorem compact_h24_pruned20_k13 : Secure127 (.compactPruned (h := 24) (b := 20) (k := 13) (a := 13) (N := 7_404_000)) :=
  LifetimesCompact.h24_pruned20_k13_bits
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 47,120 signatures. -/
theorem compact_h24_pruned12_k13 : Secure127 (.compactPruned (h := 24) (b := 12) (k := 13) (a := 13) (N := 47_120)) :=
  LifetimesCompact.h24_pruned12_k13_bits

/-! ## Compact, h = 26 (layered: 10 + 8 + 8) -/

/-- Full key, 13 FORS trees of height 13: 345,500,000 signatures. -/
theorem compact_h26_full_k13 : Secure127 (.compactPruned (h := 26) (b := 26) (k := 13) (a := 13) (N := 345_500_000)) :=
  LifetimesCompact.h26_full_k13_bits
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 8,626,000 signatures. -/
theorem compact_h26_pruned20_k13 : Secure127 (.compactPruned (h := 26) (b := 20) (k := 13) (a := 13) (N := 8_626_000)) :=
  LifetimesCompact.h26_pruned20_k13_bits
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 55,120 signatures. -/
theorem compact_h26_pruned12_k13 : Secure127 (.compactPruned (h := 26) (b := 12) (k := 13) (a := 13) (N := 55_120)) :=
  LifetimesCompact.h26_pruned12_k13_bits
/-- Layered key (10 + 8 + 8), 13 FORS trees of height 11: 17,950,000 signatures. -/
theorem compact_h26_layered_k13 : Secure127 (.compactLayered (h := 26) (d := 3) (ℓ := 8) (k := 13) (a := 11) (N := 17_950_000)) :=
  LifetimesCompact.h26_layered_k13_bits

/-! ## Compact, h = 28 (layered: 12 + 8 + 8) -/

/-- Full key, 13 FORS trees of height 13: 1,382,000,000 signatures. -/
theorem compact_h28_full_k13 : Secure127 (.compactPruned (h := 28) (b := 28) (k := 13) (a := 13) (N := 1_382_000_000)) :=
  LifetimesCompact.h28_full_k13_bits
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 9,997,000 signatures. -/
theorem compact_h28_pruned20_k13 : Secure127 (.compactPruned (h := 28) (b := 20) (k := 13) (a := 13) (N := 9_997_000)) :=
  LifetimesCompact.h28_pruned20_k13_bits
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 64,190 signatures. -/
theorem compact_h28_pruned12_k13 : Secure127 (.compactPruned (h := 28) (b := 12) (k := 13) (a := 13) (N := 64_190)) :=
  LifetimesCompact.h28_pruned12_k13_bits
/-- Full key, 16 FORS trees of height 13: 7,116,000,000 signatures. -/
theorem compact_h28_full_k16 : Secure127 (.compactPruned (h := 28) (b := 28) (k := 16) (a := 13) (N := 7_116_000_000)) :=
  LifetimesCompact.h28_full_k16_bits
/-- Pruned key, kept subtree of height 20, 16 FORS trees of height 13: 41,810,000 signatures. -/
theorem compact_h28_pruned20_k16 : Secure127 (.compactPruned (h := 28) (b := 20) (k := 16) (a := 13) (N := 41_810_000)) :=
  LifetimesCompact.h28_pruned20_k16_bits
/-- Pruned key, kept subtree of height 12, 16 FORS trees of height 13: 179,200 signatures. -/
theorem compact_h28_pruned12_k16 : Secure127 (.compactPruned (h := 28) (b := 12) (k := 16) (a := 13) (N := 179_200)) :=
  LifetimesCompact.h28_pruned12_k16_bits
/-- Layered key (12 + 8 + 8), 13 FORS trees of height 11: 78,380,000 signatures. -/
theorem compact_h28_layered_k13 : Secure127 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 13) (a := 11) (N := 78_380_000)) :=
  LifetimesCompact.h28_layered_k13_bits
/-- Layered key (12 + 8 + 8), 15 FORS trees of height 11: 543,300,000 signatures. -/
theorem compact_h28_layered_k15 : Secure127 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 15) (a := 11) (N := 543_300_000)) :=
  LifetimesCompact.h28_layered_k15_bits
/-- Layered key (12 + 8 + 8), 17 FORS trees of height 11: 1,648,000,000 signatures. -/
theorem compact_h28_layered_k17 : Secure127 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 17) (a := 11) (N := 1_648_000_000)) :=
  LifetimesCompact.h28_layered_k17_bits
/-- Layered key (12 + 8 + 8), 21 FORS trees of height 11: 6,122,000,000 signatures. -/
theorem compact_h28_layered_k21 : Secure127 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 21) (a := 11) (N := 6_122_000_000)) :=
  LifetimesCompact.h28_layered_k21_bits

/-- The 20 configurations of the compact parameter set. -/
def compactConfigurations : List Params := [
  .compactPruned 22 22 13 13 21_550_000, .compactPruned 22 20 13 13 6_274_000,
  .compactPruned 22 12 13 13 39_830, .compactPruned 24 24 13 13 86_380_000,
  .compactPruned 24 20 13 13 7_404_000, .compactPruned 24 12 13 13 47_120,
  .compactPruned 26 26 13 13 345_500_000, .compactPruned 26 20 13 13 8_626_000,
  .compactPruned 26 12 13 13 55_120, .compactLayered 26 3 8 13 11 17_950_000,
  .compactPruned 28 28 13 13 1_382_000_000, .compactPruned 28 20 13 13 9_997_000,
  .compactPruned 28 12 13 13 64_190, .compactPruned 28 28 16 13 7_116_000_000,
  .compactPruned 28 20 16 13 41_810_000, .compactPruned 28 12 16 13 179_200,
  .compactLayered 28 3 8 13 11 78_380_000, .compactLayered 28 3 8 15 11 543_300_000,
  .compactLayered 28 3 8 17 11 1_648_000_000, .compactLayered 28 3 8 21 11 6_122_000_000]

/-- **127-bit security of every compact configuration.** -/
theorem requestedSecurityCompact : ∀ P ∈ compactConfigurations, Secure127 P := by
  simp only [compactConfigurations, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨compact_h22_full_k13, compact_h22_pruned20_k13, compact_h22_pruned12_k13, compact_h24_full_k13,
    compact_h24_pruned20_k13, compact_h24_pruned12_k13, compact_h26_full_k13, compact_h26_pruned20_k13,
    compact_h26_pruned12_k13, compact_h26_layered_k13, compact_h28_full_k13, compact_h28_pruned20_k13,
    compact_h28_pruned12_k13, compact_h28_full_k16, compact_h28_pruned20_k16, compact_h28_pruned12_k16,
    compact_h28_layered_k13, compact_h28_layered_k15, compact_h28_layered_k17, compact_h28_layered_k21⟩

/-- `Secure127` is the target `SecurityBits P 127` of `Statement.lean`, spelled out. -/
theorem secure127_iff (P : Params) : Secure127 P ↔ SecurityBits P 127 := Iff.rfl


/-! ## 100 bits

The same game at a lower target: `Secure100 P` bounds the forgery probability by `q / 2^100`. Such a
target constrains only the budgets `q < 2^100`, which the small route alone covers
(`ForsPotential.det_bitsS`, `Certificates/ClosingBits.lean`), so the limits of the signer-friendly
parameters are within 0.1% of the cover attack at 100 bits, the signature count at which a digest
query covers a FORS instance with probability `2^-100` (the compact parameters, further down, have
two exceptions). -/

/-- **The claim at 100 bits**, for the scheme with parameters `P`: every adversary whose runs of the
SUF-CMA game make at most `q ≥ 1` hash queries in total forges with probability at most `q / 2^100`. -/
def Secure100 (P : Params) : Prop :=
  letI := P
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ 100 : ℕ) : ℝ≥0∞)

/-- `Secure100` is the target `SecurityBits P 100` of `Statement.lean`, spelled out. -/
theorem secure100_iff (P : Params) : Secure100 P ↔ SecurityBits P 100 := Iff.rfl

/-! ### h = 20, 100 bits -/

/-- Full key: 51,330,000 signatures at 100 bits. -/
theorem h20_full_100 : Secure100 (.pruned (h := 20) (b := 20) (k := 24) (a := 10) (N := 51_330_000)) :=
  Lifetimes.h20_full_bits100
/-- Pruned key, kept subtree of height 14: 987,800 signatures at 100 bits. -/
theorem h20_pruned14_100 : Secure100 (.pruned (h := 20) (b := 14) (k := 24) (a := 10) (N := 987_800)) :=
  Lifetimes.h20_pruned14_bits100
/-- Pruned key, kept subtree of height 13: 511,100 signatures at 100 bits. -/
theorem h20_pruned13_100 : Secure100 (.pruned (h := 20) (b := 13) (k := 24) (a := 10) (N := 511_100)) :=
  Lifetimes.h20_pruned13_bits100
/-- Pruned key, kept subtree of height 12: 264,400 signatures at 100 bits. -/
theorem h20_pruned12_100 : Secure100 (.pruned (h := 20) (b := 12) (k := 24) (a := 10) (N := 264_400)) :=
  Lifetimes.h20_pruned12_bits100
/-- Pruned key, kept subtree of height 10: 70,800 signatures at 100 bits. -/
theorem h20_pruned10_100 : Secure100 (.pruned (h := 20) (b := 10) (k := 24) (a := 10) (N := 70_800)) :=
  Lifetimes.h20_pruned10_bits100
/-- Pruned key, kept subtree of height 8: 18,940 signatures at 100 bits. -/
theorem h20_pruned8_100 : Secure100 (.pruned (h := 20) (b := 8) (k := 24) (a := 10) (N := 18_940)) :=
  Lifetimes.h20_pruned8_bits100
/-! ### h = 22, 100 bits -/

/-- Full key: 205,300,000 signatures at 100 bits. -/
theorem h22_full_100 : Secure100 (.pruned (h := 22) (b := 22) (k := 24) (a := 10) (N := 205_300_000)) :=
  Lifetimes.h22_full_bits100
/-- Pruned key, kept subtree of height 20: 55,040,000 signatures at 100 bits. -/
theorem h22_pruned20_100 : Secure100 (.pruned (h := 22) (b := 20) (k := 24) (a := 10) (N := 55_040_000)) :=
  Lifetimes.h22_pruned20_bits100
/-- Pruned key, kept subtree of height 14: 1,057,000 signatures at 100 bits. -/
theorem h22_pruned14_100 : Secure100 (.pruned (h := 22) (b := 14) (k := 24) (a := 10) (N := 1_057_000)) :=
  Lifetimes.h22_pruned14_bits100
/-- Pruned key, kept subtree of height 13: 547,400 signatures at 100 bits. -/
theorem h22_pruned13_100 : Secure100 (.pruned (h := 22) (b := 13) (k := 24) (a := 10) (N := 547_400)) :=
  Lifetimes.h22_pruned13_bits100
/-- Pruned key, kept subtree of height 12: 283,200 signatures at 100 bits. -/
theorem h22_pruned12_100 : Secure100 (.pruned (h := 22) (b := 12) (k := 24) (a := 10) (N := 283_200)) :=
  Lifetimes.h22_pruned12_bits100
/-- Pruned key, kept subtree of height 10: 75,780 signatures at 100 bits. -/
theorem h22_pruned10_100 : Secure100 (.pruned (h := 22) (b := 10) (k := 24) (a := 10) (N := 75_780)) :=
  Lifetimes.h22_pruned10_bits100
/-- Pruned key, kept subtree of height 8: 20,270 signatures at 100 bits. -/
theorem h22_pruned8_100 : Secure100 (.pruned (h := 22) (b := 8) (k := 24) (a := 10) (N := 20_270)) :=
  Lifetimes.h22_pruned8_bits100
/-! ### h = 24, 100 bits -/

/-- Full key: 821,300,000 signatures at 100 bits. -/
theorem h24_full_100 : Secure100 (.pruned (h := 24) (b := 24) (k := 24) (a := 10) (N := 821_300_000)) :=
  Lifetimes.h24_full_bits100
/-- Pruned key, kept subtree of height 20: 59,000,000 signatures at 100 bits. -/
theorem h24_pruned20_100 : Secure100 (.pruned (h := 24) (b := 20) (k := 24) (a := 10) (N := 59_000_000)) :=
  Lifetimes.h24_pruned20_bits100
/-- Pruned key, kept subtree of height 14: 1,132,000 signatures at 100 bits. -/
theorem h24_pruned14_100 : Secure100 (.pruned (h := 24) (b := 14) (k := 24) (a := 10) (N := 1_132_000)) :=
  Lifetimes.h24_pruned14_bits100
/-- Pruned key, kept subtree of height 13: 586,000 signatures at 100 bits. -/
theorem h24_pruned13_100 : Secure100 (.pruned (h := 24) (b := 13) (k := 24) (a := 10) (N := 586_000)) :=
  Lifetimes.h24_pruned13_bits100
/-- Pruned key, kept subtree of height 12: 303,100 signatures at 100 bits. -/
theorem h24_pruned12_100 : Secure100 (.pruned (h := 24) (b := 12) (k := 24) (a := 10) (N := 303_100)) :=
  Lifetimes.h24_pruned12_bits100
/-- Pruned key, kept subtree of height 10: 81,090 signatures at 100 bits. -/
theorem h24_pruned10_100 : Secure100 (.pruned (h := 24) (b := 10) (k := 24) (a := 10) (N := 81_090)) :=
  Lifetimes.h24_pruned10_bits100
/-- Pruned key, kept subtree of height 8: 21,690 signatures at 100 bits. -/
theorem h24_pruned8_100 : Secure100 (.pruned (h := 24) (b := 8) (k := 24) (a := 10) (N := 21_690)) :=
  Lifetimes.h24_pruned8_bits100
/-- Layered key, 10 + 7 + 7: 821,300,000 signatures at 100 bits. -/
theorem h24_layered_100 : Secure100 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 24) (a := 10) (N := 821_300_000)) :=
  Lifetimes.h24_layered_bits100
/-- Layered key, 10 + 7 + 7, 23 FORS trees of height 9: 296,100,000 signatures at 100 bits. -/
theorem h24_layered_k23_100 : Secure100 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 23) (a := 9) (N := 296_100_000)) :=
  Lifetimes.h24_layered_k23_bits100
/-- Layered key, 10 + 7 + 7, 19 FORS trees of height 9: 126,800,000 signatures at 100 bits. -/
theorem h24_layered_k19_100 : Secure100 (.layered (h := 24) (d := 3) (ℓ := 7) (k := 19) (a := 9) (N := 126_800_000)) :=
  Lifetimes.h24_layered_k19_bits100
/-! ### h = 26, 100 bits -/

/-- Full key: 3,285,000,000 signatures at 100 bits. -/
theorem h26_full_100 : Secure100 (.pruned (h := 26) (b := 26) (k := 24) (a := 10) (N := 3_285_000_000)) :=
  Lifetimes.h26_full_bits100
/-- Pruned key, kept subtree of height 20: 63,210,000 signatures at 100 bits. -/
theorem h26_pruned20_100 : Secure100 (.pruned (h := 26) (b := 20) (k := 24) (a := 10) (N := 63_210_000)) :=
  Lifetimes.h26_pruned20_bits100
/-- Pruned key, kept subtree of height 14: 1,212,000 signatures at 100 bits. -/
theorem h26_pruned14_100 : Secure100 (.pruned (h := 26) (b := 14) (k := 24) (a := 10) (N := 1_212_000)) :=
  Lifetimes.h26_pruned14_bits100
/-- Pruned key, kept subtree of height 13: 627,100 signatures at 100 bits. -/
theorem h26_pruned13_100 : Secure100 (.pruned (h := 26) (b := 13) (k := 24) (a := 10) (N := 627_100)) :=
  Lifetimes.h26_pruned13_bits100
/-- Pruned key, kept subtree of height 12: 324,300 signatures at 100 bits. -/
theorem h26_pruned12_100 : Secure100 (.pruned (h := 26) (b := 12) (k := 24) (a := 10) (N := 324_300)) :=
  Lifetimes.h26_pruned12_bits100
/-- Pruned key, kept subtree of height 10: 86,760 signatures at 100 bits. -/
theorem h26_pruned10_100 : Secure100 (.pruned (h := 26) (b := 10) (k := 24) (a := 10) (N := 86_760)) :=
  Lifetimes.h26_pruned10_bits100
/-- Pruned key, kept subtree of height 8: 23,200 signatures at 100 bits. -/
theorem h26_pruned8_100 : Secure100 (.pruned (h := 26) (b := 8) (k := 24) (a := 10) (N := 23_200)) :=
  Lifetimes.h26_pruned8_bits100
/-- Layered key, 10 + 8 + 8: 3,285,000,000 signatures at 100 bits. -/
theorem h26_layered_100 : Secure100 (.layered (h := 26) (d := 3) (ℓ := 8) (k := 24) (a := 10) (N := 3_285_000_000)) :=
  Lifetimes.h26_layered_bits100
/-! ### h = 28, 100 bits -/

/-- Full key: 13,140,000,000 signatures at 100 bits. -/
theorem h28_full_100 : Secure100 (.pruned (h := 28) (b := 28) (k := 24) (a := 10) (N := 13_140_000_000)) :=
  Lifetimes.h28_full_bits100
/-- Pruned key, kept subtree of height 20: 67,710,000 signatures at 100 bits. -/
theorem h28_pruned20_100 : Secure100 (.pruned (h := 28) (b := 20) (k := 24) (a := 10) (N := 67_710_000)) :=
  Lifetimes.h28_pruned20_bits100
/-- Pruned key, kept subtree of height 14: 1,297,000 signatures at 100 bits. -/
theorem h28_pruned14_100 : Secure100 (.pruned (h := 28) (b := 14) (k := 24) (a := 10) (N := 1_297_000)) :=
  Lifetimes.h28_pruned14_bits100
/-- Pruned key, kept subtree of height 13: 671,000 signatures at 100 bits. -/
theorem h28_pruned13_100 : Secure100 (.pruned (h := 28) (b := 13) (k := 24) (a := 10) (N := 671_000)) :=
  Lifetimes.h28_pruned13_bits100
/-- Pruned key, kept subtree of height 12: 347,000 signatures at 100 bits. -/
theorem h28_pruned12_100 : Secure100 (.pruned (h := 28) (b := 12) (k := 24) (a := 10) (N := 347_000)) :=
  Lifetimes.h28_pruned12_bits100
/-- Pruned key, kept subtree of height 10: 92,800 signatures at 100 bits. -/
theorem h28_pruned10_100 : Secure100 (.pruned (h := 28) (b := 10) (k := 24) (a := 10) (N := 92_800)) :=
  Lifetimes.h28_pruned10_bits100
/-- Pruned key, kept subtree of height 8: 24,810 signatures at 100 bits. -/
theorem h28_pruned8_100 : Secure100 (.pruned (h := 28) (b := 8) (k := 24) (a := 10) (N := 24_810)) :=
  Lifetimes.h28_pruned8_bits100
/-- Layered key, 10 + 9 + 9: 13,140,000,000 signatures at 100 bits. -/
theorem h28_layered_100 : Secure100 (.layered (h := 28) (d := 3) (ℓ := 9) (k := 24) (a := 10) (N := 13_140_000_000)) :=
  Lifetimes.h28_layered_bits100

/-- The 39 configurations at 100 bits. -/
def configurations100 : List Params := [
  .pruned 20 20 24 10 51_330_000, .pruned 20 14 24 10 987_800, .pruned 20 13 24 10 511_100,
  .pruned 20 12 24 10 264_400, .pruned 20 10 24 10 70_800, .pruned 20 8 24 10 18_940,
  .pruned 22 22 24 10 205_300_000, .pruned 22 20 24 10 55_040_000, .pruned 22 14 24 10 1_057_000,
  .pruned 22 13 24 10 547_400, .pruned 22 12 24 10 283_200, .pruned 22 10 24 10 75_780,
  .pruned 22 8 24 10 20_270, .pruned 24 24 24 10 821_300_000, .pruned 24 20 24 10 59_000_000,
  .pruned 24 14 24 10 1_132_000, .pruned 24 13 24 10 586_000, .pruned 24 12 24 10 303_100,
  .pruned 24 10 24 10 81_090, .pruned 24 8 24 10 21_690, .layered 24 3 7 24 10 821_300_000,
  .layered 24 3 7 23 9 296_100_000, .layered 24 3 7 19 9 126_800_000, .pruned 26 26 24 10 3_285_000_000,
  .pruned 26 20 24 10 63_210_000, .pruned 26 14 24 10 1_212_000, .pruned 26 13 24 10 627_100,
  .pruned 26 12 24 10 324_300, .pruned 26 10 24 10 86_760, .pruned 26 8 24 10 23_200,
  .layered 26 3 8 24 10 3_285_000_000, .pruned 28 28 24 10 13_140_000_000, .pruned 28 20 24 10 67_710_000,
  .pruned 28 14 24 10 1_297_000, .pruned 28 13 24 10 671_000, .pruned 28 12 24 10 347_000,
  .pruned 28 10 24 10 92_800, .pruned 28 8 24 10 24_810, .layered 28 3 9 24 10 13_140_000_000]

/-- **Main theorem at 100 bits**: every configuration has 100 bits of SUF-CMA security. -/
theorem requestedSecurity100 : ∀ P ∈ configurations100, Secure100 P := by
  simp only [configurations100, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨h20_full_100, h20_pruned14_100, h20_pruned13_100, h20_pruned12_100, h20_pruned10_100,
    h20_pruned8_100, h22_full_100, h22_pruned20_100, h22_pruned14_100, h22_pruned13_100, h22_pruned12_100,
    h22_pruned10_100, h22_pruned8_100, h24_full_100, h24_pruned20_100, h24_pruned14_100, h24_pruned13_100,
    h24_pruned12_100, h24_pruned10_100, h24_pruned8_100, h24_layered_100, h24_layered_k23_100,
    h24_layered_k19_100, h26_full_100, h26_pruned20_100, h26_pruned14_100, h26_pruned13_100,
    h26_pruned12_100, h26_pruned10_100, h26_pruned8_100, h26_layered_100, h28_full_100, h28_pruned20_100,
    h28_pruned14_100, h28_pruned13_100, h28_pruned12_100, h28_pruned10_100, h28_pruned8_100, h28_layered_100⟩

/-! # The compact parameter set, 100 bits

The small route alone, as for the signer-friendly parameters. 18 of the 20 limits are at least 99.95%
of the cover attack at 100 bits; the two keys of height 28 with 16 trees that keep a subtree
(`compact_h28_pruned20_k16_100`, `compact_h28_pruned12_k16_100`) are at 79.9% and 57.8% of it. -/

/-! ## Compact, h = 22, 100 bits -/

/-- Full key, 13 FORS trees of height 13: 144,000,000 signatures. -/
theorem compact_h22_full_k13_100 : Secure100 (.compactPruned (h := 22) (b := 22) (k := 13) (a := 13) (N := 144_000_000)) :=
  LifetimesCompact.h22_full_k13_bits100
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 40,650,000 signatures. -/
theorem compact_h22_pruned20_k13_100 : Secure100 (.compactPruned (h := 22) (b := 20) (k := 13) (a := 13) (N := 40_650_000)) :=
  LifetimesCompact.h22_pruned20_k13_bits100
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 254,700 signatures. -/
theorem compact_h22_pruned12_k13_100 : Secure100 (.compactPruned (h := 22) (b := 12) (k := 13) (a := 13) (N := 254_700)) :=
  LifetimesCompact.h22_pruned12_k13_bits100

/-! ## Compact, h = 24, 100 bits -/

/-- Full key, 13 FORS trees of height 13: 576,200,000 signatures. -/
theorem compact_h24_full_k13_100 : Secure100 (.compactPruned (h := 24) (b := 24) (k := 13) (a := 13) (N := 576_200_000)) :=
  LifetimesCompact.h24_full_k13_bits100
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 45,830,000 signatures. -/
theorem compact_h24_pruned20_k13_100 : Secure100 (.compactPruned (h := 24) (b := 20) (k := 13) (a := 13) (N := 45_830_000)) :=
  LifetimesCompact.h24_pruned20_k13_bits100
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 286,000 signatures. -/
theorem compact_h24_pruned12_k13_100 : Secure100 (.compactPruned (h := 24) (b := 12) (k := 13) (a := 13) (N := 286_000)) :=
  LifetimesCompact.h24_pruned12_k13_bits100

/-! ## Compact, h = 26 (layered: 10 + 8 + 8), 100 bits -/

/-- Full key, 13 FORS trees of height 13: 2,305,000,000 signatures. -/
theorem compact_h26_full_k13_100 : Secure100 (.compactPruned (h := 26) (b := 26) (k := 13) (a := 13) (N := 2_305_000_000)) :=
  LifetimesCompact.h26_full_k13_bits100
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 51,600,000 signatures. -/
theorem compact_h26_pruned20_k13_100 : Secure100 (.compactPruned (h := 26) (b := 20) (k := 13) (a := 13) (N := 51_600_000)) :=
  LifetimesCompact.h26_pruned20_k13_bits100
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 320,800 signatures. -/
theorem compact_h26_pruned12_k13_100 : Secure100 (.compactPruned (h := 26) (b := 12) (k := 13) (a := 13) (N := 320_800)) :=
  LifetimesCompact.h26_pruned12_k13_bits100
/-- Layered key (10 + 8 + 8), 13 FORS trees of height 11: 389,100,000 signatures. -/
theorem compact_h26_layered_k13_100 : Secure100 (.compactLayered (h := 26) (d := 3) (ℓ := 8) (k := 13) (a := 11) (N := 389_100_000)) :=
  LifetimesCompact.h26_layered_k13_bits100

/-! ## Compact, h = 28 (layered: 12 + 8 + 8), 100 bits -/

/-- Full key, 13 FORS trees of height 13: 9,220,000,000 signatures. -/
theorem compact_h28_full_k13_100 : Secure100 (.compactPruned (h := 28) (b := 28) (k := 13) (a := 13) (N := 9_220_000_000)) :=
  LifetimesCompact.h28_full_k13_bits100
/-- Pruned key, kept subtree of height 20, 13 FORS trees of height 13: 58,040,000 signatures. -/
theorem compact_h28_pruned20_k13_100 : Secure100 (.compactPruned (h := 28) (b := 20) (k := 13) (a := 13) (N := 58_040_000)) :=
  LifetimesCompact.h28_pruned20_k13_bits100
/-- Pruned key, kept subtree of height 12, 13 FORS trees of height 13: 359,600 signatures. -/
theorem compact_h28_pruned12_k13_100 : Secure100 (.compactPruned (h := 28) (b := 12) (k := 13) (a := 13) (N := 359_600)) :=
  LifetimesCompact.h28_pruned12_k13_bits100
/-- Full key, 16 FORS trees of height 13: 27,180,000,000 signatures. -/
theorem compact_h28_full_k16_100 : Secure100 (.compactPruned (h := 28) (b := 28) (k := 16) (a := 13) (N := 27_180_000_000)) :=
  LifetimesCompact.h28_full_k16_bits100
/-- Pruned key, kept subtree of height 20, 16 FORS trees of height 13: 122,700,000 signatures. -/
theorem compact_h28_pruned20_k16_100 : Secure100 (.compactPruned (h := 28) (b := 20) (k := 16) (a := 13) (N := 122_700_000)) :=
  LifetimesCompact.h28_pruned20_k16_bits100
/-- Pruned key, kept subtree of height 12, 16 FORS trees of height 13: 499,400 signatures. -/
theorem compact_h28_pruned12_k16_100 : Secure100 (.compactPruned (h := 28) (b := 12) (k := 16) (a := 13) (N := 499_400)) :=
  LifetimesCompact.h28_pruned12_k16_bits100
/-- Layered key (12 + 8 + 8), 13 FORS trees of height 11: 1,556,000,000 signatures. -/
theorem compact_h28_layered_k13_100 : Secure100 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 13) (a := 11) (N := 1_556_000_000)) :=
  LifetimesCompact.h28_layered_k13_bits100
/-- Layered key (12 + 8 + 8), 15 FORS trees of height 11: 3,956,000,000 signatures. -/
theorem compact_h28_layered_k15_100 : Secure100 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 15) (a := 11) (N := 3_956_000_000)) :=
  LifetimesCompact.h28_layered_k15_bits100
/-- Layered key (12 + 8 + 8), 17 FORS trees of height 11: 7,589,000,000 signatures. -/
theorem compact_h28_layered_k17_100 : Secure100 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 17) (a := 11) (N := 7_589_000_000)) :=
  LifetimesCompact.h28_layered_k17_bits100
/-- Layered key (12 + 8 + 8), 21 FORS trees of height 11: 18,250,000,000 signatures. -/
theorem compact_h28_layered_k21_100 : Secure100 (.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 21) (a := 11) (N := 18_250_000_000)) :=
  LifetimesCompact.h28_layered_k21_bits100

/-- The 20 configurations of the compact parameter set, at their limits at 100 bits. -/
def compactConfigurations100 : List Params := [
  .compactPruned 22 22 13 13 144_000_000, .compactPruned 22 20 13 13 40_650_000,
  .compactPruned 22 12 13 13 254_700, .compactPruned 24 24 13 13 576_200_000,
  .compactPruned 24 20 13 13 45_830_000, .compactPruned 24 12 13 13 286_000,
  .compactPruned 26 26 13 13 2_305_000_000, .compactPruned 26 20 13 13 51_600_000,
  .compactPruned 26 12 13 13 320_800, .compactLayered 26 3 8 13 11 389_100_000,
  .compactPruned 28 28 13 13 9_220_000_000, .compactPruned 28 20 13 13 58_040_000,
  .compactPruned 28 12 13 13 359_600, .compactPruned 28 28 16 13 27_180_000_000,
  .compactPruned 28 20 16 13 122_700_000, .compactPruned 28 12 16 13 499_400,
  .compactLayered 28 3 8 13 11 1_556_000_000, .compactLayered 28 3 8 15 11 3_956_000_000,
  .compactLayered 28 3 8 17 11 7_589_000_000, .compactLayered 28 3 8 21 11 18_250_000_000]

/-- **100-bit security of every compact configuration.** -/
theorem requestedSecurityCompact100 : ∀ P ∈ compactConfigurations100, Secure100 P := by
  simp only [compactConfigurations100, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨compact_h22_full_k13_100, compact_h22_pruned20_k13_100, compact_h22_pruned12_k13_100,
    compact_h24_full_k13_100, compact_h24_pruned20_k13_100, compact_h24_pruned12_k13_100,
    compact_h26_full_k13_100, compact_h26_pruned20_k13_100, compact_h26_pruned12_k13_100,
    compact_h26_layered_k13_100, compact_h28_full_k13_100, compact_h28_pruned20_k13_100,
    compact_h28_pruned12_k13_100, compact_h28_full_k16_100, compact_h28_pruned20_k16_100,
    compact_h28_pruned12_k16_100, compact_h28_layered_k13_100, compact_h28_layered_k15_100,
    compact_h28_layered_k17_100, compact_h28_layered_k21_100⟩

end FORS
