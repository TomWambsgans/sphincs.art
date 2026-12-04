import FORS.Lifetimes
import FORS.Lifetimes100
import FORS.LifetimesCompact
import FORS.LifetimesCompact100
import FORS.Lifetimes159
import FORS.Lifetimes159_127
import FORS.LifetimesCompact159
import FORS.LifetimesCompact159_127
import FORS.Lifetimes191
import FORS.Lifetimes191_159
import FORS.LifetimesCompact191
import FORS.LifetimesCompact191_159

/-!
# leanSPHINCS: every security theorem

This file states every security theorem of the library: one theorem per configuration (hash size,
parameter set, height, shape, kept subtree and FORS) and per target, 274 in all, at three levels. A
level is a hash size of `n` bytes and its target of `8 n - 1` bits; each level also has a second,
lower target, at which the same keys have larger limits.

* **127 bits** (16 bytes), the first part of the file. At 127 bits there are 39 theorems for the
  signer-friendly parameters, collected by `requestedSecurity`, and 20 for the compact parameters,
  collected by `requestedSecurityCompact`; at 100 bits, at larger limits, as many again
  (`requestedSecurity100`, `requestedSecurityCompact100`): 118.
* **159 bits** (20 bytes). At 159 bits, 19 theorems for the signer-friendly parameters
  (`requestedSecurity159`) and 20 for the compact ones (`requestedSecurity159Compact`); at 127 bits,
  at larger limits, as many again (`requestedSecurity159_127`, `requestedSecurity159Compact_127`): 78.
* **191 bits** (24 bytes). At 191 bits, 19 and 20 theorems (`requestedSecurity191`,
  `requestedSecurity191Compact`); at 159 bits, at larger limits, as many again
  (`requestedSecurity191_159`, `requestedSecurity191Compact_159`): 78.

The proofs live elsewhere (`Lifetimes.lean`, `Lifetimes100.lean`, `LifetimesCompact.lean`,
`LifetimesCompact100.lean`, and for the two other levels `Lifetimes159.lean`, `Lifetimes159_127.lean`,
`LifetimesCompact159.lean`, `LifetimesCompact159_127.lean` and the same four with `191`, `191_159`,
from the certificates of `Certificates/`); here each one is a single reference, so a statement below
that is not exactly the one proved does not typecheck.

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
`Secure100`, `Secure159` and `Secure191` are the same claim with `2^100`, `2^159` and `2^191`, and
read the same way.

**The parameters** (`Scheme.lean`) of the signer-friendly set at 127 bits; the compact set and the
two other levels are described at their sections below. Every key has an index of `h` bits,
`h ∈ {20, 22, 24, 26, 28}`,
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

**The constructors name the hash size and the WOTS+C code** (`Params.hashBytes`, `Params.code`), with
the same arguments at every size:
* `.pruned`, `.layered`: 16 bytes, 64 chains of length 4, target sum 128; `.compactPruned`,
  `.compactLayered`: 16 bytes, 32 chains of length 16, target sum 301;
* `.pruned20`, `.layered20`: 20 bytes, 80 chains of length 4, target sum 156; `.compactPruned20`,
  `.compactLayered20`: 20 bytes, 40 chains of length 16, target sum 367;
* `.pruned24`, `.layered24`: 24 bytes, 96 chains of length 4, target sum 183; `.compactPruned24`,
  `.compactLayered24`: 24 bytes, 48 chains of length 16, target sum 432.

A layered key of `d` layers has `d - 1` lower layers of height `ℓ` and a top layer of height
`h - (d - 1) ℓ`: `d := 3` everywhere but in the keys 10 + 6 + 6 + 6 of the two other levels
(`d := 4`, `ℓ := 6`).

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

/-! # The level of 159 bits

Hash values of 20 bytes: every node, secret and randomizer and the public parameter have 20 bytes, and
a digest has 160 bits. `Secure159 P` bounds the forgery probability by `q / 2^159`. The signer-friendly
parameters (`.pruned20`, `.layered20`) have WOTS+C of 80 chains of length 4 and target sum 156, the
compact ones (`.compactPruned20`, `.compactLayered20`) 40 chains of length 16 and target sum 367. One
derivation gives one secret, where it gives two at 16 bytes, so key generation makes 322 hash calls
per leaf of its top tree, or 642 for the compact code (`Prefix.leafCost`).

Per lifetime `2^24`, …, `2^32` there is a theorem for the full pruned key, for its kept subtrees of
height 20 and 12 (when lower than the tree) and for the layered key: 19 signer-friendly configurations
and 20 compact ones at 159 bits (two routes, `ForsPotential.det_bitsFHD`), then the same 39 keys at 127
bits, at larger limits (the small route alone, `ForsPotential.det_bitsSD`). -/

/-- **The claim at 159 bits**, for the scheme with parameters `P`: every adversary whose runs of the SUF-CMA game
make at most `q ≥ 1` hash queries in total forges with probability at most `q / 2^159`. -/
def Secure159 (P : Params) : Prop :=
  letI := P
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ 159 : ℕ) : ℝ≥0∞)

/-- `Secure159` is the target `SecurityBits P 159` of `Statement.lean`, spelled out. -/
theorem secure159_iff (P : Params) : Secure159 P ↔ SecurityBits P 159 := Iff.rfl

/-! # 159 bits, the signer-friendly parameter set

A pruned key of height `h = log2(lifetime) - 4` with 32 FORS trees of height 10, keeping a subtree of
height 12 or 20 or all of it, and the layered key of each lifetime: 10 + 7 + 7 with 26 and 30 trees of
height 9 (`2^24`, `2^26`), 10 + 6 + 6 + 6 with 22 trees of height 10 and with 21 of height 11 (`2^28`,
`2^30`), 12 + 8 + 8 with 32 trees of height 10 (`2^32`). The limits are 74.1% to 96.7% of the cover
attack at 159 bits (README.md has the tables). 19 configurations, then `requestedSecurity159`. -/

/-! ## 159 bits, signer-friendly, h = 20 -/

/-- Full key, 32 FORS trees of height 10: 20,580,000 signatures. -/
theorem l159_h20_full_k32 : Secure159 (.pruned20 (h := 20) (b := 20) (k := 32) (a := 10) (N := 20_580_000)) :=
  Lifetimes159.h20_full_k32_bits
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 96,830 signatures. -/
theorem l159_h20_pruned12_k32 : Secure159 (.pruned20 (h := 20) (b := 12) (k := 32) (a := 10) (N := 96_830)) :=
  Lifetimes159.h20_pruned12_k32_bits

/-! ## 159 bits, signer-friendly, h = 22 -/

/-- Full key, 32 FORS trees of height 10: 83,930,000 signatures. -/
theorem l159_h22_full_k32 : Secure159 (.pruned20 (h := 22) (b := 22) (k := 32) (a := 10) (N := 83_930_000)) :=
  Lifetimes159.h22_full_k32_bits
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 21,990,000 signatures. -/
theorem l159_h22_pruned20_k32 : Secure159 (.pruned20 (h := 22) (b := 20) (k := 32) (a := 10) (N := 21_990_000)) :=
  Lifetimes159.h22_pruned20_k32_bits
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 103,200 signatures. -/
theorem l159_h22_pruned12_k32 : Secure159 (.pruned20 (h := 22) (b := 12) (k := 32) (a := 10) (N := 103_200)) :=
  Lifetimes159.h22_pruned12_k32_bits

/-! ## 159 bits, signer-friendly, h = 24 (layered: 10 + 7 + 7) -/

/-- Full key, 32 FORS trees of height 10: 342,500,000 signatures. -/
theorem l159_h24_full_k32 : Secure159 (.pruned20 (h := 24) (b := 24) (k := 32) (a := 10) (N := 342_500_000)) :=
  Lifetimes159.h24_full_k32_bits
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 23,470,000 signatures. -/
theorem l159_h24_pruned20_k32 : Secure159 (.pruned20 (h := 24) (b := 20) (k := 32) (a := 10) (N := 23_470_000)) :=
  Lifetimes159.h24_pruned20_k32_bits
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 110,000 signatures. -/
theorem l159_h24_pruned12_k32 : Secure159 (.pruned20 (h := 24) (b := 12) (k := 32) (a := 10) (N := 110_000)) :=
  Lifetimes159.h24_pruned12_k32_bits
/-- Layered key (10 + 7 + 7), 26 FORS trees of height 9: 23,720,000 signatures. -/
theorem l159_h24_layered_k26 : Secure159 (.layered20 (h := 24) (d := 3) (ℓ := 7) (k := 26) (a := 9) (N := 23_720_000)) :=
  Lifetimes159.h24_layered_k26_bits
/-- Layered key (10 + 7 + 7), 30 FORS trees of height 9: 71,220,000 signatures. -/
theorem l159_h24_layered_k30 : Secure159 (.layered20 (h := 24) (d := 3) (ℓ := 7) (k := 30) (a := 9) (N := 71_220_000)) :=
  Lifetimes159.h24_layered_k30_bits

/-! ## 159 bits, signer-friendly, h = 26 -/

/-- Full key, 32 FORS trees of height 10: 1,397,000,000 signatures. -/
theorem l159_h26_full_k32 : Secure159 (.pruned20 (h := 26) (b := 26) (k := 32) (a := 10) (N := 1_397_000_000)) :=
  Lifetimes159.h26_full_k32_bits
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 25,110,000 signatures. -/
theorem l159_h26_pruned20_k32 : Secure159 (.pruned20 (h := 26) (b := 20) (k := 32) (a := 10) (N := 25_110_000)) :=
  Lifetimes159.h26_pruned20_k32_bits
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 117,100 signatures. -/
theorem l159_h26_pruned12_k32 : Secure159 (.pruned20 (h := 26) (b := 12) (k := 32) (a := 10) (N := 117_100)) :=
  Lifetimes159.h26_pruned12_k32_bits

/-! ## 159 bits, signer-friendly, h = 28 (layered: 10 + 6 + 6 + 6 and 12 + 8 + 8) -/

/-- Full key, 32 FORS trees of height 10: 5,696,000,000 signatures. -/
theorem l159_h28_full_k32 : Secure159 (.pruned20 (h := 28) (b := 28) (k := 32) (a := 10) (N := 5_696_000_000)) :=
  Lifetimes159.h28_full_k32_bits
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 26,760,000 signatures. -/
theorem l159_h28_pruned20_k32 : Secure159 (.pruned20 (h := 28) (b := 20) (k := 32) (a := 10) (N := 26_760_000)) :=
  Lifetimes159.h28_pruned20_k32_bits
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 124,500 signatures. -/
theorem l159_h28_pruned12_k32 : Secure159 (.pruned20 (h := 28) (b := 12) (k := 32) (a := 10) (N := 124_500)) :=
  Lifetimes159.h28_pruned12_k32_bits
/-- Layered key (10 + 6 + 6 + 6), 21 FORS trees of height 11: 1,253,000,000 signatures. -/
theorem l159_h28_layered_k21 : Secure159 (.layered20 (h := 28) (d := 4) (ℓ := 6) (k := 21) (a := 11) (N := 1_253_000_000)) :=
  Lifetimes159.h28_layered_k21_bits
/-- Layered key (10 + 6 + 6 + 6), 22 FORS trees of height 10: 443,700,000 signatures. -/
theorem l159_h28_layered_k22 : Secure159 (.layered20 (h := 28) (d := 4) (ℓ := 6) (k := 22) (a := 10) (N := 443_700_000)) :=
  Lifetimes159.h28_layered_k22_bits
/-- Layered key (12 + 8 + 8), 32 FORS trees of height 10: 5,696,000,000 signatures. -/
theorem l159_h28_layered_k32 : Secure159 (.layered20 (h := 28) (d := 3) (ℓ := 8) (k := 32) (a := 10) (N := 5_696_000_000)) :=
  Lifetimes159.h28_layered_k32_bits

/-- The 19 configurations of the signer-friendly parameter set of the level of 159 bits. -/
def configurations159 : List Params := [
  .pruned20 20 20 32 10 20_580_000, .pruned20 20 12 32 10 96_830, .pruned20 22 22 32 10 83_930_000,
  .pruned20 22 20 32 10 21_990_000, .pruned20 22 12 32 10 103_200, .pruned20 24 24 32 10 342_500_000,
  .pruned20 24 20 32 10 23_470_000, .pruned20 24 12 32 10 110_000, .layered20 24 3 7 26 9 23_720_000,
  .layered20 24 3 7 30 9 71_220_000, .pruned20 26 26 32 10 1_397_000_000, .pruned20 26 20 32 10 25_110_000,
  .pruned20 26 12 32 10 117_100, .pruned20 28 28 32 10 5_696_000_000, .pruned20 28 20 32 10 26_760_000,
  .pruned20 28 12 32 10 124_500, .layered20 28 4 6 21 11 1_253_000_000, .layered20 28 4 6 22 10 443_700_000,
  .layered20 28 3 8 32 10 5_696_000_000]

/-- **159-bit security of every signer-friendly configuration of the level of 159 bits.** -/
theorem requestedSecurity159 : ∀ P ∈ configurations159, Secure159 P := by
  simp only [configurations159, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l159_h20_full_k32, l159_h20_pruned12_k32, l159_h22_full_k32, l159_h22_pruned20_k32, l159_h22_pruned12_k32,
    l159_h24_full_k32, l159_h24_pruned20_k32, l159_h24_pruned12_k32, l159_h24_layered_k26,
    l159_h24_layered_k30, l159_h26_full_k32, l159_h26_pruned20_k32, l159_h26_pruned12_k32, l159_h28_full_k32,
    l159_h28_pruned20_k32, l159_h28_pruned12_k32, l159_h28_layered_k21, l159_h28_layered_k22,
    l159_h28_layered_k32⟩

/-! # 159 bits, the compact parameter set

A pruned key of height `h = log2(lifetime) - 2`, at most 28, with 19 FORS trees of height 12 (22 at
the lifetime `2^32`), keeping a subtree of height 12 or 20 or all of it, and the layered key of each
lifetime: 12 + 7 + 7 with 17, 19, 21 and 26 trees of height 11 (`2^24` to `2^30`), 10 + 6 + 6 + 6 with
26 trees of height 11 (`2^32`). The limits are 70.7% to 98.5% of the cover attack at 159 bits.
20 configurations, then `requestedSecurity159Compact`. -/

/-! ## 159 bits, compact, h = 22 -/

/-- Full key, 19 FORS trees of height 12: 25,230,000 signatures. -/
theorem l159_compact_h22_full_k19 : Secure159 (.compactPruned20 (h := 22) (b := 22) (k := 19) (a := 12) (N := 25_230_000)) :=
  LifetimesCompact159.h22_full_k19_bits
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 6,883,000 signatures. -/
theorem l159_compact_h22_pruned20_k19 : Secure159 (.compactPruned20 (h := 22) (b := 20) (k := 19) (a := 12) (N := 6_883_000)) :=
  LifetimesCompact159.h22_pruned20_k19_bits
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 37,520 signatures. -/
theorem l159_compact_h22_pruned12_k19 : Secure159 (.compactPruned20 (h := 22) (b := 12) (k := 19) (a := 12) (N := 37_520)) :=
  LifetimesCompact159.h22_pruned12_k19_bits

/-! ## 159 bits, compact, h = 24 -/

/-- Full key, 19 FORS trees of height 12: 104,800,000 signatures. -/
theorem l159_compact_h24_full_k19 : Secure159 (.compactPruned20 (h := 24) (b := 24) (k := 19) (a := 12) (N := 104_800_000)) :=
  LifetimesCompact159.h24_full_k19_bits
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 7,834,000 signatures. -/
theorem l159_compact_h24_pruned20_k19 : Secure159 (.compactPruned20 (h := 24) (b := 20) (k := 19) (a := 12) (N := 7_834_000)) :=
  LifetimesCompact159.h24_pruned20_k19_bits
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 42,200 signatures. -/
theorem l159_compact_h24_pruned12_k19 : Secure159 (.compactPruned20 (h := 24) (b := 12) (k := 19) (a := 12) (N := 42_200)) :=
  LifetimesCompact159.h24_pruned12_k19_bits

/-! ## 159 bits, compact, h = 26 (layered: 12 + 7 + 7) -/

/-- Full key, 19 FORS trees of height 12: 429,800,000 signatures. -/
theorem l159_compact_h26_full_k19 : Secure159 (.compactPruned20 (h := 26) (b := 26) (k := 19) (a := 12) (N := 429_800_000)) :=
  LifetimesCompact159.h26_full_k19_bits
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 8,874,000 signatures. -/
theorem l159_compact_h26_pruned20_k19 : Secure159 (.compactPruned20 (h := 26) (b := 20) (k := 19) (a := 12) (N := 8_874_000)) :=
  LifetimesCompact159.h26_pruned20_k19_bits
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 47,450 signatures. -/
theorem l159_compact_h26_pruned12_k19 : Secure159 (.compactPruned20 (h := 26) (b := 12) (k := 19) (a := 12) (N := 47_450)) :=
  LifetimesCompact159.h26_pruned12_k19_bits
/-- Layered key (12 + 7 + 7), 17 FORS trees of height 11: 19,890,000 signatures. -/
theorem l159_compact_h26_layered_k17 : Secure159 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 17) (a := 11) (N := 19_890_000)) :=
  LifetimesCompact159.h26_layered_k17_bits
/-- Layered key (12 + 7 + 7), 19 FORS trees of height 11: 106,700,000 signatures. -/
theorem l159_compact_h26_layered_k19 : Secure159 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 19) (a := 11) (N := 106_700_000)) :=
  LifetimesCompact159.h26_layered_k19_bits
/-- Layered key (12 + 7 + 7), 21 FORS trees of height 11: 303,900,000 signatures. -/
theorem l159_compact_h26_layered_k21 : Secure159 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 21) (a := 11) (N := 303_900_000)) :=
  LifetimesCompact159.h26_layered_k21_bits
/-- Layered key (12 + 7 + 7), 26 FORS trees of height 11: 1,333,000,000 signatures. -/
theorem l159_compact_h26_layered_k26 : Secure159 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 26) (a := 11) (N := 1_333_000_000)) :=
  LifetimesCompact159.h26_layered_k26_bits

/-! ## 159 bits, compact, h = 28 (layered: 10 + 6 + 6 + 6) -/

/-- Full key, 19 FORS trees of height 12: 1,722,000,000 signatures. -/
theorem l159_compact_h28_full_k19 : Secure159 (.compactPruned20 (h := 28) (b := 28) (k := 19) (a := 12) (N := 1_722_000_000)) :=
  LifetimesCompact159.h28_full_k19_bits
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 10,010,000 signatures. -/
theorem l159_compact_h28_pruned20_k19 : Secure159 (.compactPruned20 (h := 28) (b := 20) (k := 19) (a := 12) (N := 10_010_000)) :=
  LifetimesCompact159.h28_pruned20_k19_bits
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 53,180 signatures. -/
theorem l159_compact_h28_pruned12_k19 : Secure159 (.compactPruned20 (h := 28) (b := 12) (k := 19) (a := 12) (N := 53_180)) :=
  LifetimesCompact159.h28_pruned12_k19_bits
/-- Full key, 22 FORS trees of height 12: 5,096,000,000 signatures. -/
theorem l159_compact_h28_full_k22 : Secure159 (.compactPruned20 (h := 28) (b := 28) (k := 22) (a := 12) (N := 5_096_000_000)) :=
  LifetimesCompact159.h28_full_k22_bits
/-- Pruned key, kept subtree of height 20, 22 FORS trees of height 12: 27,270,000 signatures. -/
theorem l159_compact_h28_pruned20_k22 : Secure159 (.compactPruned20 (h := 28) (b := 20) (k := 22) (a := 12) (N := 27_270_000)) :=
  LifetimesCompact159.h28_pruned20_k22_bits
/-- Pruned key, kept subtree of height 12, 22 FORS trees of height 12: 136,600 signatures. -/
theorem l159_compact_h28_pruned12_k22 : Secure159 (.compactPruned20 (h := 28) (b := 12) (k := 22) (a := 12) (N := 136_600)) :=
  LifetimesCompact159.h28_pruned12_k22_bits
/-- Layered key (10 + 6 + 6 + 6), 26 FORS trees of height 11: 5,376,000,000 signatures. -/
theorem l159_compact_h28_layered_k26 : Secure159 (.compactLayered20 (h := 28) (d := 4) (ℓ := 6) (k := 26) (a := 11) (N := 5_376_000_000)) :=
  LifetimesCompact159.h28_layered_k26_bits

/-- The 20 configurations of the compact parameter set of the level of 159 bits. -/
def configurations159Compact : List Params := [
  .compactPruned20 22 22 19 12 25_230_000, .compactPruned20 22 20 19 12 6_883_000,
  .compactPruned20 22 12 19 12 37_520, .compactPruned20 24 24 19 12 104_800_000,
  .compactPruned20 24 20 19 12 7_834_000, .compactPruned20 24 12 19 12 42_200,
  .compactPruned20 26 26 19 12 429_800_000, .compactPruned20 26 20 19 12 8_874_000,
  .compactPruned20 26 12 19 12 47_450, .compactLayered20 26 3 7 17 11 19_890_000,
  .compactLayered20 26 3 7 19 11 106_700_000, .compactLayered20 26 3 7 21 11 303_900_000,
  .compactLayered20 26 3 7 26 11 1_333_000_000, .compactPruned20 28 28 19 12 1_722_000_000,
  .compactPruned20 28 20 19 12 10_010_000, .compactPruned20 28 12 19 12 53_180,
  .compactPruned20 28 28 22 12 5_096_000_000, .compactPruned20 28 20 22 12 27_270_000,
  .compactPruned20 28 12 22 12 136_600, .compactLayered20 28 4 6 26 11 5_376_000_000]

/-- **159-bit security of every compact configuration of the level of 159 bits.** -/
theorem requestedSecurity159Compact : ∀ P ∈ configurations159Compact, Secure159 P := by
  simp only [configurations159Compact, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l159_compact_h22_full_k19, l159_compact_h22_pruned20_k19, l159_compact_h22_pruned12_k19,
    l159_compact_h24_full_k19, l159_compact_h24_pruned20_k19, l159_compact_h24_pruned12_k19,
    l159_compact_h26_full_k19, l159_compact_h26_pruned20_k19, l159_compact_h26_pruned12_k19,
    l159_compact_h26_layered_k17, l159_compact_h26_layered_k19, l159_compact_h26_layered_k21,
    l159_compact_h26_layered_k26, l159_compact_h28_full_k19, l159_compact_h28_pruned20_k19,
    l159_compact_h28_pruned12_k19, l159_compact_h28_full_k22, l159_compact_h28_pruned20_k22,
    l159_compact_h28_pruned12_k22, l159_compact_h28_layered_k26⟩

/-! # 159 bits, the signer-friendly parameter set, at 127 bits

The same 19 keys at the target of the level below: `Secure127`, the claim of the first part of this
file, for keys with hash values of 20 bytes. A target of 127 bits constrains only the budgets
`q < 2^127`, which the small route alone covers (`ForsPotential.det_bitsSD`,
`Certificates/ClosingBits.lean`), so the limits, 2.6 to 7.0 times those at 159 bits, are within 0.1% of
the cover attack at 127 bits. Then `requestedSecurity159_127`. -/

/-! ## 159 bits, signer-friendly, h = 20, at 127 bits -/

/-- Full key, 32 FORS trees of height 10: 57,490,000 signatures at 127 bits. -/
theorem l159_h20_full_k32_127 : Secure127 (.pruned20 (h := 20) (b := 20) (k := 32) (a := 10) (N := 57_490_000)) :=
  Lifetimes159.h20_full_k32_bits127
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 278,100 signatures at 127 bits. -/
theorem l159_h20_pruned12_k32_127 : Secure127 (.pruned20 (h := 20) (b := 12) (k := 32) (a := 10) (N := 278_100)) :=
  Lifetimes159.h20_pruned12_k32_bits127

/-! ## 159 bits, signer-friendly, h = 22, at 127 bits -/

/-- Full key, 32 FORS trees of height 10: 229,900,000 signatures at 127 bits. -/
theorem l159_h22_full_k32_127 : Secure127 (.pruned20 (h := 22) (b := 22) (k := 32) (a := 10) (N := 229_900_000)) :=
  Lifetimes159.h22_full_k32_bits127
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 60,670,000 signatures at 127 bits. -/
theorem l159_h22_pruned20_k32_127 : Secure127 (.pruned20 (h := 22) (b := 20) (k := 32) (a := 10) (N := 60_670_000)) :=
  Lifetimes159.h22_pruned20_k32_bits127
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 293,200 signatures at 127 bits. -/
theorem l159_h22_pruned12_k32_127 : Secure127 (.pruned20 (h := 22) (b := 12) (k := 32) (a := 10) (N := 293_200)) :=
  Lifetimes159.h22_pruned12_k32_bits127

/-! ## 159 bits, signer-friendly, h = 24 (layered: 10 + 7 + 7), at 127 bits -/

/-- Full key, 32 FORS trees of height 10: 919,800,000 signatures at 127 bits. -/
theorem l159_h24_full_k32_127 : Secure127 (.pruned20 (h := 24) (b := 24) (k := 32) (a := 10) (N := 919_800_000)) :=
  Lifetimes159.h24_full_k32_bits127
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 64,010,000 signatures at 127 bits. -/
theorem l159_h24_pruned20_k32_127 : Secure127 (.pruned20 (h := 24) (b := 20) (k := 32) (a := 10) (N := 64_010_000)) :=
  Lifetimes159.h24_pruned20_k32_bits127
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 309,000 signatures at 127 bits. -/
theorem l159_h24_pruned12_k32_127 : Secure127 (.pruned20 (h := 24) (b := 12) (k := 32) (a := 10) (N := 309_000)) :=
  Lifetimes159.h24_pruned12_k32_bits127
/-- Layered key (10 + 7 + 7), 26 FORS trees of height 9: 160,500,000 signatures at 127 bits. -/
theorem l159_h24_layered_k26_127 : Secure127 (.layered20 (h := 24) (d := 3) (ℓ := 7) (k := 26) (a := 9) (N := 160_500_000)) :=
  Lifetimes159.h24_layered_k26_bits127
/-- Layered key (10 + 7 + 7), 30 FORS trees of height 9: 298,300,000 signatures at 127 bits. -/
theorem l159_h24_layered_k30_127 : Secure127 (.layered20 (h := 24) (d := 3) (ℓ := 7) (k := 30) (a := 9) (N := 298_300_000)) :=
  Lifetimes159.h24_layered_k30_bits127

/-! ## 159 bits, signer-friendly, h = 26, at 127 bits -/

/-- Full key, 32 FORS trees of height 10: 3,679,000,000 signatures at 127 bits. -/
theorem l159_h26_full_k32_127 : Secure127 (.pruned20 (h := 26) (b := 26) (k := 32) (a := 10) (N := 3_679_000_000)) :=
  Lifetimes159.h26_full_k32_bits127
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 67,520,000 signatures at 127 bits. -/
theorem l159_h26_pruned20_k32_127 : Secure127 (.pruned20 (h := 26) (b := 20) (k := 32) (a := 10) (N := 67_520_000)) :=
  Lifetimes159.h26_pruned20_k32_bits127
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 325,600 signatures at 127 bits. -/
theorem l159_h26_pruned12_k32_127 : Secure127 (.pruned20 (h := 26) (b := 12) (k := 32) (a := 10) (N := 325_600)) :=
  Lifetimes159.h26_pruned12_k32_bits127

/-! ## 159 bits, signer-friendly, h = 28 (layered: 10 + 6 + 6 + 6 and 12 + 8 + 8), at 127 bits -/

/-- Full key, 32 FORS trees of height 10: 14,710,000,000 signatures at 127 bits. -/
theorem l159_h28_full_k32_127 : Secure127 (.pruned20 (h := 28) (b := 28) (k := 32) (a := 10) (N := 14_710_000_000)) :=
  Lifetimes159.h28_full_k32_bits127
/-- Pruned key, kept subtree of height 20, 32 FORS trees of height 10: 71,200,000 signatures at 127 bits. -/
theorem l159_h28_pruned20_k32_127 : Secure127 (.pruned20 (h := 28) (b := 20) (k := 32) (a := 10) (N := 71_200_000)) :=
  Lifetimes159.h28_pruned20_k32_bits127
/-- Pruned key, kept subtree of height 12, 32 FORS trees of height 10: 343,100 signatures at 127 bits. -/
theorem l159_h28_pruned12_k32_127 : Secure127 (.pruned20 (h := 28) (b := 12) (k := 32) (a := 10) (N := 343_100)) :=
  Lifetimes159.h28_pruned12_k32_bits127
/-- Layered key (10 + 6 + 6 + 6), 21 FORS trees of height 11: 6,234,000,000 signatures at 127 bits. -/
theorem l159_h28_layered_k21_127 : Secure127 (.layered20 (h := 28) (d := 4) (ℓ := 6) (k := 21) (a := 11) (N := 6_234_000_000)) :=
  Lifetimes159.h28_layered_k21_bits127
/-- Layered key (10 + 6 + 6 + 6), 22 FORS trees of height 10: 3,100,000,000 signatures at 127 bits. -/
theorem l159_h28_layered_k22_127 : Secure127 (.layered20 (h := 28) (d := 4) (ℓ := 6) (k := 22) (a := 10) (N := 3_100_000_000)) :=
  Lifetimes159.h28_layered_k22_bits127
/-- Layered key (12 + 8 + 8), 32 FORS trees of height 10: 14,710,000,000 signatures at 127 bits. -/
theorem l159_h28_layered_k32_127 : Secure127 (.layered20 (h := 28) (d := 3) (ℓ := 8) (k := 32) (a := 10) (N := 14_710_000_000)) :=
  Lifetimes159.h28_layered_k32_bits127

/-- The 19 configurations of the signer-friendly parameter set of the level of 159 bits, at their limits at 127 bits. -/
def configurations159_127 : List Params := [
  .pruned20 20 20 32 10 57_490_000, .pruned20 20 12 32 10 278_100, .pruned20 22 22 32 10 229_900_000,
  .pruned20 22 20 32 10 60_670_000, .pruned20 22 12 32 10 293_200, .pruned20 24 24 32 10 919_800_000,
  .pruned20 24 20 32 10 64_010_000, .pruned20 24 12 32 10 309_000, .layered20 24 3 7 26 9 160_500_000,
  .layered20 24 3 7 30 9 298_300_000, .pruned20 26 26 32 10 3_679_000_000, .pruned20 26 20 32 10 67_520_000,
  .pruned20 26 12 32 10 325_600, .pruned20 28 28 32 10 14_710_000_000, .pruned20 28 20 32 10 71_200_000,
  .pruned20 28 12 32 10 343_100, .layered20 28 4 6 21 11 6_234_000_000, .layered20 28 4 6 22 10 3_100_000_000,
  .layered20 28 3 8 32 10 14_710_000_000]

/-- **127-bit security of every signer-friendly configuration of the level of 159 bits at its larger limit.** -/
theorem requestedSecurity159_127 : ∀ P ∈ configurations159_127, Secure127 P := by
  simp only [configurations159_127, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l159_h20_full_k32_127, l159_h20_pruned12_k32_127, l159_h22_full_k32_127, l159_h22_pruned20_k32_127,
    l159_h22_pruned12_k32_127, l159_h24_full_k32_127, l159_h24_pruned20_k32_127, l159_h24_pruned12_k32_127,
    l159_h24_layered_k26_127, l159_h24_layered_k30_127, l159_h26_full_k32_127, l159_h26_pruned20_k32_127,
    l159_h26_pruned12_k32_127, l159_h28_full_k32_127, l159_h28_pruned20_k32_127, l159_h28_pruned12_k32_127,
    l159_h28_layered_k21_127, l159_h28_layered_k22_127, l159_h28_layered_k32_127⟩

/-! # 159 bits, the compact parameter set, at 127 bits

The small route alone, as for the signer-friendly parameters. 19 of the 20 limits are within 0.1% of
the cover attack at 127 bits; the key of the lifetime `2^32` that keeps a subtree of height 12
(`l159_compact_h28_pruned12_k22_127`) is at 91.9% of it. Then `requestedSecurity159Compact_127`. -/

/-! ## 159 bits, compact, h = 22, at 127 bits -/

/-- Full key, 19 FORS trees of height 12: 135,800,000 signatures at 127 bits. -/
theorem l159_compact_h22_full_k19_127 : Secure127 (.compactPruned20 (h := 22) (b := 22) (k := 19) (a := 12) (N := 135_800_000)) :=
  LifetimesCompact159.h22_full_k19_bits127
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 37,080,000 signatures at 127 bits. -/
theorem l159_compact_h22_pruned20_k19_127 : Secure127 (.compactPruned20 (h := 22) (b := 20) (k := 19) (a := 12) (N := 37_080_000)) :=
  LifetimesCompact159.h22_pruned20_k19_bits127
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 203,900 signatures at 127 bits. -/
theorem l159_compact_h22_pruned12_k19_127 : Secure127 (.compactPruned20 (h := 22) (b := 12) (k := 19) (a := 12) (N := 203_900)) :=
  LifetimesCompact159.h22_pruned12_k19_bits127

/-! ## 159 bits, compact, h = 24, at 127 bits -/

/-- Full key, 19 FORS trees of height 12: 543,500,000 signatures at 127 bits. -/
theorem l159_compact_h24_full_k19_127 : Secure127 (.compactPruned20 (h := 24) (b := 24) (k := 19) (a := 12) (N := 543_500_000)) :=
  LifetimesCompact159.h24_full_k19_bits127
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 40,440,000 signatures at 127 bits. -/
theorem l159_compact_h24_pruned20_k19_127 : Secure127 (.compactPruned20 (h := 24) (b := 20) (k := 19) (a := 12) (N := 40_440_000)) :=
  LifetimesCompact159.h24_pruned20_k19_bits127
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 221,800 signatures at 127 bits. -/
theorem l159_compact_h24_pruned12_k19_127 : Secure127 (.compactPruned20 (h := 24) (b := 12) (k := 19) (a := 12) (N := 221_800)) :=
  LifetimesCompact159.h24_pruned12_k19_bits127

/-! ## 159 bits, compact, h = 26 (layered: 12 + 7 + 7), at 127 bits -/

/-- Full key, 19 FORS trees of height 12: 2,174,000,000 signatures at 127 bits. -/
theorem l159_compact_h26_full_k19_127 : Secure127 (.compactPruned20 (h := 26) (b := 26) (k := 19) (a := 12) (N := 2_174_000_000)) :=
  LifetimesCompact159.h26_full_k19_bits127
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 44,070,000 signatures at 127 bits. -/
theorem l159_compact_h26_pruned20_k19_127 : Secure127 (.compactPruned20 (h := 26) (b := 20) (k := 19) (a := 12) (N := 44_070_000)) :=
  LifetimesCompact159.h26_pruned20_k19_bits127
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 241,000 signatures at 127 bits. -/
theorem l159_compact_h26_pruned12_k19_127 : Secure127 (.compactPruned20 (h := 26) (b := 12) (k := 19) (a := 12) (N := 241_000)) :=
  LifetimesCompact159.h26_pruned12_k19_bits127
/-- Layered key (12 + 7 + 7), 17 FORS trees of height 11: 423,400,000 signatures at 127 bits. -/
theorem l159_compact_h26_layered_k17_127 : Secure127 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 17) (a := 11) (N := 423_400_000)) :=
  LifetimesCompact159.h26_layered_k17_bits127
/-- Layered key (12 + 7 + 7), 19 FORS trees of height 11: 894,200,000 signatures at 127 bits. -/
theorem l159_compact_h26_layered_k19_127 : Secure127 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 19) (a := 11) (N := 894_200_000)) :=
  LifetimesCompact159.h26_layered_k19_bits127
/-- Layered key (12 + 7 + 7), 21 FORS trees of height 11: 1,558,000,000 signatures at 127 bits. -/
theorem l159_compact_h26_layered_k21_127 : Secure127 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 21) (a := 11) (N := 1_558_000_000)) :=
  LifetimesCompact159.h26_layered_k21_bits127
/-- Layered key (12 + 7 + 7), 26 FORS trees of height 11: 4,008,000,000 signatures at 127 bits. -/
theorem l159_compact_h26_layered_k26_127 : Secure127 (.compactLayered20 (h := 26) (d := 3) (ℓ := 7) (k := 26) (a := 11) (N := 4_008_000_000)) :=
  LifetimesCompact159.h26_layered_k26_bits127

/-! ## 159 bits, compact, h = 28 (layered: 10 + 6 + 6 + 6), at 127 bits -/

/-- Full key, 19 FORS trees of height 12: 8,696,000,000 signatures at 127 bits. -/
theorem l159_compact_h28_full_k19_127 : Secure127 (.compactPruned20 (h := 28) (b := 28) (k := 19) (a := 12) (N := 8_696_000_000)) :=
  LifetimesCompact159.h28_full_k19_bits127
/-- Pruned key, kept subtree of height 20, 19 FORS trees of height 12: 47,990,000 signatures at 127 bits. -/
theorem l159_compact_h28_pruned20_k19_127 : Secure127 (.compactPruned20 (h := 28) (b := 20) (k := 19) (a := 12) (N := 47_990_000)) :=
  LifetimesCompact159.h28_pruned20_k19_bits127
/-- Pruned key, kept subtree of height 12, 19 FORS trees of height 12: 261,700 signatures at 127 bits. -/
theorem l159_compact_h28_pruned12_k19_127 : Secure127 (.compactPruned20 (h := 28) (b := 12) (k := 19) (a := 12) (N := 261_700)) :=
  LifetimesCompact159.h28_pruned12_k19_bits127
/-- Full key, 22 FORS trees of height 12: 17,770,000,000 signatures at 127 bits. -/
theorem l159_compact_h28_full_k22_127 : Secure127 (.compactPruned20 (h := 28) (b := 28) (k := 22) (a := 12) (N := 17_770_000_000)) :=
  LifetimesCompact159.h28_full_k22_bits127
/-- Pruned key, kept subtree of height 20, 22 FORS trees of height 12: 92,250,000 signatures at 127 bits. -/
theorem l159_compact_h28_pruned20_k22_127 : Secure127 (.compactPruned20 (h := 28) (b := 20) (k := 22) (a := 12) (N := 92_250_000)) :=
  LifetimesCompact159.h28_pruned20_k22_bits127
/-- Pruned key, kept subtree of height 12, 22 FORS trees of height 12: 437,600 signatures at 127 bits. -/
theorem l159_compact_h28_pruned12_k22_127 : Secure127 (.compactPruned20 (h := 28) (b := 12) (k := 22) (a := 12) (N := 437_600)) :=
  LifetimesCompact159.h28_pruned12_k22_bits127
/-- Layered key (10 + 6 + 6 + 6), 26 FORS trees of height 11: 16,030,000,000 signatures at 127 bits. -/
theorem l159_compact_h28_layered_k26_127 : Secure127 (.compactLayered20 (h := 28) (d := 4) (ℓ := 6) (k := 26) (a := 11) (N := 16_030_000_000)) :=
  LifetimesCompact159.h28_layered_k26_bits127

/-- The 20 configurations of the compact parameter set of the level of 159 bits, at their limits at 127 bits. -/
def configurations159Compact_127 : List Params := [
  .compactPruned20 22 22 19 12 135_800_000, .compactPruned20 22 20 19 12 37_080_000,
  .compactPruned20 22 12 19 12 203_900, .compactPruned20 24 24 19 12 543_500_000,
  .compactPruned20 24 20 19 12 40_440_000, .compactPruned20 24 12 19 12 221_800,
  .compactPruned20 26 26 19 12 2_174_000_000, .compactPruned20 26 20 19 12 44_070_000,
  .compactPruned20 26 12 19 12 241_000, .compactLayered20 26 3 7 17 11 423_400_000,
  .compactLayered20 26 3 7 19 11 894_200_000, .compactLayered20 26 3 7 21 11 1_558_000_000,
  .compactLayered20 26 3 7 26 11 4_008_000_000, .compactPruned20 28 28 19 12 8_696_000_000,
  .compactPruned20 28 20 19 12 47_990_000, .compactPruned20 28 12 19 12 261_700,
  .compactPruned20 28 28 22 12 17_770_000_000, .compactPruned20 28 20 22 12 92_250_000,
  .compactPruned20 28 12 22 12 437_600, .compactLayered20 28 4 6 26 11 16_030_000_000]

/-- **127-bit security of every compact configuration of the level of 159 bits at its larger limit.** -/
theorem requestedSecurity159Compact_127 : ∀ P ∈ configurations159Compact_127, Secure127 P := by
  simp only [configurations159Compact_127, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l159_compact_h22_full_k19_127, l159_compact_h22_pruned20_k19_127, l159_compact_h22_pruned12_k19_127,
    l159_compact_h24_full_k19_127, l159_compact_h24_pruned20_k19_127, l159_compact_h24_pruned12_k19_127,
    l159_compact_h26_full_k19_127, l159_compact_h26_pruned20_k19_127, l159_compact_h26_pruned12_k19_127,
    l159_compact_h26_layered_k17_127, l159_compact_h26_layered_k19_127, l159_compact_h26_layered_k21_127,
    l159_compact_h26_layered_k26_127, l159_compact_h28_full_k19_127, l159_compact_h28_pruned20_k19_127,
    l159_compact_h28_pruned12_k19_127, l159_compact_h28_full_k22_127, l159_compact_h28_pruned20_k22_127,
    l159_compact_h28_pruned12_k22_127, l159_compact_h28_layered_k26_127⟩

/-! # The level of 191 bits

Hash values of 24 bytes, digests of 192 bits. `Secure191 P` bounds the forgery probability by
`q / 2^191`. The signer-friendly parameters (`.pruned24`, `.layered24`) have WOTS+C of 96 chains of
length 4 and target sum 183, the compact ones (`.compactPruned24`, `.compactLayered24`) 48 chains of
length 16 and target sum 432; key generation makes 386 hash calls per leaf of its top tree, or 770 for
the compact code. The configurations are chosen as at 159 bits, with more FORS trees: 19
signer-friendly and 20 compact ones at 191 bits (`ForsPotential.det_bitsFHD`), then the same 39 keys at
159 bits, at larger limits (`ForsPotential.det_bitsSD`). -/

/-- **The claim at 191 bits**, for the scheme with parameters `P`: every adversary whose runs of the SUF-CMA game
make at most `q ≥ 1` hash queries in total forges with probability at most `q / 2^191`. -/
def Secure191 (P : Params) : Prop :=
  letI := P
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ 191 : ℕ) : ℝ≥0∞)

/-- `Secure191` is the target `SecurityBits P 191` of `Statement.lean`, spelled out. -/
theorem secure191_iff (P : Params) : Secure191 P ↔ SecurityBits P 191 := Iff.rfl

/-! # 191 bits, the signer-friendly parameter set

A pruned key of height `h = log2(lifetime) - 4` with 39 FORS trees of height 10, keeping a subtree of
height 12 or 20 or all of it, and the layered key of each lifetime: 10 + 7 + 7 with 32 and 37 trees of
height 9 (`2^24`, `2^26`), 10 + 6 + 6 + 6 with 27 trees of height 10 (`2^28`), 12 + 8 + 8 with 31 and 39
trees of height 10 (`2^30`, `2^32`). The limits are 70.2% to 92.3% of the cover attack at 191 bits.
19 configurations, then `requestedSecurity191`. -/

/-! ## 191 bits, signer-friendly, h = 20 -/

/-- Full key, 39 FORS trees of height 10: 19,720,000 signatures. -/
theorem l191_h20_full_k39 : Secure191 (.pruned24 (h := 20) (b := 20) (k := 39) (a := 10) (N := 19_720_000)) :=
  Lifetimes191.h20_full_k39_bits
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 91,340 signatures. -/
theorem l191_h20_pruned12_k39 : Secure191 (.pruned24 (h := 20) (b := 12) (k := 39) (a := 10) (N := 91_340)) :=
  Lifetimes191.h20_pruned12_k39_bits

/-! ## 191 bits, signer-friendly, h = 22 -/

/-- Full key, 39 FORS trees of height 10: 80,070,000 signatures. -/
theorem l191_h22_full_k39 : Secure191 (.pruned24 (h := 22) (b := 22) (k := 39) (a := 10) (N := 80_070_000)) :=
  Lifetimes191.h22_full_k39_bits
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 20,810,000 signatures. -/
theorem l191_h22_pruned20_k39 : Secure191 (.pruned24 (h := 22) (b := 20) (k := 39) (a := 10) (N := 20_810_000)) :=
  Lifetimes191.h22_pruned20_k39_bits
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 96,460 signatures. -/
theorem l191_h22_pruned12_k39 : Secure191 (.pruned24 (h := 22) (b := 12) (k := 39) (a := 10) (N := 96_460)) :=
  Lifetimes191.h22_pruned12_k39_bits

/-! ## 191 bits, signer-friendly, h = 24 (layered: 10 + 7 + 7) -/

/-- Full key, 39 FORS trees of height 10: 324,800,000 signatures. -/
theorem l191_h24_full_k39 : Secure191 (.pruned24 (h := 24) (b := 24) (k := 39) (a := 10) (N := 324_800_000)) :=
  Lifetimes191.h24_full_k39_bits
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 22,010,000 signatures. -/
theorem l191_h24_pruned20_k39 : Secure191 (.pruned24 (h := 24) (b := 20) (k := 39) (a := 10) (N := 22_010_000)) :=
  Lifetimes191.h24_pruned20_k39_bits
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 101,800 signatures. -/
theorem l191_h24_pruned12_k39 : Secure191 (.pruned24 (h := 24) (b := 12) (k := 39) (a := 10) (N := 101_800)) :=
  Lifetimes191.h24_pruned12_k39_bits
/-- Layered key (10 + 7 + 7), 32 FORS trees of height 9: 21,510,000 signatures. -/
theorem l191_h24_layered_k32 : Secure191 (.layered24 (h := 24) (d := 3) (ℓ := 7) (k := 32) (a := 9) (N := 21_510_000)) :=
  Lifetimes191.h24_layered_k32_bits
/-- Layered key (10 + 7 + 7), 37 FORS trees of height 9: 68,390,000 signatures. -/
theorem l191_h24_layered_k37 : Secure191 (.layered24 (h := 24) (d := 3) (ℓ := 7) (k := 37) (a := 9) (N := 68_390_000)) :=
  Lifetimes191.h24_layered_k37_bits

/-! ## 191 bits, signer-friendly, h = 26 -/

/-- Full key, 39 FORS trees of height 10: 1,321,000,000 signatures. -/
theorem l191_h26_full_k39 : Secure191 (.pruned24 (h := 26) (b := 26) (k := 39) (a := 10) (N := 1_321_000_000)) :=
  Lifetimes191.h26_full_k39_bits
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 23,290,000 signatures. -/
theorem l191_h26_pruned20_k39 : Secure191 (.pruned24 (h := 26) (b := 20) (k := 39) (a := 10) (N := 23_290_000)) :=
  Lifetimes191.h26_pruned20_k39_bits
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 107,300 signatures. -/
theorem l191_h26_pruned12_k39 : Secure191 (.pruned24 (h := 26) (b := 12) (k := 39) (a := 10) (N := 107_300)) :=
  Lifetimes191.h26_pruned12_k39_bits

/-! ## 191 bits, signer-friendly, h = 28 (layered: 10 + 6 + 6 + 6 and 12 + 8 + 8) -/

/-- Full key, 39 FORS trees of height 10: 5,368,000,000 signatures. -/
theorem l191_h28_full_k39 : Secure191 (.pruned24 (h := 28) (b := 28) (k := 39) (a := 10) (N := 5_368_000_000)) :=
  Lifetimes191.h28_full_k39_bits
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 24,630,000 signatures. -/
theorem l191_h28_pruned20_k39 : Secure191 (.pruned24 (h := 28) (b := 20) (k := 39) (a := 10) (N := 24_630_000)) :=
  Lifetimes191.h28_pruned20_k39_bits
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 113,100 signatures. -/
theorem l191_h28_pruned12_k39 : Secure191 (.pruned24 (h := 28) (b := 12) (k := 39) (a := 10) (N := 113_100)) :=
  Lifetimes191.h28_pruned12_k39_bits
/-- Layered key (10 + 6 + 6 + 6), 27 FORS trees of height 10: 393,300,000 signatures. -/
theorem l191_h28_layered_k27 : Secure191 (.layered24 (h := 28) (d := 4) (ℓ := 6) (k := 27) (a := 10) (N := 393_300_000)) :=
  Lifetimes191.h28_layered_k27_bits
/-- Layered key (12 + 8 + 8), 31 FORS trees of height 10: 1,377,000,000 signatures. -/
theorem l191_h28_layered_k31 : Secure191 (.layered24 (h := 28) (d := 3) (ℓ := 8) (k := 31) (a := 10) (N := 1_377_000_000)) :=
  Lifetimes191.h28_layered_k31_bits
/-- Layered key (12 + 8 + 8), 39 FORS trees of height 10: 5,368,000,000 signatures. -/
theorem l191_h28_layered_k39 : Secure191 (.layered24 (h := 28) (d := 3) (ℓ := 8) (k := 39) (a := 10) (N := 5_368_000_000)) :=
  Lifetimes191.h28_layered_k39_bits

/-- The 19 configurations of the signer-friendly parameter set of the level of 191 bits. -/
def configurations191 : List Params := [
  .pruned24 20 20 39 10 19_720_000, .pruned24 20 12 39 10 91_340, .pruned24 22 22 39 10 80_070_000,
  .pruned24 22 20 39 10 20_810_000, .pruned24 22 12 39 10 96_460, .pruned24 24 24 39 10 324_800_000,
  .pruned24 24 20 39 10 22_010_000, .pruned24 24 12 39 10 101_800, .layered24 24 3 7 32 9 21_510_000,
  .layered24 24 3 7 37 9 68_390_000, .pruned24 26 26 39 10 1_321_000_000, .pruned24 26 20 39 10 23_290_000,
  .pruned24 26 12 39 10 107_300, .pruned24 28 28 39 10 5_368_000_000, .pruned24 28 20 39 10 24_630_000,
  .pruned24 28 12 39 10 113_100, .layered24 28 4 6 27 10 393_300_000, .layered24 28 3 8 31 10 1_377_000_000,
  .layered24 28 3 8 39 10 5_368_000_000]

/-- **191-bit security of every signer-friendly configuration of the level of 191 bits.** -/
theorem requestedSecurity191 : ∀ P ∈ configurations191, Secure191 P := by
  simp only [configurations191, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l191_h20_full_k39, l191_h20_pruned12_k39, l191_h22_full_k39, l191_h22_pruned20_k39, l191_h22_pruned12_k39,
    l191_h24_full_k39, l191_h24_pruned20_k39, l191_h24_pruned12_k39, l191_h24_layered_k32,
    l191_h24_layered_k37, l191_h26_full_k39, l191_h26_pruned20_k39, l191_h26_pruned12_k39, l191_h28_full_k39,
    l191_h28_pruned20_k39, l191_h28_pruned12_k39, l191_h28_layered_k27, l191_h28_layered_k31,
    l191_h28_layered_k39⟩

/-! # 191 bits, the compact parameter set

A pruned key of height `h = log2(lifetime) - 2`, at most 28, with 23 FORS trees of height 12 (27 at
the lifetime `2^32`), keeping a subtree of height 12 or 20 or all of it, and the layered key of each
lifetime: 12 + 7 + 7 with 21, 23 and 26 trees of height 11 (`2^24` to `2^28`), 10 + 6 + 6 + 6 with 26
and 32 trees of height 11 (`2^30`, `2^32`). The limits are 62.2% to 98.2% of the cover attack at 191
bits. 20 configurations, then `requestedSecurity191Compact`. -/

/-! ## 191 bits, compact, h = 22 -/

/-- Full key, 23 FORS trees of height 12: 22,100,000 signatures. -/
theorem l191_compact_h22_full_k23 : Secure191 (.compactPruned24 (h := 22) (b := 22) (k := 23) (a := 12) (N := 22_100_000)) :=
  LifetimesCompact191.h22_full_k23_bits
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 5,988,000 signatures. -/
theorem l191_compact_h22_pruned20_k23 : Secure191 (.compactPruned24 (h := 22) (b := 20) (k := 23) (a := 12) (N := 5_988_000)) :=
  LifetimesCompact191.h22_pruned20_k23_bits
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 32,130 signatures. -/
theorem l191_compact_h22_pruned12_k23 : Secure191 (.compactPruned24 (h := 22) (b := 12) (k := 23) (a := 12) (N := 32_130)) :=
  LifetimesCompact191.h22_pruned12_k23_bits

/-! ## 191 bits, compact, h = 24 -/

/-- Full key, 23 FORS trees of height 12: 91,540,000 signatures. -/
theorem l191_compact_h24_full_k23 : Secure191 (.compactPruned24 (h := 24) (b := 24) (k := 23) (a := 12) (N := 91_540_000)) :=
  LifetimesCompact191.h24_full_k23_bits
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 6,688,000 signatures. -/
theorem l191_compact_h24_pruned20_k23 : Secure191 (.compactPruned24 (h := 24) (b := 20) (k := 23) (a := 12) (N := 6_688_000)) :=
  LifetimesCompact191.h24_pruned20_k23_bits
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 35,550 signatures. -/
theorem l191_compact_h24_pruned12_k23 : Secure191 (.compactPruned24 (h := 24) (b := 12) (k := 23) (a := 12) (N := 35_550)) :=
  LifetimesCompact191.h24_pruned12_k23_bits

/-! ## 191 bits, compact, h = 26 (layered: 12 + 7 + 7) -/

/-- Full key, 23 FORS trees of height 12: 380,300,000 signatures. -/
theorem l191_compact_h26_full_k23 : Secure191 (.compactPruned24 (h := 26) (b := 26) (k := 23) (a := 12) (N := 380_300_000)) :=
  LifetimesCompact191.h26_full_k23_bits
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 7,464,000 signatures. -/
theorem l191_compact_h26_pruned20_k23 : Secure191 (.compactPruned24 (h := 26) (b := 20) (k := 23) (a := 12) (N := 7_464_000)) :=
  LifetimesCompact191.h26_pruned20_k23_bits
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 39,370 signatures. -/
theorem l191_compact_h26_pruned12_k23 : Secure191 (.compactPruned24 (h := 26) (b := 12) (k := 23) (a := 12) (N := 39_370)) :=
  LifetimesCompact191.h26_pruned12_k23_bits
/-- Layered key (12 + 7 + 7), 21 FORS trees of height 11: 19,250,000 signatures. -/
theorem l191_compact_h26_layered_k21 : Secure191 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 21) (a := 11) (N := 19_250_000)) :=
  LifetimesCompact191.h26_layered_k21_bits
/-- Layered key (12 + 7 + 7), 23 FORS trees of height 11: 83,280,000 signatures. -/
theorem l191_compact_h26_layered_k23 : Secure191 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 23) (a := 11) (N := 83_280_000)) :=
  LifetimesCompact191.h26_layered_k23_bits
/-- Layered key (12 + 7 + 7), 26 FORS trees of height 11: 316,100,000 signatures. -/
theorem l191_compact_h26_layered_k26 : Secure191 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 26) (a := 11) (N := 316_100_000)) :=
  LifetimesCompact191.h26_layered_k26_bits

/-! ## 191 bits, compact, h = 28 (layered: 10 + 6 + 6 + 6) -/

/-- Full key, 23 FORS trees of height 12: 1,572,000,000 signatures. -/
theorem l191_compact_h28_full_k23 : Secure191 (.compactPruned24 (h := 28) (b := 28) (k := 23) (a := 12) (N := 1_572_000_000)) :=
  LifetimesCompact191.h28_full_k23_bits
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 8,318,000 signatures. -/
theorem l191_compact_h28_pruned20_k23 : Secure191 (.compactPruned24 (h := 28) (b := 20) (k := 23) (a := 12) (N := 8_318_000)) :=
  LifetimesCompact191.h28_pruned20_k23_bits
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 43,390 signatures. -/
theorem l191_compact_h28_pruned12_k23 : Secure191 (.compactPruned24 (h := 28) (b := 12) (k := 23) (a := 12) (N := 43_390)) :=
  LifetimesCompact191.h28_pruned12_k23_bits
/-- Full key, 27 FORS trees of height 12: 5,461,000,000 signatures. -/
theorem l191_compact_h28_full_k27 : Secure191 (.compactPruned24 (h := 28) (b := 28) (k := 27) (a := 12) (N := 5_461_000_000)) :=
  LifetimesCompact191.h28_full_k27_bits
/-- Pruned key, kept subtree of height 20, 27 FORS trees of height 12: 27,010,000 signatures. -/
theorem l191_compact_h28_pruned20_k27 : Secure191 (.compactPruned24 (h := 28) (b := 20) (k := 27) (a := 12) (N := 27_010_000)) :=
  LifetimesCompact191.h28_pruned20_k27_bits
/-- Pruned key, kept subtree of height 12, 27 FORS trees of height 12: 122,000 signatures. -/
theorem l191_compact_h28_pruned12_k27 : Secure191 (.compactPruned24 (h := 28) (b := 12) (k := 27) (a := 12) (N := 122_000)) :=
  LifetimesCompact191.h28_pruned12_k27_bits
/-- Layered key (10 + 6 + 6 + 6), 26 FORS trees of height 11: 1,299,000,000 signatures. -/
theorem l191_compact_h28_layered_k26 : Secure191 (.compactLayered24 (h := 28) (d := 4) (ℓ := 6) (k := 26) (a := 11) (N := 1_299_000_000)) :=
  LifetimesCompact191.h28_layered_k26_bits
/-- Layered key (10 + 6 + 6 + 6), 32 FORS trees of height 11: 5,615,000,000 signatures. -/
theorem l191_compact_h28_layered_k32 : Secure191 (.compactLayered24 (h := 28) (d := 4) (ℓ := 6) (k := 32) (a := 11) (N := 5_615_000_000)) :=
  LifetimesCompact191.h28_layered_k32_bits

/-- The 20 configurations of the compact parameter set of the level of 191 bits. -/
def configurations191Compact : List Params := [
  .compactPruned24 22 22 23 12 22_100_000, .compactPruned24 22 20 23 12 5_988_000,
  .compactPruned24 22 12 23 12 32_130, .compactPruned24 24 24 23 12 91_540_000,
  .compactPruned24 24 20 23 12 6_688_000, .compactPruned24 24 12 23 12 35_550,
  .compactPruned24 26 26 23 12 380_300_000, .compactPruned24 26 20 23 12 7_464_000,
  .compactPruned24 26 12 23 12 39_370, .compactLayered24 26 3 7 21 11 19_250_000,
  .compactLayered24 26 3 7 23 11 83_280_000, .compactLayered24 26 3 7 26 11 316_100_000,
  .compactPruned24 28 28 23 12 1_572_000_000, .compactPruned24 28 20 23 12 8_318_000,
  .compactPruned24 28 12 23 12 43_390, .compactPruned24 28 28 27 12 5_461_000_000,
  .compactPruned24 28 20 27 12 27_010_000, .compactPruned24 28 12 27 12 122_000,
  .compactLayered24 28 4 6 26 11 1_299_000_000, .compactLayered24 28 4 6 32 11 5_615_000_000]

/-- **191-bit security of every compact configuration of the level of 191 bits.** -/
theorem requestedSecurity191Compact : ∀ P ∈ configurations191Compact, Secure191 P := by
  simp only [configurations191Compact, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l191_compact_h22_full_k23, l191_compact_h22_pruned20_k23, l191_compact_h22_pruned12_k23,
    l191_compact_h24_full_k23, l191_compact_h24_pruned20_k23, l191_compact_h24_pruned12_k23,
    l191_compact_h26_full_k23, l191_compact_h26_pruned20_k23, l191_compact_h26_pruned12_k23,
    l191_compact_h26_layered_k21, l191_compact_h26_layered_k23, l191_compact_h26_layered_k26,
    l191_compact_h28_full_k23, l191_compact_h28_pruned20_k23, l191_compact_h28_pruned12_k23,
    l191_compact_h28_full_k27, l191_compact_h28_pruned20_k27, l191_compact_h28_pruned12_k27,
    l191_compact_h28_layered_k26, l191_compact_h28_layered_k32⟩

/-! # 191 bits, the signer-friendly parameter set, at 159 bits

The same 19 keys at the target of the level below: `Secure159`, for keys with hash values of 24
bytes, through the small route alone (`ForsPotential.det_bitsSD`). The limits, 2.4 to 6.2 times those
at 191 bits, are within 0.1% of the cover attack at 159 bits. Then `requestedSecurity191_159`. -/

/-! ## 191 bits, signer-friendly, h = 20, at 159 bits -/

/-- Full key, 39 FORS trees of height 10: 49,880,000 signatures at 159 bits. -/
theorem l191_h20_full_k39_159 : Secure159 (.pruned24 (h := 20) (b := 20) (k := 39) (a := 10) (N := 49_880_000)) :=
  Lifetimes191.h20_full_k39_bits159
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 234,100 signatures at 159 bits. -/
theorem l191_h20_pruned12_k39_159 : Secure159 (.pruned24 (h := 20) (b := 12) (k := 39) (a := 10) (N := 234_100)) :=
  Lifetimes191.h20_pruned12_k39_bits159

/-! ## 191 bits, signer-friendly, h = 22, at 159 bits -/

/-- Full key, 39 FORS trees of height 10: 199,500,000 signatures at 159 bits. -/
theorem l191_h22_full_k39_159 : Secure159 (.pruned24 (h := 22) (b := 22) (k := 39) (a := 10) (N := 199_500_000)) :=
  Lifetimes191.h22_full_k39_bits159
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 52,250,000 signatures at 159 bits. -/
theorem l191_h22_pruned20_k39_159 : Secure159 (.pruned24 (h := 22) (b := 20) (k := 39) (a := 10) (N := 52_250_000)) :=
  Lifetimes191.h22_pruned20_k39_bits159
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 245,000 signatures at 159 bits. -/
theorem l191_h22_pruned12_k39_159 : Secure159 (.pruned24 (h := 22) (b := 12) (k := 39) (a := 10) (N := 245_000)) :=
  Lifetimes191.h22_pruned12_k39_bits159

/-! ## 191 bits, signer-friendly, h = 24 (layered: 10 + 7 + 7), at 159 bits -/

/-- Full key, 39 FORS trees of height 10: 798,200,000 signatures at 159 bits. -/
theorem l191_h24_full_k39_159 : Secure159 (.pruned24 (h := 24) (b := 24) (k := 39) (a := 10) (N := 798_200_000)) :=
  Lifetimes191.h24_full_k39_bits159
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 54,710,000 signatures at 159 bits. -/
theorem l191_h24_pruned20_k39_159 : Secure159 (.pruned24 (h := 24) (b := 20) (k := 39) (a := 10) (N := 54_710_000)) :=
  Lifetimes191.h24_pruned20_k39_bits159
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 256,300 signatures at 159 bits. -/
theorem l191_h24_pruned12_k39_159 : Secure159 (.pruned24 (h := 24) (b := 12) (k := 39) (a := 10) (N := 256_300)) :=
  Lifetimes191.h24_pruned12_k39_bits159
/-- Layered key (10 + 7 + 7), 32 FORS trees of height 9: 126,900,000 signatures at 159 bits. -/
theorem l191_h24_layered_k32_159 : Secure159 (.layered24 (h := 24) (d := 3) (ℓ := 7) (k := 32) (a := 9) (N := 126_900_000)) :=
  Lifetimes191.h24_layered_k32_bits159
/-- Layered key (10 + 7 + 7), 37 FORS trees of height 9: 251,700,000 signatures at 159 bits. -/
theorem l191_h24_layered_k37_159 : Secure159 (.layered24 (h := 24) (d := 3) (ℓ := 7) (k := 37) (a := 9) (N := 251_700_000)) :=
  Lifetimes191.h24_layered_k37_bits159

/-! ## 191 bits, signer-friendly, h = 26, at 159 bits -/

/-- Full key, 39 FORS trees of height 10: 3,192,000,000 signatures at 159 bits. -/
theorem l191_h26_full_k39_159 : Secure159 (.pruned24 (h := 26) (b := 26) (k := 39) (a := 10) (N := 3_192_000_000)) :=
  Lifetimes191.h26_full_k39_bits159
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 57,270,000 signatures at 159 bits. -/
theorem l191_h26_pruned20_k39_159 : Secure159 (.pruned24 (h := 26) (b := 20) (k := 39) (a := 10) (N := 57_270_000)) :=
  Lifetimes191.h26_pruned20_k39_bits159
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 268,000 signatures at 159 bits. -/
theorem l191_h26_pruned12_k39_159 : Secure159 (.pruned24 (h := 26) (b := 12) (k := 39) (a := 10) (N := 268_000)) :=
  Lifetimes191.h26_pruned12_k39_bits159

/-! ## 191 bits, signer-friendly, h = 28 (layered: 10 + 6 + 6 + 6 and 12 + 8 + 8), at 159 bits -/

/-- Full key, 39 FORS trees of height 10: 12,770,000,000 signatures at 159 bits. -/
theorem l191_h28_full_k39_159 : Secure159 (.pruned24 (h := 28) (b := 28) (k := 39) (a := 10) (N := 12_770_000_000)) :=
  Lifetimes191.h28_full_k39_bits159
/-- Pruned key, kept subtree of height 20, 39 FORS trees of height 10: 59,940,000 signatures at 159 bits. -/
theorem l191_h28_pruned20_k39_159 : Secure159 (.pruned24 (h := 28) (b := 20) (k := 39) (a := 10) (N := 59_940_000)) :=
  Lifetimes191.h28_pruned20_k39_bits159
/-- Pruned key, kept subtree of height 12, 39 FORS trees of height 10: 280,300 signatures at 159 bits. -/
theorem l191_h28_pruned12_k39_159 : Secure159 (.pruned24 (h := 28) (b := 12) (k := 39) (a := 10) (N := 280_300)) :=
  Lifetimes191.h28_pruned12_k39_bits159
/-- Layered key (10 + 6 + 6 + 6), 27 FORS trees of height 10: 2,450,000,000 signatures at 159 bits. -/
theorem l191_h28_layered_k27_159 : Secure159 (.layered24 (h := 28) (d := 4) (ℓ := 6) (k := 27) (a := 10) (N := 2_450_000_000)) :=
  Lifetimes191.h28_layered_k27_bits159
/-- Layered key (12 + 8 + 8), 31 FORS trees of height 10: 5,090,000,000 signatures at 159 bits. -/
theorem l191_h28_layered_k31_159 : Secure159 (.layered24 (h := 28) (d := 3) (ℓ := 8) (k := 31) (a := 10) (N := 5_090_000_000)) :=
  Lifetimes191.h28_layered_k31_bits159
/-- Layered key (12 + 8 + 8), 39 FORS trees of height 10: 12,770,000,000 signatures at 159 bits. -/
theorem l191_h28_layered_k39_159 : Secure159 (.layered24 (h := 28) (d := 3) (ℓ := 8) (k := 39) (a := 10) (N := 12_770_000_000)) :=
  Lifetimes191.h28_layered_k39_bits159

/-- The 19 configurations of the signer-friendly parameter set of the level of 191 bits, at their limits at 159 bits. -/
def configurations191_159 : List Params := [
  .pruned24 20 20 39 10 49_880_000, .pruned24 20 12 39 10 234_100, .pruned24 22 22 39 10 199_500_000,
  .pruned24 22 20 39 10 52_250_000, .pruned24 22 12 39 10 245_000, .pruned24 24 24 39 10 798_200_000,
  .pruned24 24 20 39 10 54_710_000, .pruned24 24 12 39 10 256_300, .layered24 24 3 7 32 9 126_900_000,
  .layered24 24 3 7 37 9 251_700_000, .pruned24 26 26 39 10 3_192_000_000, .pruned24 26 20 39 10 57_270_000,
  .pruned24 26 12 39 10 268_000, .pruned24 28 28 39 10 12_770_000_000, .pruned24 28 20 39 10 59_940_000,
  .pruned24 28 12 39 10 280_300, .layered24 28 4 6 27 10 2_450_000_000, .layered24 28 3 8 31 10 5_090_000_000,
  .layered24 28 3 8 39 10 12_770_000_000]

/-- **159-bit security of every signer-friendly configuration of the level of 191 bits at its larger limit.** -/
theorem requestedSecurity191_159 : ∀ P ∈ configurations191_159, Secure159 P := by
  simp only [configurations191_159, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l191_h20_full_k39_159, l191_h20_pruned12_k39_159, l191_h22_full_k39_159, l191_h22_pruned20_k39_159,
    l191_h22_pruned12_k39_159, l191_h24_full_k39_159, l191_h24_pruned20_k39_159, l191_h24_pruned12_k39_159,
    l191_h24_layered_k32_159, l191_h24_layered_k37_159, l191_h26_full_k39_159, l191_h26_pruned20_k39_159,
    l191_h26_pruned12_k39_159, l191_h28_full_k39_159, l191_h28_pruned20_k39_159, l191_h28_pruned12_k39_159,
    l191_h28_layered_k27_159, l191_h28_layered_k31_159, l191_h28_layered_k39_159⟩

/-! # 191 bits, the compact parameter set, at 159 bits

The small route alone. 19 of the 20 limits are within 0.1% of the cover attack at 159 bits; the key of
the lifetime `2^32` that keeps a subtree of height 12 (`l191_compact_h28_pruned12_k27_159`) is at 98.3%
of it. Then `requestedSecurity191Compact_159`. -/

/-! ## 191 bits, compact, h = 22, at 159 bits -/

/-- Full key, 23 FORS trees of height 12: 106,300,000 signatures at 159 bits. -/
theorem l191_compact_h22_full_k23_159 : Secure159 (.compactPruned24 (h := 22) (b := 22) (k := 23) (a := 12) (N := 106_300_000)) :=
  LifetimesCompact191.h22_full_k23_bits159
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 28,700,000 signatures at 159 bits. -/
theorem l191_compact_h22_pruned20_k23_159 : Secure159 (.compactPruned24 (h := 22) (b := 20) (k := 23) (a := 12) (N := 28_700_000)) :=
  LifetimesCompact191.h22_pruned20_k23_bits159
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 151,400 signatures at 159 bits. -/
theorem l191_compact_h22_pruned12_k23_159 : Secure159 (.compactPruned24 (h := 22) (b := 12) (k := 23) (a := 12) (N := 151_400)) :=
  LifetimesCompact191.h22_pruned12_k23_bits159

/-! ## 191 bits, compact, h = 24, at 159 bits -/

/-- Full key, 23 FORS trees of height 12: 425,200,000 signatures at 159 bits. -/
theorem l191_compact_h24_full_k23_159 : Secure159 (.compactPruned24 (h := 24) (b := 24) (k := 23) (a := 12) (N := 425_200_000)) :=
  LifetimesCompact191.h24_full_k23_bits159
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 30,980,000 signatures at 159 bits. -/
theorem l191_compact_h24_pruned20_k23_159 : Secure159 (.compactPruned24 (h := 24) (b := 20) (k := 23) (a := 12) (N := 30_980_000)) :=
  LifetimesCompact191.h24_pruned20_k23_bits159
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 162,900 signatures at 159 bits. -/
theorem l191_compact_h24_pruned12_k23_159 : Secure159 (.compactPruned24 (h := 24) (b := 12) (k := 23) (a := 12) (N := 162_900)) :=
  LifetimesCompact191.h24_pruned12_k23_bits159

/-! ## 191 bits, compact, h = 26 (layered: 12 + 7 + 7), at 159 bits -/

/-- Full key, 23 FORS trees of height 12: 1,700,000,000 signatures at 159 bits. -/
theorem l191_compact_h26_full_k23_159 : Secure159 (.compactPruned24 (h := 26) (b := 26) (k := 23) (a := 12) (N := 1_700_000_000)) :=
  LifetimesCompact191.h26_full_k23_bits159
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 33,400,000 signatures at 159 bits. -/
theorem l191_compact_h26_pruned20_k23_159 : Secure159 (.compactPruned24 (h := 26) (b := 20) (k := 23) (a := 12) (N := 33_400_000)) :=
  LifetimesCompact191.h26_pruned20_k23_bits159
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 175,100 signatures at 159 bits. -/
theorem l191_compact_h26_pruned12_k23_159 : Secure159 (.compactPruned24 (h := 26) (b := 12) (k := 23) (a := 12) (N := 175_100)) :=
  LifetimesCompact191.h26_pruned12_k23_bits159
/-- Layered key (12 + 7 + 7), 21 FORS trees of height 11: 327,400,000 signatures at 159 bits. -/
theorem l191_compact_h26_layered_k21_159 : Secure159 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 21) (a := 11) (N := 327_400_000)) :=
  LifetimesCompact191.h26_layered_k21_bits159
/-- Layered key (12 + 7 + 7), 23 FORS trees of height 11: 648,900,000 signatures at 159 bits. -/
theorem l191_compact_h26_layered_k23_159 : Secure159 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 23) (a := 11) (N := 648_900_000)) :=
  LifetimesCompact191.h26_layered_k23_bits159
/-- Layered key (12 + 7 + 7), 26 FORS trees of height 11: 1,365,000,000 signatures at 159 bits. -/
theorem l191_compact_h26_layered_k26_159 : Secure159 (.compactLayered24 (h := 26) (d := 3) (ℓ := 7) (k := 26) (a := 11) (N := 1_365_000_000)) :=
  LifetimesCompact191.h26_layered_k26_bits159

/-! ## 191 bits, compact, h = 28 (layered: 10 + 6 + 6 + 6), at 159 bits -/

/-- Full key, 23 FORS trees of height 12: 6,803,000,000 signatures at 159 bits. -/
theorem l191_compact_h28_full_k23_159 : Secure159 (.compactPruned24 (h := 28) (b := 28) (k := 23) (a := 12) (N := 6_803_000_000)) :=
  LifetimesCompact191.h28_full_k23_bits159
/-- Pruned key, kept subtree of height 20, 23 FORS trees of height 12: 35,990,000 signatures at 159 bits. -/
theorem l191_compact_h28_pruned20_k23_159 : Secure159 (.compactPruned24 (h := 28) (b := 20) (k := 23) (a := 12) (N := 35_990_000)) :=
  LifetimesCompact191.h28_pruned20_k23_bits159
/-- Pruned key, kept subtree of height 12, 23 FORS trees of height 12: 188,200 signatures at 159 bits. -/
theorem l191_compact_h28_pruned12_k23_159 : Secure159 (.compactPruned24 (h := 28) (b := 12) (k := 23) (a := 12) (N := 188_200)) :=
  LifetimesCompact191.h28_pruned12_k23_bits159
/-- Full key, 27 FORS trees of height 12: 15,690,000,000 signatures at 159 bits. -/
theorem l191_compact_h28_full_k27_159 : Secure159 (.compactPruned24 (h := 28) (b := 28) (k := 27) (a := 12) (N := 15_690_000_000)) :=
  LifetimesCompact191.h28_full_k27_bits159
/-- Pruned key, kept subtree of height 20, 27 FORS trees of height 12: 77,880,000 signatures at 159 bits. -/
theorem l191_compact_h28_pruned20_k27_159 : Secure159 (.compactPruned24 (h := 28) (b := 20) (k := 27) (a := 12) (N := 77_880_000)) :=
  LifetimesCompact191.h28_pruned20_k27_bits159
/-- Pruned key, kept subtree of height 12, 27 FORS trees of height 12: 378,100 signatures at 159 bits. -/
theorem l191_compact_h28_pruned12_k27_159 : Secure159 (.compactPruned24 (h := 28) (b := 12) (k := 27) (a := 12) (N := 378_100)) :=
  LifetimesCompact191.h28_pruned12_k27_bits159
/-- Layered key (10 + 6 + 6 + 6), 26 FORS trees of height 11: 5,460,000,000 signatures at 159 bits. -/
theorem l191_compact_h28_layered_k26_159 : Secure159 (.compactLayered24 (h := 28) (d := 4) (ℓ := 6) (k := 26) (a := 11) (N := 5_460_000_000)) :=
  LifetimesCompact191.h28_layered_k26_bits159
/-- Layered key (10 + 6 + 6 + 6), 32 FORS trees of height 11: 14,370,000,000 signatures at 159 bits. -/
theorem l191_compact_h28_layered_k32_159 : Secure159 (.compactLayered24 (h := 28) (d := 4) (ℓ := 6) (k := 32) (a := 11) (N := 14_370_000_000)) :=
  LifetimesCompact191.h28_layered_k32_bits159

/-- The 20 configurations of the compact parameter set of the level of 191 bits, at their limits at 159 bits. -/
def configurations191Compact_159 : List Params := [
  .compactPruned24 22 22 23 12 106_300_000, .compactPruned24 22 20 23 12 28_700_000,
  .compactPruned24 22 12 23 12 151_400, .compactPruned24 24 24 23 12 425_200_000,
  .compactPruned24 24 20 23 12 30_980_000, .compactPruned24 24 12 23 12 162_900,
  .compactPruned24 26 26 23 12 1_700_000_000, .compactPruned24 26 20 23 12 33_400_000,
  .compactPruned24 26 12 23 12 175_100, .compactLayered24 26 3 7 21 11 327_400_000,
  .compactLayered24 26 3 7 23 11 648_900_000, .compactLayered24 26 3 7 26 11 1_365_000_000,
  .compactPruned24 28 28 23 12 6_803_000_000, .compactPruned24 28 20 23 12 35_990_000,
  .compactPruned24 28 12 23 12 188_200, .compactPruned24 28 28 27 12 15_690_000_000,
  .compactPruned24 28 20 27 12 77_880_000, .compactPruned24 28 12 27 12 378_100,
  .compactLayered24 28 4 6 26 11 5_460_000_000, .compactLayered24 28 4 6 32 11 14_370_000_000]

/-- **159-bit security of every compact configuration of the level of 191 bits at its larger limit.** -/
theorem requestedSecurity191Compact_159 : ∀ P ∈ configurations191Compact_159, Secure159 P := by
  simp only [configurations191Compact_159, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨l191_compact_h22_full_k23_159, l191_compact_h22_pruned20_k23_159, l191_compact_h22_pruned12_k23_159,
    l191_compact_h24_full_k23_159, l191_compact_h24_pruned20_k23_159, l191_compact_h24_pruned12_k23_159,
    l191_compact_h26_full_k23_159, l191_compact_h26_pruned20_k23_159, l191_compact_h26_pruned12_k23_159,
    l191_compact_h26_layered_k21_159, l191_compact_h26_layered_k23_159, l191_compact_h26_layered_k26_159,
    l191_compact_h28_full_k23_159, l191_compact_h28_pruned20_k23_159, l191_compact_h28_pruned12_k23_159,
    l191_compact_h28_full_k27_159, l191_compact_h28_pruned20_k27_159, l191_compact_h28_pruned12_k27_159,
    l191_compact_h28_layered_k26_159, l191_compact_h28_layered_k32_159⟩

end FORS
