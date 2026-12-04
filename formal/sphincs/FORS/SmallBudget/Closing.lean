import FORS.SmallBudget.SampleBound
import FORS.SmallBudget.Slack
import FORS.CoverBound.NearOption

/-! **The small route of the deterministic signer, at a digest of `D` bits and at most `v` chains.**
Small budgets (`q - keygenCost ≤ qh`): the sample bound averaged over the prepared samples, in closed form
from one rational check at the right end `qh`, `checkSmallFD D v` (`Checkers/Levels.lean`; `checkSmallF` at 128
bits and 64 chains). The check compares the closed form with `W q / 2^D`: `W = 2` for the target of `D - 1`
bits (`det_small_caseD`), `W = 2^(D - bits)` for a target of fewer bits (`Certificates/ClosingBits.lean`).
The failing searches, the two cap terms and the guesses of the seed are paid by the `2^-60` of the check,
through the slack exponent `slackOf D` (`SmallBudget/Slack.lean`).

The route uses three facts about the scan coin at the budget `q - keygenCost` (`hfair`, `hval`, `hnear` of
`sample_boundF`), which the closing theorems of `Certificates/` get from a checked Poisson table and its two
options. Large budgets are the weighted one-coin bound from a checked chain of covers of the budgets above
`qh` (`Certificates/Closing.lean`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  FORS.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

open Completeness SeedModel Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-! ### The closed form -/

/-- The coefficient of the failing share. -/
noncomputable def smallFailF (q : ℕ) : ℝ≥0∞ :=
  (((q - keygenCost : ℕ) : ℝ≥0∞) + signatureLimit) +
    (((q - keygenCost : ℕ) : ℝ≥0∞) * ν) * (((q - keygenCost : ℕ) : ℝ≥0∞) + signatureLimit)

/-- The sample-independent part of the small-budget bound. -/
noncomputable def smallMainFF (ρ : ℝ) (q : ℕ) (B c : ℚ) : ℝ≥0∞ :=
  ENNReal.ofReal (ρ * (q - keygenCost : ℕ) / 2 ^ digestBits) + ((q - keygenCost : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B : ℝ) +
    ν * (((Nat.choose (q - keygenCost) 2 : ℕ) : ℝ≥0∞) * rateS) +
    (((q - keygenCost : ℕ) : ℝ≥0∞) * ν) * ((q - keygenCost : ℕ) * ENNReal.ofReal (c : ℝ))

theorem one_le_keygenCostF : 1 ≤ keygenCost := by
  unfold keygenCost Prefix.keygenHashCost
  have : 1 ≤ 2 ^ keptHeight topLayer := Nat.one_le_two_pow
  omega

/-- The cap term at the start is below `2^-201`. -/
theorem lam_start_leF (q : ℕ) : lam (H0.LmaxOf q) 0 q ≤ (2 : ℝ≥0∞)⁻¹ ^ 201 := H0.lam_start_le_pow q 201 (by norm_num)

omit [Params] in
/-- The real inequality behind the closed form, with the unit `P = 2^D`, the bound `g` of the expected share
of failing indices and of a cap term, and the unit `S = 2^256` of the guesses of the seed. The coin term is
`2^-D · (x^2 / 2) (2 − 1/M) 2^-D` (a unit of budget is a contact attempt or a digest query, so the pairs are
counted once). The terms in `g` and `1 / S` are paid by the `2^-60` of the check for the `x` units of the
budget after the key generation (`hxs`), and by the target itself for the others (`hNs`). -/
theorem small_real_core (x qh q N ρ B c M W P g S : ℝ) (hx0 : 0 ≤ x) (hxq : x ≤ qh) (hP : 0 < P)
    (hqh : qh ≤ P) (hq : x + 1 ≤ q) (hN0 : 0 ≤ N) (hc : 0 ≤ c) (hM : 1 ≤ M) (hW : 2 ≤ W) (hg0 : 0 ≤ g)
    (hxs : 2 * g + 2 / S ≤ P⁻¹ * (1 / 2 ^ 60)) (hNs : (N + 1) * (2 * g) + 2 / S ≤ 2 * P⁻¹)
    (hcheck : ρ + P * B + (2 * M - 1) * qh / (M * (P * 2)) + qh * c + 1 / 2 ^ 60 ≤ W) :
    ρ * x / P + x * B + P⁻¹ * (x * x / 2 * ((2 - 1 / M) / P)) + x * P⁻¹ * (x * c) +
        ((x + N) + x * P⁻¹ * (x + N)) * g + 2 * g + 2 * (q / S) ≤ q * W / P := by
  obtain ⟨m, rfl⟩ : ∃ m, q = x + m := ⟨q - x, by ring⟩
  have hm1 : 1 ≤ m := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hP0 : P ≠ 0 := hP.ne'
  have hu0 : 0 ≤ P⁻¹ := (inv_pos.2 hP).le
  have hr0 : 0 ≤ (2 - 1 / M) / (P * 2) := by
    apply div_nonneg _ (by positivity)
    have : 1 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
    linarith
  have e : (2 * M - 1) * qh / (M * (P * 2)) = qh * ((2 - 1 / M) / (P * 2)) := by
    field_simp
  have e0 : P⁻¹ * (x * x / 2 * ((2 - 1 / M) / P)) = x * P⁻¹ * (x * ((2 - 1 / M) / (P * 2))) := by
    ring
  rw [e] at hcheck
  rw [e0]
  generalize (2 - 1 / M) / (P * 2) = r at hr0 hcheck ⊢
  have h1 : x * r ≤ qh * r := mul_le_mul_of_nonneg_right hxq hr0
  have h2 : x * c ≤ qh * c := mul_le_mul_of_nonneg_right hxq hc
  have hbr : ρ + P * B + x * r + x * c ≤ W - 1 / 2 ^ 60 := by linarith
  have hmain : ρ * x / P + x * B + x * P⁻¹ * (x * r) + x * P⁻¹ * (x * c) =
      x * P⁻¹ * (ρ + P * B + x * r + x * c) := by
    field_simp
  have hmain' : x * P⁻¹ * (ρ + P * B + x * r + x * c) ≤ x * P⁻¹ * (W - 1 / 2 ^ 60) :=
    mul_le_mul_of_nonneg_left hbr (mul_nonneg hx0 hu0)
  have hx1 : x * P⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP]
    linarith
  have hfail : ((x + N) + x * P⁻¹ * (x + N)) * g ≤ (x + N) * (2 * g) := by
    have : x * P⁻¹ * (x + N) ≤ x + N := by
      calc x * P⁻¹ * (x + N) ≤ 1 * (x + N) := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = x + N := one_mul _
    nlinarith
  have hxslack : x * (2 * g + 2 / S) ≤ x * (P⁻¹ * (1 / 2 ^ 60)) := mul_le_mul_of_nonneg_left hxs hx0
  have hN1 : (N + 1) * (2 * g) ≤ m * ((N + 1) * (2 * g)) := le_mul_of_one_le_left (by positivity) hm1
  have hmslack : m * ((N + 1) * (2 * g) + 2 / S) ≤ m * (2 * P⁻¹) :=
    mul_le_mul_of_nonneg_left hNs (by linarith)
  have hmW : m * (2 * P⁻¹) ≤ m * (W * P⁻¹) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hu0) (by linarith)
  have hrhs : (x + m) * W / P = x * P⁻¹ * W + m * (W * P⁻¹) := by
    field_simp
  have hqS : 2 * ((x + m) / S) = x * (2 / S) + m * (2 / S) := by ring
  rw [hmain, hrhs, hqS]
  linarith

/-- **The real inequality behind the closed form at a digest of `D = digestBits` bits**, against `W q / 2^D`:
the two cap terms and the expected share of failing indices, each at most `2^-(G + 1)` with the slack
exponent `G = slackOf D`, and the guesses of the seed `2 q / 2^256` are paid by the `2^-60` of the check
(`G ≥ D + 61` and `255 ≥ D + 61`) and, for the units of the key generation, by the target
(`N + 1 ≤ 2^(G - D - 1)`). -/
theorem small_realW (x qh q N ρ B c M W : ℝ) (hx0 : 0 ≤ x) (hxq : x ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hq : x + 1 ≤ q) (hN0 : 0 ≤ N) (hN : N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (hc : 0 ≤ c)
    (hM : 1 ≤ M) (hW : 2 ≤ W)
    (hcheck : ρ + 2 ^ digestBits * B + (2 * M - 1) * qh / (M * 2 ^ (digestBits + 1)) + qh * c + 1 / 2 ^ 60 ≤ W) :
    ρ * x / 2 ^ digestBits + x * B + (2 ^ digestBits)⁻¹ * (x * x / 2 * ((2 - 1 / M) / 2 ^ digestBits)) +
        x * (2 ^ digestBits)⁻¹ * (x * c) +
        ((x + N) + x * (2 ^ digestBits)⁻¹ * (x + N)) * (1 / 2) ^ (H0.slackOf digestBits + 1) +
        2 * (1 / 2) ^ (H0.slackOf digestBits + 1) + 2 * (q / 2 ^ 256) ≤
      q * W / 2 ^ digestBits := by
  have hqh' : qh ≤ (2 : ℝ) ^ digestBits :=
    hqh.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hxs : 2 * (1 / 2 : ℝ) ^ (H0.slackOf digestBits + 1) + 2 / 2 ^ 256 ≤
      ((2 : ℝ) ^ digestBits)⁻¹ * (1 / 2 ^ 60) := by
    rcases slackOf_cases with ⟨hD, hG⟩ | ⟨hD, hG⟩ | ⟨hD, hG⟩ <;> rw [hG, hD] <;> norm_num
  have hNs : (N + 1) * (2 * (1 / 2 : ℝ) ^ (H0.slackOf digestBits + 1)) + 2 / 2 ^ 256 ≤
      2 * ((2 : ℝ) ^ digestBits)⁻¹ := by
    rcases slackOf_cases with ⟨hD, hG⟩ | ⟨hD, hG⟩ | ⟨hD, hG⟩ <;> rw [hG, hD] at hN ⊢ <;>
      norm_num at hN ⊢ <;> linarith
  rw [pow_succ] at hcheck
  exact small_real_core x qh q N ρ B c M W (2 ^ digestBits) ((1 / 2) ^ (H0.slackOf digestBits + 1)) (2 ^ 256)
    hx0 hxq (by positivity) hqh' hq hN0 hc hM hW (by positivity) hxs hNs hcheck

/-- The real inequality behind the closed form at the target of `D - 1` bits (`small_realW` at `W = 2`). -/
theorem small_realFF (x qh q N ρ B c M : ℝ) (hx0 : 0 ≤ x) (hxq : x ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hq : x + 1 ≤ q) (hN0 : 0 ≤ N) (hN : N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (hc : 0 ≤ c)
    (hM : 1 ≤ M)
    (hcheck : ρ + 2 ^ digestBits * B + (2 * M - 1) * qh / (M * 2 ^ (digestBits + 1)) + qh * c + 1 / 2 ^ 60 ≤ 2) :
    ρ * x / 2 ^ digestBits + x * B + (2 ^ digestBits)⁻¹ * (x * x / 2 * ((2 - 1 / M) / 2 ^ digestBits)) +
        x * (2 ^ digestBits)⁻¹ * (x * c) +
        ((x + N) + x * (2 ^ digestBits)⁻¹ * (x + N)) * (1 / 2) ^ (H0.slackOf digestBits + 1) +
        2 * (1 / 2) ^ (H0.slackOf digestBits + 1) + 2 * (q / 2 ^ 256) ≤
      q / 2 ^ (digestBits - 1) := by
  refine le_trans (small_realW x qh q N ρ B c M 2 hx0 hxq hqh hq hN0 hN hc hM le_rfl hcheck) (le_of_eq ?_)
  have h2 : (2 : ℝ) ^ digestBits = 2 * 2 ^ (digestBits - 1) := by exact_mod_cast two_pow_digestBits
  rw [h2]
  field_simp

/-- A budget over a power of two, in real form. -/
theorem budget_div_ofReal (q bits : ℕ) :
    (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((q : ℝ) / 2 ^ bits) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  push_cast
  norm_num

/-- `W q / 2^D` at `W = 2^(D - bits)` is the target `q / 2^bits`. -/
theorem ofReal_budget_bits (q bits D : ℕ) (hbits : bits ≤ D) :
    ENNReal.ofReal ((q : ℝ) * 2 ^ (D - bits) / 2 ^ D) = (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  have hW : (2 : ℝ) ^ D = 2 ^ bits * 2 ^ (D - bits) := by
    rw [← pow_add]
    congr 1
    omega
  rw [budget_div_ofReal, hW]
  congr 1
  field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The small-budget bound in closed form against `W q / 2^D`**, with the two cap terms of the scan
signer and the slack exponent `slackOf D` of the digest size. -/
theorem small_closeW (q qh : ℕ) (hq1 : 1 ≤ q) (hq' : q - keygenCost ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hN : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (ρ : ℝ) (hρ : 0 ≤ ρ) (B c : ℚ)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (W : ℝ) (hW : 2 ≤ W)
    (hcheck : ρ + 2 ^ digestBits * (B : ℝ) + (2 * (H0.scanM : ℝ) - 1) * (qh : ℝ) / ((H0.scanM : ℝ) * 2 ^ (digestBits + 1)) +
        qh * (c : ℝ) + 1 / 2 ^ 60 ≤ W) :
    smallMainFF ρ q B c + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ (H0.slackOf digestBits + 1) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤
      ENNReal.ofReal ((q : ℝ) * W / 2 ^ digestBits) := by
  set G := H0.slackOf digestBits with hG
  set q' := q - keygenCost with hq'def
  have hK : 1 ≤ keygenCost := one_le_keygenCostF
  have hq'1 : q' + 1 ≤ q := by omega
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hM : (1 : ℝ) ≤ (H0.scanM : ℝ) := by exact_mod_cast H0.scanM_pos
  have r1 : (q' : ℝ) ≤ qh := Nat.cast_le.mpr hq'
  have r2 : (qh : ℝ) ≤ 2 ^ (digestBits - 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hqh
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have r3 : (q' : ℝ) + 1 ≤ q := by
    have h := (Nat.cast_le (α := ℝ)).mpr hq'1
    rwa [Nat.cast_add, Nat.cast_one] at h
  have r4 : (signatureLimit : ℝ) ≤ 2 ^ (G - digestBits - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hN
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hreal := small_realW (q' : ℝ) qh q signatureLimit ρ B c (H0.scanM : ℝ) W (Nat.cast_nonneg _)
    r1 r2 r3 (Nat.cast_nonneg _) r4 hc' hM hW hcheck
  rw [← hG] at hreal
  have hr0 : (0 : ℝ) ≤ (2 - 1 / (H0.scanM : ℝ)) / 2 ^ digestBits := by
    apply div_nonneg _ (by positivity)
    have : 1 / (H0.scanM : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
    linarith
  have hnat : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => (ENNReal.ofReal_natCast n).symm
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by rw [ENNReal.ofReal_ofNat]
  have hhalf : (2 : ℝ≥0∞)⁻¹ ^ (G + 1) = ENNReal.ofReal ((1 / 2) ^ (G + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hq256 : (q : ℝ≥0∞) / 2 ^ 256 = ENNReal.ofReal (q / 2 ^ 256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_right
    (H0.lam_start_le_pow q' (G + 1) (by have := slackOf_digestBits.2; omega)) 2)) le_rfl) ?_
  have hC : ((Nat.choose q' 2 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((q' : ℝ) * q' / 2) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Nat.cast_choose_two]
    have h0 : (0 : ℝ) ≤ (q' : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold smallMainFF smallFailF
  rw [← hq'def]
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul' le_rfl (mul_le_mul' hC le_rfl))) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  rw [rateS_eqF, hhalf, hq256, ν_eq_ofReal, hnat q', hnat signatureLimit, h2]
  generalize (2 - 1 / (H0.scanM : ℝ)) / 2 ^ digestBits = r at hr0 hreal ⊢
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The small-budget bound in closed form at the target of `D - 1` bits** (`small_closeW` at `W = 2`). -/
theorem small_closeFF (q qh : ℕ) (hq1 : 1 ≤ q) (hq' : q - keygenCost ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hN : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (ρ : ℝ) (hρ : 0 ≤ ρ) (B c : ℚ)
    (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hcheck : ρ + 2 ^ digestBits * (B : ℝ) + (2 * (H0.scanM : ℝ) - 1) * (qh : ℝ) / ((H0.scanM : ℝ) * 2 ^ (digestBits + 1)) +
        qh * (c : ℝ) + 1 / 2 ^ 60 ≤ 2) :
    smallMainFF ρ q B c + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ (H0.slackOf digestBits + 1) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤
      (q : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) := by
  refine le_trans (small_closeW q qh hq1 hq' hqh hN ρ hρ B c hB hc 2 le_rfl hcheck) (le_of_eq ?_)
  have h := ofReal_budget_bits q (digestBits - 1) digestBits (Nat.sub_le _ _)
  rw [show digestBits - (digestBits - 1) = 1 by have := digestBits_pos; omega, pow_one] at h
  exact h

/-! ### The seed-free bound and the deterministic signer -/

section Close

open Completeness SeedModel Graph Assembly Reduce Internalize

set_option maxRecDepth 100000 in
/-- **Small budgets, seed-free win.** -/
theorem small_seedFree_boundF (hb : 0 < keptHeight topLayer) (adversary : Adversary) (hnr : adversary.NoRepeat) (q : ℕ)
    (steps : Message → Randomness) (hq : q < 2 ^ 256)
    (ρ : ℝ) (hN : Numeric ρ (((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits))
    (κ : ℚ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 2 - ρ + ((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ (κ : ℝ))
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρ / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ)) :
    Pr[Win | seedFreeExperiment (internalize adversary) q steps] ≤
      (smallMainFF ρ q B (κ * (cN / 2)) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost)) + smallFailF q * expectedFail := by
  refine le_trans (seedFree_le_exposeP adversary q steps) ?_
  set A := smallMainFF ρ q B (κ * (cN / 2)) +
    2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) with hA
  set C := smallFailF q with hC
  have hκ1R : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ1
  have hsample : ∀ parameterOutput fixed highs remaining prepared,
      prepared ∈ support (preparation parameterOutput fixed highs remaining) →
      ∀ known ∈ support (exposeR (aboveList (truncateHash parameterOutput) prepared.1)
        (knownOf (truncateHash parameterOutput) fixed)),
      Pr[HiddenReveal.StopOr RichWin | HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
          (erase (trace (richProgram (internalize adversary) q (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps)))) known prepared.2] ≤
        A + C * failMass (failSet prepared.1) := by
    intro parameterOutput fixed highs remaining prepared hprepared known hk
    refine le_trans (sample_boundF hb adversary hnr q hq parameterOutput fixed highs remaining steps prepared
      hprepared known hk ρ hN (κ : ℝ) hκ hκ1R B cN hfair hval hnear) (le_of_eq ?_)
    rw [hA, hC]
    unfold smallMainFF smallFailF
    rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.2 hκ0)]
    ring
  simp only [probEvent_bind_eq_tsum]
  refine le_trans (tsum_bound_le _ _ A C (fun parameterOutput => ∑' fixed, Pr[= fixed | ($ᵗ HiddenGraph.Table :
    ProbComp HiddenGraph.Table)] *
    ∑' highs, Pr[= highs | ($ᵗ CoordinateHighs : ProbComp CoordinateHighs)] *
    ∑' remaining, Pr[= remaining | ($ᵗ RemainingOutputs : ProbComp RemainingOutputs)] *
    ∑' prepared, Pr[= prepared | preparation parameterOutput fixed highs remaining] *
      failMass (failSet prepared.1)) fun parameterOutput _ => ?_) le_rfl
  refine tsum_bound_le _ _ A C _ fun fixed _ => ?_
  refine tsum_bound_le _ _ A C _ fun highs _ => ?_
  refine tsum_bound_le _ _ A C _ fun remaining _ => ?_
  refine tsum_bound_le _ _ A C _ fun prepared hprepared => ?_
  refine le_trans (tsum_bound_le _ _ A C (fun _ => failMass (failSet prepared.1))
    fun known hk => hsample parameterOutput fixed highs remaining prepared hprepared known hk) ?_
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' tsum_probOutput_le_one

/-- **Small budgets, deterministic signer**, with the expected share of failing indices below `2^-n`. -/
theorem det_smallF (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ)
    (hbound : HasHashQueryBound adversary q) (hq : q < 2 ^ 256)
    (ρ : ℝ) (hN : Numeric ρ (((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits))
    (κ : ℚ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 2 - ρ + ((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ (κ : ℝ))
    (B cN : ℚ)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : startExcessO (H0.wbarOf (q - keygenCost)) (ENNReal.ofReal (ρ / 2 ^ digestBits)) (q - keygenCost) ≤
      ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ))
    (n : ℕ) (hn : n ≤ 512) :
    forgeAdvantage adversary ≤
      smallMainFF ρ q B (κ * (cN / 2)) + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ n +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) := by
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary q hbound _ fun steps =>
    small_seedFree_boundF hb (Memo.memoAdv adversary) (Memo.memoAdv_noRepeat adversary) q steps hq ρ hN
      κ hκ0 hκ1 hκ B cN hfair hval hnear)
    (add_le_add ?_ le_rfl)
  rw [add_right_comm]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right (expectedFail_le_pow n hn) _)) le_rfl

end Close

/-! ### The rational check -/

/-! The definitions of this module that the certificates evaluate (`checkSmallFD`, and `checkSmallF` at
128 bits and 64 chains) are in `Checkers/Levels.lean` and `Checkers/Covers.lean`, which import no proof. -/

/-- **Soundness of the small-route check at digests of `D` bits and at most `v` chains.** -/
theorem checkSmallFD_sound {D v H b a N qh : ℕ} {ρ cthr B c : ℚ} (hD : digestBits = D) (hv : numChains ≤ v)
    (h : checkSmallFD D v H b a N qh ρ cthr B c = true) :
    Numeric (ρ : ℝ) ((qh : ℝ) / 2 ^ digestBits) ∧ qh ≤ 2 ^ (digestBits - 1) ∧
      N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2) ∧ (cthr : ℝ) ≤ (ρ : ℝ) / 2 ^ digestBits ∧
      0 ≤ B ∧ 0 ≤ c ∧
      (N : ℝ) / (2 ^ b * 2 ^ a) ≤ (ρ : ℝ) - 1 - (qh : ℝ) / 2 ^ digestBits ∧
      (ρ : ℝ) + 2 ^ digestBits * (B : ℝ) +
        (2 * (H0.scanMb H b : ℝ) - 1) * (qh : ℝ) / ((H0.scanMb H b : ℝ) * 2 ^ (digestBits + 1)) +
        (2 - (ρ : ℝ) + (qh : ℝ) / 2 ^ digestBits + (N : ℝ) / (2 ^ b * 2 ^ a)) * qh * (c : ℝ) + 1 / 2 ^ 60 ≤ 2 := by
  subst hD
  simp only [checkSmallFD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have r1 := (Rat.cast_le (K := ℝ)).mpr h1
  have r2 := (Rat.cast_le (K := ℝ)).mpr h2
  have r3 := (Rat.cast_le (K := ℝ)).mpr h3
  have r4 := (Rat.cast_le (K := ℝ)).mpr h4
  have r5 := (Rat.cast_le (K := ℝ)).mpr h5
  have r8 := (Rat.cast_le (K := ℝ)).mpr h8
  have r11 := (Rat.cast_le (K := ℝ)).mpr h11
  have r12 := (Rat.cast_le (K := ℝ)).mpr h12
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] at r1 r2 r3 r4 r5 r8 r11 r12
  exact ⟨Numeric.of_chainBound hv (by positivity) r1 r2 r3 r4 r5, h6, h7, r8, h9, h10, r11, r12⟩

/-- Soundness of the small-route check at 128 bits and 64 chains (`checkSmallFD_sound` through
`checkSmallFD_128`). -/
theorem checkSmallF_sound [Digest128] {H b a N qh : ℕ} {ρ cthr B c : ℚ}
    (h : checkSmallF H b a N qh ρ cthr B c = true) :
    Numeric (ρ : ℝ) ((qh : ℝ) / 2 ^ digestBits) ∧ qh ≤ 2 ^ (digestBits - 1) ∧ N ≤ 2 ^ 70 ∧ (cthr : ℝ) ≤ (ρ : ℝ) / 2 ^ digestBits ∧
      0 ≤ B ∧ 0 ≤ c ∧
      (N : ℝ) / (2 ^ b * 2 ^ a) ≤ (ρ : ℝ) - 1 - (qh : ℝ) / 2 ^ digestBits ∧
      (ρ : ℝ) + 2 ^ digestBits * (B : ℝ) + (2 * (H0.scanMb H b : ℝ) - 1) * (qh : ℝ) / ((H0.scanMb H b : ℝ) * 2 ^ (digestBits + 1)) +
        (2 - (ρ : ℝ) + (qh : ℝ) / 2 ^ digestBits + (N : ℝ) / (2 ^ b * 2 ^ a)) * qh * (c : ℝ) + 1 / 2 ^ 60 ≤ 2 := by
  rw [← checkSmallFD_128] at h
  obtain ⟨hnum, hqh, hN, hrest⟩ := checkSmallFD_sound Digest128.eq ChainsLe64.le h
  refine ⟨hnum, hqh, ?_, hrest⟩
  rw [Digest128.eq] at hN
  exact hN

/-! ### The small budgets from the check -/

set_option maxRecDepth 100000 in
/-- **Small budgets against `W q / 2^D`**, from the parts of a small-route check with the right-hand side
`W ≥ 2` (`checkSmallFD_sound`, and `checkSmallSD_sound` of `Certificates/ClosingBits.lean`) and the three
facts about the scan coin at the budget `q - keygenCost` (see `sample_boundF`). -/
theorem det_small_caseW (hb0 : 0 < keptHeight topLayer) (H b a N : ℕ)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (ha : forsHeight = a) (hN : signatureLimit = N)
    (qh : ℕ) (ρ cthr B cN : ℚ) (W : ℝ) (hW : 2 ≤ W)
    (hnum : Numeric (ρ : ℝ) ((qh : ℝ) / 2 ^ digestBits)) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hNs : N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (hcthr : (cthr : ℝ) ≤ (ρ : ℝ) / 2 ^ digestBits)
    (hB : 0 ≤ B) (hc : 0 ≤ cN / 2)
    (hpayR : (N : ℝ) / (2 ^ b * 2 ^ a) ≤ (ρ : ℝ) - 1 - (qh : ℝ) / 2 ^ digestBits)
    (hcheck : (ρ : ℝ) + 2 ^ digestBits * (B : ℝ) +
        (2 * (H0.scanMb H b : ℝ) - 1) * (qh : ℝ) / ((H0.scanMb H b : ℝ) * 2 ^ (digestBits + 1)) +
        (2 - (ρ : ℝ) + (qh : ℝ) / 2 ^ digestBits + (N : ℝ) / (2 ^ b * 2 ^ a)) * qh * ((cN / 2 : ℚ) : ℝ) +
        1 / 2 ^ 60 ≤ W)
    (q : ℕ) (hq1 : 1 ≤ q) (hq : q < 2 ^ 256) (hs : q - keygenCost ≤ qh)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : ∀ β : ℝ≥0∞, ENNReal.ofReal (cthr : ℝ) ≤ β →
      startExcessO (H0.wbarOf (q - keygenCost)) β (q - keygenCost) ≤ ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ))
    (adversary : Adversary) (hbound : HasHashQueryBound adversary q) :
    forgeAdvantage adversary ≤ ENNReal.ofReal ((q : ℝ) * W / 2 ^ digestBits) := by
  have hNs' : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2) := hN ▸ hNs
  set c : ℚ := cN / 2 with hcdef
  set κ : ℚ := 2 - ρ + (qh : ℚ) / 2 ^ digestBits + (N : ℚ) / (2 ^ b * 2 ^ a) with hκdef
  have hκR : (κ : ℝ) = 2 - (ρ : ℝ) + (qh : ℝ) / 2 ^ digestBits + (N : ℝ) / (2 ^ b * 2 ^ a) := by
    rw [hκdef]
    push_cast
    ring
  have hκ0 : 0 ≤ κ := by
    have hR : (0 : ℝ) ≤ (κ : ℝ) := by
      rw [hκR]
      have h1 : (ρ : ℝ) ≤ 2 := hnum.high
      have h2 : (0 : ℝ) ≤ (qh : ℝ) / 2 ^ digestBits := by positivity
      have h3 : (0 : ℝ) ≤ (N : ℝ) / (2 ^ b * 2 ^ a) := by positivity
      linarith
    exact_mod_cast hR
  have hκ1 : κ ≤ 1 := by
    have hR : (κ : ℝ) ≤ 1 := by
      rw [hκR]
      linarith
    exact_mod_cast hR
  have hc2 : (0 : ℚ) ≤ κ * c := mul_nonneg hκ0 hc
  have hMb : H0.scanMb H b = H0.scanM := by
    unfold H0.scanMb H0.scanM
    rw [hH, hb]
  have hcheck' : (ρ : ℝ) + 2 ^ digestBits * (B : ℝ) +
      (2 * (H0.scanM : ℝ) - 1) * (qh : ℝ) / ((H0.scanM : ℝ) * 2 ^ (digestBits + 1)) +
      qh * ((κ * c : ℚ) : ℝ) + 1 / 2 ^ 60 ≤ W := by
    rw [Rat.cast_mul, hκR, ← hMb]
    refine le_of_eq_of_le ?_ hcheck
    ring
  have hx : ((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits ≤ (qh : ℝ) / 2 ^ digestBits :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  have hnum' : Numeric (ρ : ℝ) (((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits) :=
    numeric_monoF hnum hx (by positivity)
  have hκq : 2 - (ρ : ℝ) + ((q - keygenCost : ℕ) : ℝ) / 2 ^ digestBits +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ (κ : ℝ) := by
    have he : (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) =
        (N : ℝ) / (2 ^ b * 2 ^ a) := by
      rw [hb, ha, hN]
      field_simp
    rw [hκR, he]
    linarith
  have hG := slackOf_digestBits
  refine le_trans (det_smallF hb0 adversary q hbound hq (ρ : ℝ) hnum' κ hκ0 hκ1 hκq B cN hfair
    (hval _ (ENNReal.ofReal_le_ofReal hcthr)) hnear (H0.slackOf digestBits + 1) (by omega)) ?_
  exact small_closeW q qh hq1 hs hqh hNs' (ρ : ℝ) (by linarith [hnum.low]) B (κ * c) hB hc2 W hW hcheck'

/-- **Small budgets at digests of `D` bits and at most `v` chains**, from the check `checkSmallFD` and the
three facts the small route uses of the Poisson table and of its two options at the budget
`q - keygenCost`: the scan coin is fair (`H0.fair_of_rateD`), the one-coin H-term is at most `B` at every
base above `cthr` (`H0.startExcessO_le_optD`), and the near H-term is at most `cN` (`H0.hNearOf_leD`). This
is the small case of the two-route closing theorem (`det_bitsFHD`, `Certificates/Closing.lean`). -/
theorem det_small_caseD (hb0 : 0 < keptHeight topLayer) (D v H b a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (ha : forsHeight = a) (hN : signatureLimit = N)
    (qh : ℕ) (ρ cthr B cN : ℚ)
    (hsmall : checkSmallFD D v H b a N qh ρ cthr B (cN / 2) = true)
    (q : ℕ) (hq1 : 1 ≤ q) (hq : q < 2 ^ 256) (hs : q - keygenCost ≤ qh)
    (hfair : (q - keygenCost) + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) + (2 * H0.scanM - 1) ≤
      2 ^ digestBits)
    (hval : ∀ β : ℝ≥0∞, ENNReal.ofReal (cthr : ℝ) ≤ β →
      startExcessO (H0.wbarOf (q - keygenCost)) β (q - keygenCost) ≤ ENNReal.ofReal (B : ℝ))
    (hnear : startNearF (H0.wbarOf (q - keygenCost)) (q - keygenCost) ≤ ENNReal.ofReal (cN : ℝ))
    (adversary : Adversary) (hbound : HasHashQueryBound adversary q) :
    forgeAdvantage adversary ≤ (q : ℝ≥0∞) / ((2 ^ (D - 1) : ℕ) : ℝ≥0∞) := by
  obtain ⟨hnum, hqh, hNs, hcthr, hB, hc, hpayR, hcheck⟩ := checkSmallFD_sound hD hv hsmall
  subst hD
  refine le_trans (det_small_caseW hb0 H b a N hH hb ha hN qh ρ cthr B cN 2 le_rfl hnum hqh hNs hcthr hB hc
    hpayR hcheck q hq1 hq hs hfair hval hnear adversary hbound) (le_of_eq ?_)
  have h := ofReal_budget_bits q (digestBits - 1) digestBits (Nat.sub_le _ _)
  rw [show digestBits - (digestBits - 1) = 1 by have := digestBits_pos; omega, pow_one] at h
  exact h

end FORS.Security.ForsPotential
