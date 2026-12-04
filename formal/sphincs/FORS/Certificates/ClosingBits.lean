import FORS.SmallBudget.Closing
import FORS.LargeBudget.Covers
import FORS.CoverBound.NearOption
import FORS.Checkers.Levels

/-! **Fewer bits from the small route alone**, at a digest of `D` bits and at most `v` chains. A target of
`bits ≤ D - 1` bits only constrains the budgets `q < 2^bits`: above, `q / 2^bits ≥ 1` bounds every
probability. So one small-route check at `qh ≥ 2^bits - 1` covers every budget, with the closed form of
`det_smallF` compared with `q / 2^bits` instead of `q / 2^(D - 1)`: the rational check `checkSmallSD` is
`checkSmallFD` with the right-hand side `2^(D - bits)` in place of `2` (`det_bitsSD`). At 128 bits and 64
chains the check is `checkSmallS` (`det_bitsS`). -/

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

/-! ### The closed form against `q / 2^bits` -/

/-- The right-hand side `2^(D - bits)` of the check is at least 2. -/
theorem two_le_bitsRhs {bits : ℕ} (hbits : bits ≤ digestBits - 1) : (2 : ℝ) ≤ 2 ^ (digestBits - bits) := by
  have := digestBits_pos
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (digestBits - bits) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The real inequality behind the closed form, at `bits ≤ D - 1` bits: `small_realW` with the right-hand
side `2^(D - bits)` of the check, the slack exponent being that of the digest size. -/
theorem small_realS (bits : ℕ) (hbits : bits ≤ digestBits - 1) (x qh q N ρ B c M : ℝ) (hx0 : 0 ≤ x)
    (hxq : x ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1)) (hq : x + 1 ≤ q) (hN0 : 0 ≤ N)
    (hN : N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (hc : 0 ≤ c) (hM : 1 ≤ M)
    (hcheck : ρ + 2 ^ digestBits * B + (2 * M - 1) * qh / (M * 2 ^ (digestBits + 1)) + qh * c + 1 / 2 ^ 60 ≤
      2 ^ (digestBits - bits)) :
    ρ * x / 2 ^ digestBits + x * B + (2 ^ digestBits)⁻¹ * (x * x / 2 * ((2 - 1 / M) / 2 ^ digestBits)) +
        x * (2 ^ digestBits)⁻¹ * (x * c) +
        ((x + N) + x * (2 ^ digestBits)⁻¹ * (x + N)) * (1 / 2) ^ (H0.slackOf digestBits + 1) +
        2 * (1 / 2) ^ (H0.slackOf digestBits + 1) + 2 * (q / 2 ^ 256) ≤
      q / 2 ^ bits := by
  refine le_trans (small_realW x qh q N ρ B c M (2 ^ (digestBits - bits)) hx0 hxq hqh hq hN0 hN hc hM
    (two_le_bitsRhs hbits) hcheck) (le_of_eq ?_)
  have hW : (2 : ℝ) ^ digestBits = 2 ^ bits * 2 ^ (digestBits - bits) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hW]
  field_simp

/-- **The small-budget bound in closed form against `q / 2^bits`.** -/
theorem small_closeS (bits : ℕ) (hbits : bits ≤ digestBits - 1) (q qh : ℕ) (hq1 : 1 ≤ q)
    (hq' : q - keygenCost ≤ qh) (hqh : qh ≤ 2 ^ (digestBits - 1))
    (hN : signatureLimit ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2)) (ρ : ℝ) (hρ : 0 ≤ ρ) (B c : ℚ)
    (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hcheck : ρ + 2 ^ digestBits * (B : ℝ) +
        (2 * (H0.scanM : ℝ) - 1) * (qh : ℝ) / ((H0.scanM : ℝ) * 2 ^ (digestBits + 1)) +
        qh * (c : ℝ) + 1 / 2 ^ 60 ≤ 2 ^ (digestBits - bits)) :
    smallMainFF ρ q B c + smallFailF q * (2 : ℝ≥0∞)⁻¹ ^ (H0.slackOf digestBits + 1) +
        2 * lam (H0.LmaxOf (q - keygenCost)) 0 (q - keygenCost) + 2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤
      (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) :=
  le_trans (small_closeW q qh hq1 hq' hqh hN ρ hρ B c hB hc (2 ^ (digestBits - bits)) (two_le_bitsRhs hbits)
    hcheck) (le_of_eq (ofReal_budget_bits q bits digestBits (hbits.trans (Nat.sub_le _ _))))

/-! ### The rational check -/

/-! The definitions of this module that the certificates evaluate (`checkSmallSD`, and `checkSmallS` at 128
bits and 64 chains) are in `Checkers/Levels.lean` and `Checkers/Covers.lean`, which import no proof. -/

/-- **Soundness of the small-route check at `bits` bits, digests of `D` bits and at most `v` chains.** -/
theorem checkSmallSD_sound {D v H b a N qh bits : ℕ} {ρ cthr B c : ℚ} (hD : digestBits = D)
    (hv : numChains ≤ v) (h : checkSmallSD D v H b a N qh bits ρ cthr B c = true) :
    bits ≤ digestBits - 1 ∧ 2 ^ bits ≤ qh + 1 ∧
    Numeric (ρ : ℝ) ((qh : ℝ) / 2 ^ digestBits) ∧ qh ≤ 2 ^ (digestBits - 1) ∧
      N ≤ 2 ^ (H0.slackOf digestBits - digestBits - 2) ∧ (cthr : ℝ) ≤ (ρ : ℝ) / 2 ^ digestBits ∧
      0 ≤ B ∧ 0 ≤ c ∧
      (N : ℝ) / (2 ^ b * 2 ^ a) ≤ (ρ : ℝ) - 1 - (qh : ℝ) / 2 ^ digestBits ∧
      (ρ : ℝ) + 2 ^ digestBits * (B : ℝ) +
        (2 * (H0.scanMb H b : ℝ) - 1) * (qh : ℝ) / ((H0.scanMb H b : ℝ) * 2 ^ (digestBits + 1)) +
        (2 - (ρ : ℝ) + (qh : ℝ) / 2 ^ digestBits + (N : ℝ) / (2 ^ b * 2 ^ a)) * qh * (c : ℝ) + 1 / 2 ^ 60 ≤
          2 ^ (digestBits - bits) := by
  subst hD
  simp only [checkSmallSD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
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
  exact ⟨hb0, hb1, Numeric.of_chainBound hv (by positivity) r1 r2 r3 r4 r5, h6, h7, r8, h9, h10, r11, r12⟩

/-! ### The deterministic signer at `bits` bits -/

set_option maxRecDepth 100000 in
/-- **`bits` bits for the deterministic signer at digests of `D` bits and at most `v` chains,
`bits ≤ D - 1`,** from one small-route check at a right end `qh ≥ 2^bits - 1` (with a table whose rate is
checked at `qh`): every budget `q < 2^bits` is a small budget, and a larger budget bounds nothing. The
generated proofs of the levels of 159 and 191 bits apply it at `(D, v)` = (160, 80), (160, 40), (192, 96),
(192, 48) for their targets of 127 and 159 bits. -/
theorem det_bitsSD (hb0 : 0 < keptHeight topLayer) (D v H b k a N bits : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRateD D H b N qh t = true) (ho : H0.checkOptD D H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallSD D v H b a N qh bits ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true) :
    HasClassicalSecurityBits bits := by
  obtain ⟨hbits, hqh1, hnum, hqh, hNs, hcthr, hB, hc, hpayR, hcheck⟩ := checkSmallSD_sound hD hv hsmall
  subst hD
  intro q hq1 adversary hbound
  by_cases hbig : 2 ^ bits ≤ q
  · refine le_trans probEvent_le_one ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hbig
  have hqb : q < 2 ^ bits := Nat.lt_of_not_le hbig
  have hq256 : q < 2 ^ 256 :=
    hqb.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := digestBits_le; omega))
  have hs : q - keygenCost ≤ qh := by omega
  refine le_trans (det_small_caseW hb0 H b a N hH hb ha hN qh ρ o.cthr o.B (2 ^ b * on.En)
    (2 ^ (digestBits - bits)) (two_le_bitsRhs hbits) hnum hqh hNs hcthr hB hc hpayR hcheck q hq1 hq256 hs
    (H0.fair_of_rateD H b N qh t hrt hH hb _ hs)
    (fun β hβ => H0.startExcessO_le_optD H b k a N qh t o hrt hpt ho hH hb hk ha hN _ hs β hβ)
    (H0.hNearOf_leD H b k a N qh hH hb hk ha hN t on hrt hpt hon _ hs) adversary hbound)
    (le_of_eq (ofReal_budget_bits q bits digestBits (hbits.trans (Nat.sub_le _ _))))

/-- **`bits` bits for the deterministic signer at 16 bytes, `bits ≤ 127`**: `det_bitsSD` at 128 bits and 64
chains, the checks being those of `Checkers/Covers.lean` (`checkRateD_128`, `checkOptD_128`,
`checkSmallSD_128`). -/
theorem det_bitsS128 [Digest128] (hb0 : 0 < keptHeight topLayer) (H b k a N bits : ℕ) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRate H b N qh t = true) (ho : H0.checkOpt H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallS H b a N qh bits ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true) :
    HasClassicalSecurityBits bits :=
  det_bitsSD hb0 128 64 H b k a N bits Digest128.eq ChainsLe64.le hH hb hk ha hN qh ρ t o on hpt
    (by rw [H0.checkRateD_128]; exact hrt) (by rw [H0.checkOptD_128]; exact ho) hon
    (by rw [checkSmallSD_128]; exact hsmall)

/-- **`bits` bits for the deterministic signer at 16 bytes** (`det_bitsS128`), in the form the generated
proofs apply to an instance: conditional on `digestBits = 128`, which the instance decides (see
`det_bitsFH`). -/
theorem det_bitsS (hb0 : 0 < keptHeight topLayer) (H b k a N bits : ℕ) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRate H b N qh t = true) (ho : H0.checkOpt H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallS H b a N qh bits ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true)  :
    if digestBits = 128 then HasClassicalSecurityBits bits else True := by
  split
  · rename_i hD
    haveI : Digest128 := ⟨hD⟩
    exact det_bitsS128 hb0 H b k a N bits hH hb hk ha hN qh ρ t o on hpt hrt ho hon hsmall
  · trivial

end FORS.Security.ForsPotential
