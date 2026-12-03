import FORS.SWRoute.Interface

/-! **The SW route's rational checks and their real meaning.** `checkNumSW` is the rational form of
`SWNumeric` at the right end `x_b = q_b / 2^128` of an entry, with the contact coefficient
`c_U = N / (2^b 2^a) + q_b 2^b E_n / 2^a`; `swMainQ` is the entry's main inequality

  `satUp(ρ, x_a) + q_b B_c + δ q_b B_n + coin(q_b) + (q_b + K + N) / 2^200 ≤ 2 x_a + K / 2^127`.

`satUp ρ x - 2 x` decreases in `x` (`ρ ≤ 2`) and every other term grows, so the check at the ends of
`[q_a, q_b]` gives the route's inequality at every budget of the entry (`sw_entry_real`). -/

namespace FORS.Security.SWRoute

open HiddenDebt

/-! ### Rational side conditions -/

/-! The definitions of this module that the certificates evaluate (`satUpQ`, `coinQ`, `cUQ`, `checkNumSW`,
`swMainQ`) are in `Checkers/SWRoute.lean`, which imports no proof. -/

theorem checkNumSW_sound {ρ β δ x cU : ℚ} (h : checkNumSW ρ β δ x cU = true) :
    SWNumeric (ρ : ℝ) (β : ℝ) (δ : ℝ) (x : ℝ) (cU : ℝ) := by
  simp only [checkNumSW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  have c : ∀ {u v : ℚ}, u ≤ v → (u : ℝ) ≤ (v : ℝ) := fun h => by exact_mod_cast h
  have r1 := c h1; have r2 := c h2; have r3 := c h3; have r4 := c h4; have r5 := c h5; have r6 := c h6
  have r7 := c h7; have r8 := c h8; have r9 := c h9; have r10 := c h10; have r11 := c h11; have r12 := c h12
  have r13 := c h13; have r14 := c h14; have r15 := c h15; have r16 := c h16
  push_cast at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩

/-! ### The real form of an entry -/

/-- **One entry in reals.** At every budget `q ∈ [qa, qb]`, the route's terms fit: the saturation
bound at `x = q / 2^128`, `q` times the cover and near bounds, the coin and the slack are at most
`(q + K) / 2^127`. -/
theorem sw_entry_real (q qa qb K N ρ δ BC BN XC XN : ℝ) (hqa : qa ≤ q) (hqb : q ≤ qb) (hqa0 : 0 ≤ qa)
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (hδ : 0 ≤ δ) (hXC : XC ≤ BC) (hXN : XN ≤ BN) (hXC0 : 0 ≤ XC) (hXN0 : 0 ≤ XN)
    (coin coinB : ℝ) (hcoin : coin ≤ coinB) (Pb : ℝ) (hPb : 0 ≤ Pb)
    (hmain : satUp ρ (qa / 2 ^ 128) + qb * BC + δ * (qb * BN) + coinB + qb / 2 ^ 128 * Pb + (qb + K + N) / 2 ^ 200 ≤
      2 * (qa / 2 ^ 128) + K / 2 ^ 127) :
    satUp ρ (q / 2 ^ 128) + q * XC + δ * (q * XN) + coin + q / 2 ^ 128 * Pb + (q + K + N) / 2 ^ 200 ≤
      (q + K) / 2 ^ 127 := by
  have hq0 : 0 ≤ q := le_trans hqa0 hqa
  -- `satUp ρ x - 2 x` decreases in `x`
  have hsat : satUp ρ (q / 2 ^ 128) - 2 * (q / 2 ^ 128) ≤ satUp ρ (qa / 2 ^ 128) - 2 * (qa / 2 ^ 128) := by
    unfold satUp
    have hx : qa / 2 ^ 128 ≤ q / 2 ^ 128 := by gcongr
    have hxa : 0 ≤ qa / (2 : ℝ) ^ 128 := by positivity
    have hρρ : 0 ≤ ρ * (ρ - 1) := by nlinarith
    have hsq : (qa / 2 ^ 128) ^ 2 ≤ (q / (2 : ℝ) ^ 128) ^ 2 := by gcongr
    nlinarith
  have h1 : q * XC ≤ qb * BC := mul_le_mul hqb hXC hXC0 (by linarith)
  have h2 : δ * (q * XN) ≤ δ * (qb * BN) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hqb hXN hXN0 (by linarith)) hδ
  have h3 : (q + K + N) / 2 ^ 200 ≤ (qb + K + N) / 2 ^ 200 := by gcongr
  have h4 : q / 2 ^ 128 * Pb ≤ qb / 2 ^ 128 * Pb := by gcongr
  have e : (q + K) / (2 : ℝ) ^ 127 = 2 * (q / 2 ^ 128) + K / 2 ^ 127 := by ring
  rw [e]
  linarith

end FORS.Security.SWRoute
