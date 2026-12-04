import FORS.CoverBound.HTermOptionJ
import FORS.LargeBudget.Route

/-! FORS split-bound covers at the survival-weighted baseline `baselineW` (thresholds `betaWQD`): a
successful cover check bounds the large-route term at every budget it covers. The checkers are those of
`Checkers/Levels.lean` at the digest size of the parameter set, `D = digestBits` (`checkCoverWD digestBits`;
a theorem with a numeral `D` and `hD : digestBits = D` starts with `subst hD`): `2^D` is the number of
randomizers and the unit of a budget, and the slack term is `(q + K + N) / 2^(slackOf D)`. At
16 bytes they are the checkers of `Checkers/Covers.lean`; the lemmas on the rate and on the options are
restated for those (`fair_of_rate`, `rate_le_tableF`, `startExcessO_le_opt`). -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.H0 FORS.Base.Domination

/-! The definitions of this module that the certificates evaluate (`EntryF`, `CoverW`, `scanMb`, `lmaxB`,
`denBD`, `checkRateD`, `checkEntryFD`, `chainFD`, `checkCoverWD`, and their forms at 128 bits) are in
`Checkers/Covers.lean` and `Checkers/Levels.lean`, which import no proof. -/

theorem chainFD_sound (D K N qtop : ℕ) (opts : List Opt) : ∀ (cover : List EntryF) (last : ℕ),
    chainFD D K N qtop opts last cover = true →
      ∀ q, last ≤ q → q ≤ qtop → ∃ e ∈ cover, e.1 ≤ q ∧ q ≤ e.2.1 ∧ checkEntryFD D K N opts e = true
  | [], last, h, q, hq, hq' => by
      simp only [chainFD, decide_eq_true_eq] at h
      omega
  | e :: rest, last, h, q, hq, hq' => by
      simp only [chainFD, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he1, he2⟩, hrest⟩ := h
      by_cases hle : q ≤ e.2.1
      · exact ⟨e, List.mem_cons_self .., by omega, hle, he2⟩
      · obtain ⟨e', he', h1, h2, h3⟩ := chainFD_sound D K N qtop opts rest _ hrest q (by omega) hq'
        exact ⟨e', List.mem_cons_of_mem _ he', h1, h2, h3⟩

theorem checkEntryFD_sound {D K N : ℕ} {opts : List Opt} {e : EntryF} (h : checkEntryFD D K N opts e = true) :
    ∃ o ∈ opts, 2 * e.2.1 ≤ 2 ^ D ∧ o.cthr ≤ ForsPotential.betaWQD D e.2.1 ∧
      (e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
        ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1) := by
  unfold checkEntryFD at h
  rcases hget : opts[e.2.2]? with _ | o
  · rw [hget] at h; exact absurd h (by simp)
  · rw [hget] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨o, List.mem_of_getElem? hget, h.1.1, h.1.2, h.2⟩

theorem scanMb_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) : scanMb H b = scanM := by
  unfold scanMb scanM; rw [hH, hb]

theorem lmaxB_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) : lmaxB H b q = LmaxOf q := by
  unfold lmaxB LmaxOf; rw [scanMb_eq H b hH hb]

theorem denBD_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) :
    denBD digestBits H b q = denOf q := by
  unfold denBD denOf; rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb]

/-- The fair-rate condition of the scan coin at every budget of a checked table. -/
theorem fair_of_rateD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkRateD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h := ht.1
  rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb] at h
  exact fair_cond_mono hq h

/-- The creation rate of the scan signer is below the table rate for every budget `q ≤ qtop`. -/
theorem rate_le_tableFD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    (signatureLimit : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarOf q).toReal / 2 ^ b ≤ (t.mu : ℝ) := by
  have hfq := fair_of_rateD H b N qtop t ht hH hb q hq
  have hft := fair_of_rateD H b N qtop t ht hH hb qtop le_rfl
  simp only [checkRateD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ht.2
  rw [scanMb_eq H b hH hb, denBD_eq H b hH hb] at h2
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h2'
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hDt : (0 : ℝ) < (denOf qtop : ℝ) := by
    have : 0 < denOf qtop := by unfold denOf; have := scanM_pos; omega
    exact_mod_cast this
  have hDq : (denOf qtop : ℝ) ≤ (denOf q : ℝ) := by exact_mod_cast denOf_anti hq
  have hcast : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
  rw [hcast] at h2'
  rw [landing_mul_wbar q hfq, hN]
  have hq' : (q : ℝ) ≤ (qtop : ℝ) := by exact_mod_cast hq
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hkey : (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) ≤
      (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ)) := by
    have h1 : (2 - 1 / (scanM : ℝ)) / (denOf q : ℝ) ≤ (2 - 1 / (scanM : ℝ)) / (denOf qtop : ℝ) :=
      div_le_div_of_nonneg_left (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith) hDt hDq
    calc (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) ≤ (qtop : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf qtop : ℝ)) := by
          apply mul_le_mul hq' h1 _ (by positivity)
          apply div_nonneg _ (by linarith)
          rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
      _ = _ := by
          have hM0 : (scanM : ℝ) ≠ 0 := by linarith
          field_simp
  calc (N : ℝ) / 2 ^ b + (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) / 2 ^ b
      ≤ (N : ℝ) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ)) / 2 ^ b := by gcongr
    _ = (N : ℝ) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ) * 2 ^ b) := by
        rw [div_div]
    _ ≤ _ := h2'

/-- **A checked table and option bound the one-coin FORS H-term** at every budget `q ≤ qtop` and
every base `β ≥ cthr`. -/
theorem startExcessO_le_optD (H b k a N qtop : ℕ) (t : PoisT) (o : Opt)
    (hr : checkRateD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (ho : checkOptD digestBits H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessO (wbarOf q) β q ≤ ENNReal.ofReal (o.B : ℝ) := by
  have h := hTermO_le_opt hH hb hk ha t o ht ho (wbarOf q) landing
    (wbar_le_one q (fair_of_rateD H b N qtop t hr hH hb q hq)) ForsPotential.landing_le_one
    signatureLimit q (rate_le_tableFD H b N qtop t hr hH hb hN q hq) β hβc
  exact h

/-! At 16 bytes, for the checkers of `Checkers/Covers.lean` (the survival-weighted route and its
certificates are stated with them). -/

section At128

variable [Digest128]

theorem checkRateD_digestBits (H b N qtop : ℕ) (t : PoisT) :
    checkRateD digestBits H b N qtop t = checkRate H b N qtop t := by
  rw [Digest128.eq, checkRateD_128]

theorem checkOptD_digestBits (H b k a : ℕ) (t : PoisT) (o : Opt) :
    checkOptD digestBits H b k a t o = checkOpt H b k a t o := by
  rw [Digest128.eq, checkOptD_128]

/-- The fair-rate condition of the scan coin at every budget of a checked table. -/
theorem fair_of_rate (H b N qtop : ℕ) (t : PoisT) (ht : checkRate H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits :=
  fair_of_rateD H b N qtop t ((checkRateD_digestBits H b N qtop t).trans ht) hH hb q hq

/-- The creation rate of the scan signer is below the table rate for every budget `q ≤ qtop`. -/
theorem rate_le_tableF (H b N qtop : ℕ) (t : PoisT) (ht : checkRate H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    (signatureLimit : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarOf q).toReal / 2 ^ b ≤ (t.mu : ℝ) :=
  rate_le_tableFD H b N qtop t ((checkRateD_digestBits H b N qtop t).trans ht) hH hb hN q hq

/-- **A checked table and option bound the one-coin FORS H-term** at every budget `q ≤ qtop` and
every base `β ≥ cthr`. -/
theorem startExcessO_le_opt (H b k a N qtop : ℕ) (t : PoisT) (o : Opt) (hr : checkRate H b N qtop t = true)
    (ht : checkPT t = true)
    (ho : checkOpt H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessO (wbarOf q) β q ≤ ENNReal.ofReal (o.B : ℝ) :=
  startExcessO_le_optD H b k a N qtop t o ((checkRateD_digestBits H b N qtop t).trans hr) ht
    ((checkOptD_digestBits H b k a t o).trans ho) hH hb hk ha hN q hq β hβc

end At128

/-- The real form of `1 - budget 0 q`. -/
theorem one_sub_budget_eq (q : ℕ) : 1 - HiddenDebt.budget 0 q =
    ENNReal.ofReal (1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) := by
  unfold HiddenDebt.budget HiddenDebt.spaceReal
  rw [Nat.cast_zero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _)]

/-- The bound for one checked entry, for any H-term `X` below the bound of the entry's option. -/
theorem bound_of_entryX (K N : ℕ) (opts : List Opt) (hB : ∀ o ∈ opts, 0 ≤ o.B)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N) (e : EntryF)
    (he : checkEntryFD digestBits K N opts e = true) (q : ℕ) (hqa : e.1 ≤ q) (hqb : q ≤ e.2.1) (X : ℝ≥0∞)
    (hX : ∀ o ∈ opts, ENNReal.ofReal (o.cthr : ℝ) ≤ HiddenDebt.baselineW q → X ≤ ENNReal.ofReal (o.B : ℝ)) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * X +
        ((q + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  obtain ⟨o, ho, hqb2, hcthr, hmain⟩ := checkEntryFD_sound he
  obtain ⟨qa, qb, j⟩ := e
  dsimp only at hqa hqb hqb2 hcthr hmain
  set G := slackOf digestBits with hG
  have h2D := two_pow_digestBits
  have h2Dr := two_pow_digestBits_real
  have hq127 : q ≤ 2 ^ (digestBits - 1) := by omega
  have hB0 : (0 : ℝ) ≤ (o.B : ℝ) := by exact_mod_cast hB o ho
  have hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ HiddenDebt.baselineW q :=
    le_trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcthr)) (ForsPotential.baselineW_geD q qb hqb)
  have hH : X ≤ ENNReal.ofReal (o.B : ℝ) := hX o ho hβc
  have hmainR : (qb : ℝ) * (o.B : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2)) + ((qb : ℝ) + (K : ℝ) + N) / 2 ^ G ≤
      ((qa : ℝ) / 2 ^ digestBits) ^ 2 + (K : ℝ) / 2 ^ (digestBits - 1) := by
    have := (Rat.cast_le (K := ℝ)).mpr hmain
    push_cast at this
    norm_num
    linarith
  have hfinal := final_real G (q : ℝ) (qa : ℝ) (qb : ℝ) (K : ℝ) (N : ℝ) (o.B : ℝ) (1 / 2) 1
    (by exact_mod_cast hqa) (by exact_mod_cast hqb) (Nat.cast_nonneg _) hB0 (by norm_num) (by norm_num)
    (by norm_num) hmainR
  rw [mul_one] at hfinal
  rw [hK, hN]
  have hslackE : ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G =
      ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ G) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ← inv_pow, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hrhs : ((q + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) = ENNReal.ofReal (((q : ℝ) + K) / 2 ^ (digestBits - 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hqE : (q : ℝ≥0∞) * ENNReal.ofReal (o.B : ℝ) = ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbud0 : 0 ≤ 1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2 := by
    have hq' : (q : ℝ) ≤ 2 ^ (digestBits - 1) := by exact_mod_cast hq127
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < 2 ^ (digestBits - 1) := by positivity
    have h0 : 0 ≤ ((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0) := by
      apply div_nonneg <;> linarith
    have h1 : ((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    nlinarith
  calc 1 - HiddenDebt.budget 0 q + (q : ℝ≥0∞) * X +
        ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G
      ≤ ENNReal.ofReal (1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) +
          ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) +
          ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ G) := by
        rw [one_sub_budget_eq, hslackE, ← hqE]
        gcongr
    _ = ENNReal.ofReal ((1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) +
          (q : ℝ) * (o.B : ℝ) + ((q : ℝ) + K + N) / 2 ^ G) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hbud0 (by positivity)]
    _ ≤ ENNReal.ofReal (((q : ℝ) + K) / 2 ^ (digestBits - 1)) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := hrhs.symm

/-- The bound for one checked entry. -/
theorem bound_of_entryFD (H b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt)
    (hr : checkRateD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (hopts : ∀ o ∈ opts, checkOptD digestBits H b k a t o = true) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a) (hK : Prefix.keygenHashCost = K)
    (hN : signatureLimit = N) (e : EntryF) (he : checkEntryFD digestBits K N opts e = true) (q : ℕ)
    (hqa : e.1 ≤ q) (hqb : q ≤ e.2.1) (hqt : q ≤ qtop) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q) (HiddenDebt.baselineW q) q +
        ((q + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) :=
  bound_of_entryX K N opts (fun o ho => opt_B_nonneg (hopts o ho)) hK hN e he q hqa hqb _ fun o ho hβc =>
    startExcessO_le_optD H b k a N qtop t o hr ht (hopts o ho) hH hb hk ha hN q hqt _ hβc

/-- **The one-coin FORS H-term bound at the weighted baseline from a cover certificate**, for every
budget `qstart ≤ q' ≤ qtop`. -/
theorem h0W_bound_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverWD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N) (q' : ℕ) (hq0 : qstart ≤ q')
    (hq : q' ≤ cover.qtop) :
    (1 - HiddenDebt.budget 0 q') +
        (q' : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q') (HiddenDebt.baselineW q') q' +
        ((q' + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q' + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  simp only [checkCoverWD, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨⟨hr, ht⟩, hopts⟩, hchain⟩ := hcov
  obtain ⟨e, -, h1, h2, h3⟩ :=
    chainFD_sound digestBits K N cover.qtop cover.opts cover.entries qstart hchain q' hq0 hq
  exact bound_of_entryFD H b k a K N cover.qtop cover.tab cover.opts hr ht hopts hH hb hk ha hK hN e h3 q'
    h1 h2 hq

/-- The fair-rate condition of the scan coin at every budget of a cover. -/
theorem fair_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverWD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (q' : ℕ) (hq : q' ≤ cover.qtop) :
    q' + 2 ^ 32 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkCoverWD, Bool.and_eq_true, List.all_eq_true] at hcov
  exact fair_of_rateD H b N cover.qtop cover.tab hcov.1.1.1 hH hb q' hq

end FORS.Security.H0
