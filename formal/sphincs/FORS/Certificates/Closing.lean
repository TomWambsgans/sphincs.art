import FORS.SmallBudget.Closing
import FORS.LargeBudget.HeavyRoute
import FORS.Checkers.Levels

/-! **The certificate of the large route with one heavy message, and the closing of the two routes.** The
heavy coin `wbarH q` pays the rate at `q / 2` cached digests (`fair_ofH`); a heavy cover (`checkCoverHD`) is
a light cover checked with `N + 1` signatures and the heavy coin, and bounds the large-route term with the
spare slot (`startExcessH`) at every budget it covers. A chain of light covers followed by heavy covers
(`checkCoversHD`) gives the deterministic signer at `D - 1` bits for digests of `D` bits (`det_bitsFHD`:
127, 159 and 191 bits at 16, 20 and 24 bytes); `det_bitsFH` is its form at 128 bits, for the checkers of
`Checkers/Covers.lean`. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice ForsPotential FORS.Base.H0 FORS.Base.Domination

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

/-! ### The checker -/

/-! The definitions of this module that the certificates evaluate (`denHBD`, `checkRateHD`, `checkCoverHD`,
`checkCoversHeavyD`, `checkCoversHD`, and their forms at 128 bits) are in `Checkers/Levels.lean` and
`Checkers/Covers.lean`, which import no proof. -/

/-! ### The heavy coin -/

/-- The mass that the group of a message keeps on the identity, times `2^D`, with at most `q / 2`
cached digests. -/
def denH (q : ℕ) : ℕ := 2 ^ digestBits - (q / 2 + (scanM - 1) * LmaxOf q)

/-- Coin probability of the scan signer with one heavy message at budget `q` (with `Cmax = q / 2`,
`Lmax = LmaxOf q`). -/
noncomputable def wbarH (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 * (scanM : ℝ) - 1) / (denH q : ℝ))

/-- **The coin of the scan signer is fair for any cap `C` on the cached digests and `L` on the landed
pairs** whose identity mass pays it. -/
theorem fair_gen (C L : ℕ) (hq : C + (scanM - 1) * L + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    FairS (ENNReal.ofReal ((2 * (scanM : ℝ) - 1) / ((2 ^ digestBits - (C + (scanM - 1) * L) : ℕ) : ℝ))) C L := by
  set den : ℕ := 2 ^ digestBits - (C + (scanM - 1) * L) with hdendef
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hD : den + (C + (scanM - 1) * L) = 2 ^ digestBits := by omega
  have hDge : 2 * scanM - 1 ≤ den := by omega
  have hDpos : (0 : ℝ) < (den : ℝ) := by
    have : 0 < den := by have := scanM_pos; omega
    exact_mod_cast this
  have hDr : (den : ℝ) = 2 ^ digestBits - ((C : ℝ) + ((scanM : ℝ) - 1) * (L : ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hD
    push_cast [Nat.cast_sub scanM_pos] at h
    linarith
  have hDger : 2 * (scanM : ℝ) - 1 ≤ (den : ℝ) := by
    have h : ((2 * scanM - 1 : ℕ) : ℝ) ≤ (den : ℝ) := by exact_mod_cast hDge
    have h2 : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hDpos).2 hDger)
  · have hc : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 ^ digestBits) := by
      rw [GraphView.card_randomness, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [← ENNReal.ofReal_natCast]
      congr 1
      norm_num
    have hl1 : (1 : ℝ≥0∞) - landing = ENNReal.ofReal (1 - 1 / (scanM : ℝ)) := by
      rw [landing_eq_M, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    have hnat : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => (ENNReal.ofReal_natCast n).symm
    have h1M : (0 : ℝ) ≤ 1 - 1 / (scanM : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hM
    rw [hc, hl1, landing_eq_M, hnat C, hnat L]
    have hsub : (0 : ℝ) ≤ 1 / (scanM : ℝ) * ((C : ℝ) * (1 / 2 ^ digestBits)) +
        (L : ℝ) * (1 - 1 / (scanM : ℝ)) * (1 / 2 ^ digestBits) := by positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h1M (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ hsub, ← ENNReal.ofReal_mul (by
        apply div_nonneg _ hDpos.le; linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hM0 : (scanM : ℝ) ≠ 0 := by linarith
    rw [hDr] at hDpos ⊢
    field_simp
    ring

/-- **The heavy coin is fair** at every budget whose identity mass pays it. -/
theorem fair_ofH (q : ℕ) (h : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    FairS (wbarH q) (q / 2) (LmaxOf q) := fair_gen (q / 2) (LmaxOf q) h

theorem wbarH_le_one (q : ℕ) (h : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    wbarH q ≤ 1 := (fair_ofH q h).le_one

/-- The creation rate under the heavy coin: `landing · wbarH q = (2 − landing) / denH q`. -/
theorem landing_mul_wbarH (q : ℕ) :
    (landing * wbarH q).toReal = (2 - 1 / (scanM : ℝ)) / (denH q : ℝ) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hD0 : (0 : ℝ) ≤ (denH q : ℝ) := Nat.cast_nonneg _
  unfold wbarH
  rw [landing_eq_M, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by
    apply mul_nonneg (by positivity); apply div_nonneg _ hD0; linarith)]
  have hM0 : (scanM : ℝ) ≠ 0 := by linarith
  by_cases hD : (denH q : ℝ) = 0
  · rw [hD]; simp
  · field_simp

/-- The fair-rate condition of the heavy coin holds at every smaller budget. -/
theorem fair_cond_monoH {q q' : ℕ} (h : q ≤ q')
    (hq' : q' / 2 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  omega

theorem denH_anti {q q' : ℕ} (h : q ≤ q') : denH q' ≤ denH q := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  unfold denH
  omega

/-! ### Soundness of the heavy cover -/

theorem denHBD_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) :
    denHBD digestBits H b q = denH q := by
  unfold denHBD denH; rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb]

/-- The fair-rate condition of the heavy coin at every budget of a checked table. -/
theorem fair_of_rateHD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateHD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkRateHD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h := ht.1
  rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb] at h
  exact fair_cond_monoH hq h

/-- The rate of `N + 1` signatures and of the creations under the heavy coin is below the table rate
for every budget `q ≤ qtop`. -/
theorem rate_le_tableHD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateHD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    ((signatureLimit + 1 : ℕ) : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarH q).toReal / 2 ^ b ≤ (t.mu : ℝ) := by
  have hft := fair_of_rateHD H b N qtop t ht hH hb qtop le_rfl
  simp only [checkRateHD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ht.2
  rw [scanMb_eq H b hH hb, denHBD_eq H b hH hb] at h2
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h2'
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hDt : (0 : ℝ) < (denH qtop : ℝ) := by
    have : 0 < denH qtop := by unfold denH; have := scanM_pos; omega
    exact_mod_cast this
  have hDq : (denH qtop : ℝ) ≤ (denH q : ℝ) := by exact_mod_cast denH_anti hq
  have hcast : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
  rw [hcast] at h2'
  rw [landing_mul_wbarH q, hN]
  have hq' : (q : ℝ) ≤ (qtop : ℝ) := by exact_mod_cast hq
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hkey : (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) ≤
      (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ)) := by
    have h1 : (2 - 1 / (scanM : ℝ)) / (denH q : ℝ) ≤ (2 - 1 / (scanM : ℝ)) / (denH qtop : ℝ) :=
      div_le_div_of_nonneg_left (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith) hDt hDq
    calc (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) ≤ (qtop : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH qtop : ℝ)) := by
          apply mul_le_mul hq' h1 _ (by positivity)
          apply div_nonneg _ (by linarith)
          rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
      _ = _ := by
          have hM0 : (scanM : ℝ) ≠ 0 := by linarith
          field_simp
  have hNc : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hNc]
  calc ((N : ℝ) + 1) / 2 ^ b + (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) / 2 ^ b
      ≤ ((N : ℝ) + 1) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ)) / 2 ^ b := by gcongr
    _ = ((N : ℝ) + 1) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ) * 2 ^ b) := by
        rw [div_div]
    _ ≤ _ := h2'

/-- **A checked table and option bound the FORS H-term with the spare slot** at every budget
`q ≤ qtop` and every base `β ≥ cthr`. -/
theorem startExcessH_le_optD (H b k a N qtop : ℕ) (t : PoisT) (o : Opt)
    (hr : checkRateHD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (ho : checkOptD digestBits H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessH (wbarH q) β q ≤ ENNReal.ofReal (o.B : ℝ) := by
  have h := hTermO_le_opt hH hb hk ha t o ht ho (wbarH q) landing
    (wbarH_le_one q (fair_of_rateHD H b N qtop t hr hH hb q hq))
    ForsPotential.landing_le_one
    (signatureLimit + 1) q (rate_le_tableHD H b N qtop t hr hH hb hN q hq) β hβc
  exact h

/-- The bound for one checked entry of a heavy cover. -/
theorem bound_of_entryHD (H b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt)
    (hr : checkRateHD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (hopts : ∀ o ∈ opts, checkOptD digestBits H b k a t o = true) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a) (hK : Prefix.keygenHashCost = K)
    (hN : signatureLimit = N) (e : EntryF) (he : checkEntryFD digestBits K N opts e = true) (q : ℕ) (hqa : e.1 ≤ q)
    (hqb : q ≤ e.2.1) (hqt : q ≤ qtop) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * ForsPotential.startExcessH (wbarH q) (HiddenDebt.baselineW q) q +
        ((q + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) :=
  bound_of_entryX K N opts (fun o ho => opt_B_nonneg (hopts o ho)) hK hN e he q hqa hqb _ fun o ho hβc =>
    startExcessH_le_optD H b k a N qtop t o hr ht (hopts o ho) hH hb hk ha hN q hqt _ hβc

/-- **The FORS H-term bound with the spare slot at the weighted baseline from a heavy cover
certificate**, for every budget `qstart ≤ q' ≤ qtop`. -/
theorem h0H_bound_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverHD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N) (q' : ℕ) (hq0 : qstart ≤ q')
    (hq : q' ≤ cover.qtop) :
    (1 - HiddenDebt.budget 0 q') +
        (q' : ℝ≥0∞) * ForsPotential.startExcessH (wbarH q') (HiddenDebt.baselineW q') q' +
        ((q' + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q' + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  simp only [checkCoverHD, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨⟨hr, ht⟩, hopts⟩, hchain⟩ := hcov
  obtain ⟨e, -, h1, h2, h3⟩ :=
    chainFD_sound digestBits K N cover.qtop cover.opts cover.entries qstart hchain q' hq0 hq
  exact bound_of_entryHD H b k a K N cover.qtop cover.tab cover.opts hr ht hopts hH hb hk ha hK hN e h3 q'
    h1 h2 hq

/-- The fair-rate condition of the heavy coin at every budget of a heavy cover. -/
theorem fair_of_coverHD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverHD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (q' : ℕ) (hq : q' ≤ cover.qtop) :
    q' / 2 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkCoverHD, Bool.and_eq_true, List.all_eq_true] at hcov
  exact fair_of_rateHD H b N cover.qtop cover.tab hcov.1.1.1 hH hb q' hq

end FORS.Security.H0

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  FORS.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### A chain of light covers, then heavy covers -/

/-- Every budget from `qstart` on with `q' + keygenCost < 2^(D - 1)` lies in a checked heavy cover. -/
theorem checkCoversHeavyD_sound (D H b k a K N : ℕ) : ∀ (heavy : List H0.CoverW) (qstart : ℕ),
    checkCoversHeavyD D H b k a K N qstart heavy = true → ∀ q', qstart ≤ q' → q' + K < 2 ^ (D - 1) →
      ∃ c ∈ heavy, ∃ qs, H0.checkCoverHD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop
  | [], qstart, h, q', h0, h1 => by
      simp only [checkCoversHeavyD, decide_eq_true_eq] at h
      omega
  | c :: rest, qstart, h, q', h0, h1 => by
      simp only [checkCoversHeavyD, Bool.and_eq_true] at h
      by_cases hq : q' ≤ c.qtop
      · exact ⟨c, List.mem_cons_self .., qstart, h.1, h0, hq⟩
      · obtain ⟨c', hc', hrest⟩ := checkCoversHeavyD_sound D H b k a K N rest (c.qtop + 1) h.2 q' (by omega) h1
        exact ⟨c', List.mem_cons_of_mem _ hc', hrest⟩

/-- Every budget from `qstart` on with `q' + keygenCost < 2^(D - 1)` lies in a checked light cover or in
a checked heavy cover of the chain. -/
theorem checkCoversHD_sound (D H b k a K N : ℕ) (heavy : List H0.CoverW) :
    ∀ (light : List H0.CoverW) (qstart : ℕ),
    checkCoversHD D H b k a K N qstart light heavy = true → ∀ q', qstart ≤ q' →
      q' + K < 2 ^ (D - 1) →
      (∃ c ∈ light, ∃ qs, H0.checkCoverWD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop) ∨
        (∃ c ∈ heavy, ∃ qs, H0.checkCoverHD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop)
  | [], qstart, h, q', h0, h1 => Or.inr (checkCoversHeavyD_sound D H b k a K N heavy qstart h q' h0 h1)
  | c :: rest, qstart, h, q', h0, h1 => by
      simp only [checkCoversHD, Bool.and_eq_true] at h
      by_cases hq : q' ≤ c.qtop
      · exact Or.inl ⟨c, List.mem_cons_self .., qstart, h.1, h0, hq⟩
      · rcases checkCoversHD_sound D H b k a K N heavy rest (c.qtop + 1) h.2 q' (by omega) h1 with
          ⟨c', hc', hrest⟩ | hheavy
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
        · exact Or.inr hheavy

/-! ### The large budgets -/

set_option maxRecDepth 100000 in
/-- **The large budgets, from any start `qs` of a checked chain of covers**: a budget `q < 2^(D - 1)` with
`qs ≤ q - keygenCost` lies in a light cover (`det_largeW`) or in a heavy cover (`det_largeH`) of the chain;
the slack exponent of the checks is `slackOf D ≤ 254`. -/
theorem det_large_caseD (hb0 : 0 < keptHeight topLayer) (D H b k a K N : ℕ) (hD : digestBits = D)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N)
    (qs : ℕ) (covers heavy : List H0.CoverW) (hcov : checkCoversHD D H b k a K N qs covers heavy = true)
    (q : ℕ) (adversary : Adversary) (hbound : HasHashQueryBound adversary q)
    (hq : q < 2 ^ (D - 1)) (hs : qs ≤ q - keygenCost) (hKq : keygenCost ≤ q) :
    forgeAdvantage adversary ≤ q / ((2 ^ (D - 1) : ℕ) : ℝ≥0∞) := by
  subst hD
  have hkg : keygenCost = K := hK
  have hG : H0.slackOf digestBits ≤ 254 := Nat.min_le_right _ _
  have e1 : (q - keygenCost) + Prefix.keygenHashCost = q - keygenCost + keygenCost := rfl
  rcases checkCoversHD_sound digestBits H b k a K N heavy covers qs hcov (q - keygenCost)
    hs (by rw [← hkg]; omega) with ⟨cover, -, qs', hcv, hqs, hqt⟩ | ⟨cover, -, qs', hcv, hqs, hqt⟩
  · have hcovb := H0.h0W_bound_of_coverD H b k a K N qs' cover hcv hH hb hk ha hK hN
      (q - keygenCost) hqs hqt
    have hfairq := H0.fair_of_coverD H b k a K N qs' cover hcv hH hb (q - keygenCost) hqt
    have h := det_largeW hb0 (H0.slackOf digestBits) hG adversary q hbound hq hKq hfairq (by
      rw [e1] at hcovb
      exact hcovb)
    refine le_trans h (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat]
  · have hcovb := H0.h0H_bound_of_coverD H b k a K N qs' cover hcv hH hb hk ha hK hN
      (q - keygenCost) hqs hqt
    have hfairq := H0.fair_of_coverHD H b k a K N qs' cover hcv hH hb (q - keygenCost) hqt
    have h := det_largeH hb0 (H0.slackOf digestBits) hG adversary q hbound hq hKq (H0.wbarH (q - keygenCost))
      (H0.LmaxOf (q - keygenCost)) (H0.fair_ofH (q - keygenCost) hfairq)
      (H0.lam_start_le_pow (q - keygenCost) _ (by omega)) (by
      rw [e1] at hcovb
      exact hcovb)
    refine le_trans h (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat]

/-! ### Both routes -/


set_option maxRecDepth 100000 in
/-- **`D - 1` bits for the deterministic signer at digests of `D` bits and at most `v` chains** (127, 159
and 191 bits at 16, 20 and 24 bytes), from the small-route check at `qh` (with a table whose rate is
checked at `qh`) and a checked chain of light covers, then heavy covers, of the large budgets from `qh + 1`
up to `2^(D - 1) − 1 − keygenCost`. The checkers are those of `Checkers/Levels.lean`. -/
theorem det_bitsFHD (hb0 : 0 < keptHeight topLayer) (D v H b k a K N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRateD D H b N qh t = true) (ho : H0.checkOptD D H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallFD D v H b a N qh ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true)
    (covers heavy : List H0.CoverW) (hcov : checkCoversHD D H b k a K N (qh + 1) covers heavy = true) :
    HasClassicalSecurityBits (D - 1) := by
  subst hD
  intro q hq1 adversary hbound
  by_cases hbig : 2 ^ (digestBits - 1) ≤ q
  · refine le_trans probEvent_le_one ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hbig
  have hq : q < 2 ^ (digestBits - 1) := Nat.lt_of_not_le hbig
  by_cases hs : q - keygenCost ≤ qh
  · exact det_small_caseD hb0 digestBits v H b a N rfl hv hH hb ha hN qh ρ o.cthr o.B (2 ^ b * on.En) hsmall
      q hq1 (lt_two_pow_256 hq) hs (H0.fair_of_rateD H b N qh t hrt hH hb _ hs)
      (fun β hβ => H0.startExcessO_le_optD H b k a N qh t o hrt hpt ho hH hb hk ha hN _ hs β hβ)
      (H0.hNearOf_leD H b k a N qh hH hb hk ha hN t on hrt hpt hon _ hs) adversary hbound
  · exact det_large_caseD hb0 digestBits H b k a K N rfl hH hb hk ha hK hN (qh + 1) covers heavy hcov q
      adversary hbound hq (by omega) (by omega)

/-- **127 bits for the deterministic signer at 16 bytes** (`det_bitsFHD` at 128 bits and 64 chains), in the
form the generated proofs apply to an instance: its checks are the checkers at 128 bits of
`Checkers/Covers.lean`, so the conclusion is conditional on `digestBits = 128`, which an instance of
`Params.pruned`, `Params.layered`, `Params.compactPruned` or `Params.compactLayered` decides (the condition
reduces, so the statement is `SecurityBits P 127` there). An explicit application `@det_bitsFH P ...` leaves
no room for an added hypothesis. -/
theorem det_bitsFH (hb0 : 0 < keptHeight topLayer) (H b k a K N : ℕ) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRate H b N qh t = true) (ho : H0.checkOpt H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallF H b a N qh ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true)
    (covers heavy : List H0.CoverW) (hcov : checkCoversH H b k a K N (qh + 1) covers heavy = true)  :
    if digestBits = 128 then HasClassicalSecurityBits 127 else True := by
  split
  · rename_i hD
    exact det_bitsFHD hb0 128 64 H b k a K N hD (numChains_le_of_digestBits hD) hH hb hk ha hK hN qh ρ t o on
      hpt hrt ((H0.checkOptD_128 H b k a t o).trans ho) hon ((checkSmallFD_128 ..).trans hsmall) covers heavy
      ((checkCoversHD_128 ..).trans hcov)
  · trivial

end FORS.Security.ForsPotential
