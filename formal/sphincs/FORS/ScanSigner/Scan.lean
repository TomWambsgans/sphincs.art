import FORS.ScanSigner.AfterSigning
import FORS.ScanSigner.Group
import FORS.CoverPotential.Presample

/-! The scan signer `R = R0 + i δ` in the interpreted lazy run: from a start, the weight of the signed
pair is at most the walk value of `LoopWalk` over the digest cache of the message (cached landed
pairs are hits, cached rejected ones are misses, the others are fresh and land with probability
`landing`). Averaged over the uniform start this is the selection law of the scan signer. A trial
reads every block of its pair; the run keeps a pair's blocks together (`PairInv`), so a pair is
fresh or cached as a whole. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

variable {D R A ι : Type} [Fintype ι] [SampleableType R] [Fintype R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

omit [Fintype ι] in
/-- **A family of fresh entries, read in order**: their answers are uniform, and the run goes on from
the state that stores them, `n` queries later, for a value of the result, the reveals and the final
state that an abort zeroes. -/
theorem fresh_reads_le {β : Type} : ∀ {n : Nat} (x : Fin n → D), Function.Injective x →
    (∀ index, model.parse (x index) = none) → ∀ (state : DebtState D R ι),
    (∀ index, state.cache (x index) = none) →
    ∀ (rest : (Fin n → R) → OracleComp (SourceCostSpec D R ι) β)
      (G : Option β → List ι → DebtState D R ι → ℝ≥0∞), (∀ s, G none [] s = 0) → ∀ budget : ℕ,
    ∑' out, Pr[= out | interp tg initial model (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) budget state] * G out.1.1 out.1.2.1 out.2 ≤
      ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ u : Fin n → R,
        ∑' out, Pr[= out | interp tg initial model (rest u) (budget - n) (storeAll x u state)] *
          G out.1.1 out.1.2.1 out.2
  | 0, x, _, _, state, _, rest, G, _, budget => by
      rw [Concrete.sequenceFin, pure_bind, Nat.sub_zero, pow_zero, inv_one, one_mul, Fintype.sum_unique]
      have hu : (Fin.elim0 : Fin 0 → R) = default := funext fun index => index.elim0
      rw [hu]
      rfl
  | n + 1, x, hx, hp, state, hfresh, rest, G, hG, budget => by
      have hstep : (Concrete.sequenceFin (fun index =>
          (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index))))) :
            OracleComp (SourceCostSpec D R ι) R)) >>= rest) =
          liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x 0))))) >>= fun head =>
            (Concrete.sequenceFin fun index : Fin n =>
              (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index.succ))))) :
                OracleComp (SourceCostSpec D R ι) R)) >>= fun values =>
              rest (Fin.cases head values) := by
        rw [Concrete.sequenceFin]
        simp only [bind_assoc, pure_bind]
        rfl
      rw [hstep, interp_ordinary]
      split_ifs with hbudget
      · rw [ordinaryStep, hp 0]
        simp only
        rw [readOutside_fresh (x 0) state (hfresh 0), tsum_probOutput_bind_mul]
        simp only [tsum_probOutput_map_mul]
        have hxt : Function.Injective (fun index : Fin n => x index.succ) :=
          fun a b e => Fin.succ_injective _ (hx e)
        have hrest : ∀ v, ∑' out, Pr[= out | interp tg initial model
              ((Concrete.sequenceFin fun index : Fin n =>
                (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index.succ))))) :
                  OracleComp (SourceCostSpec D R ι) R)) >>= fun values => rest (Fin.cases v values))
              (budget - 1) (state.store (x 0) v)] * G out.1.1 out.1.2.1 out.2 ≤
            ((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R, ∑' out, Pr[= out | interp tg initial model
              (rest (Fin.cons v w)) (budget - (n + 1)) (storeAll x (Fin.cons v w) state)] *
                G out.1.1 out.1.2.1 out.2 := by
          intro v
          refine le_trans (fresh_reads_le (fun index : Fin n => x index.succ) hxt (fun index => hp index.succ)
            (state.store (x 0) v) (fun index => by
              rw [store_cache_ne state (x 0) _ (fun e => Fin.succ_ne_zero index (hx e))]
              exact hfresh index.succ)
            (fun values => rest (Fin.cases v values)) G hG (budget - 1)) (le_of_eq ?_)
          rw [show budget - 1 - n = budget - (n + 1) by omega]
          rfl
        rw [tsum_uniform_eq]
        calc (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, ∑' out, Pr[= out | interp tg initial model
                ((Concrete.sequenceFin fun index : Fin n =>
                  (liftM ((SourceCostSpec D R ι).query (.inl (.inr (.inl (x index.succ))))) :
                    OracleComp (SourceCostSpec D R ι) R)) >>= fun values => rest (Fin.cases v values))
                (budget - 1) (state.store (x 0) v)] * G out.1.1 out.1.2.1 out.2
            ≤ (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ v, (((Fintype.card R : ℝ≥0∞) ^ n)⁻¹ * ∑ w : Fin n → R,
                ∑' out, Pr[= out | interp tg initial model (rest (Fin.cons v w)) (budget - (n + 1))
                  (storeAll x (Fin.cons v w) state)] * G out.1.1 out.1.2.1 out.2) := by
              gcongr with v
              exact hrest v
          _ = ((Fintype.card R : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v, ∑ w : Fin n → R,
                ∑' out, Pr[= out | interp tg initial model (rest (Fin.cons v w)) (budget - (n + 1))
                  (storeAll x (Fin.cons v w) state)] * G out.1.1 out.1.2.1 out.2 := by
              rw [← Finset.mul_sum, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inr (by simp))
                (Or.inl (ENNReal.natCast_ne_top _))]
          _ = _ := by
              congr 1
              rw [← Fintype.sum_prod_type']
              exact Fintype.sum_equiv (Fin.consEquiv fun _ => R) _ _ fun p => rfl
      · rw [tsum_probOutput_pure_mul, hG]
        exact bot_le

end FORS.Security.HiddenDebt

namespace FORS.Security.GraphView

variable [Params]

open FORS.Base
open Concrete HiddenCost HiddenDebt HiddenGraph ForsSigner FORS.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- The successor of a randomizer in a walk whose step is `walkStep half`. -/
def nextRand (half : Randomness) : Equiv.Perm Randomness := Equiv.addRight (walkStep half)

theorem nextRand_apply (half ρ : Randomness) : nextRand half ρ = ρ + walkStep half := rfl

theorem nextRand_pow (half : Randomness) (j : ℕ) (ρ : Randomness) :
    (nextRand half ^ j) ρ = ρ + (j : Randomness) * walkStep half := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, nextRand_apply]
      push_cast
      ring

/-- The scan does not return to a randomizer within `2^128` steps. -/
theorem nextRand_pow_ne (half ρ : Randomness) (j : ℕ) (h0 : 0 < j) (hj : j < 2 ^ 128) :
    (nextRand half ^ j) ρ ≠ ρ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := walk_iterate_ne half ρ i hj
  rwa [walk_iterate, show ρ + walkStep half + (i : Randomness) * walkStep half =
    ρ + ((i + 1 : ℕ) : Randomness) * walkStep half by push_cast; ring, ← nextRand_pow] at h


/-- The digest calls of one trial, read as cost-level queries. -/
noncomputable def trialReads (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) : OracleComp CostSpec (DigestCall → HashOutput) :=
  sequenceFin fun call => (liftM (CostSpec.query (.inl (.inr (.inl
    (Security.digestInput parameter data.root message randomness call))))) : OracleComp CostSpec HashOutput)

theorem signCostSourceLoop_succ (parameter : PublicParameter) (data : PublicData) (message : Message)
    (attempts : ℕ) (randomness : Randomness) :
    signCostSourceLoop parameter data message (data.step message) (attempts + 1) randomness =
      trialReads parameter data message randomness >>= fun outputs =>
          if Landed parameter (pairIndex outputs) then finishCostSource parameter data message randomness
          else signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) randomness) := by
  rw [signCostSourceLoop]
  unfold trialReads messageDigest messageDigestCall
  simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind, liftM_sequenceFin]
  rfl

section Pairs

variable (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- The index block of a randomizer is the block of its first call. -/
theorem blk_eq_pblk (ρ : Randomness) :
    blk parameter data message ρ = pblk parameter data message ρ firstCall := rfl

/-- Blocks of distinct randomizers differ, whatever their calls. -/
theorem pblk_ne_of_ne {ρ ρ' : Randomness} (h : ρ ≠ ρ') (call call' : DigestCall) :
    pblk parameter data message ρ call ≠ pblk parameter data message ρ' call' := fun heq =>
  h (messageDigestInput_injective heq).2.2.2.1

/-- **The pair invariant of a state**: a pair is cached whole or not at all (its first block
decides). A trial reads its whole pair, fresh or cached, so the scan preserves it. -/
def PairInv (state : DebtState HashInput HashOutput Coordinate) : Prop :=
  ∀ ρ, (state.cache (blk parameter data message ρ) = none →
      ∀ call, state.cache (pblk parameter data message ρ call) = none) ∧
    (∀ u0, state.cache (blk parameter data message ρ) = some u0 →
      ∀ call, (state.cache (pblk parameter data message ρ call)).isSome)

/-- A wholly cached pair has a block tuple. -/
theorem pcache_of_isSome (state : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (h : ∀ call, (state.cache (pblk parameter data message ρ call)).isSome) :
    ∃ u, pcache parameter data message state ρ = some u ∧
      ∀ call, state.cache (pblk parameter data message ρ call) = some (u call) := by
  refine ⟨fun call => (state.cache (pblk parameter data message ρ call)).get (h call), ?_,
    fun call => (Option.some_get (h call)).symm⟩
  unfold pcache
  exact allSome_of_eq _ _ fun call => (Option.some_get (h call)).symm

/-- Under the pair invariant, a pair whose blocks are not all cached is wholly fresh. -/
theorem fresh_of_pcache_none (state : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message state) (ρ : Randomness)
    (h : pcache parameter data message state ρ = none) :
    ∀ call, state.cache (pblk parameter data message ρ call) = none := by
  refine (hinv ρ).1 ?_
  cases h0 : state.cache (blk parameter data message ρ) with
  | none => rfl
  | some u0 =>
      obtain ⟨u, hu, _⟩ := pcache_of_isSome parameter data message state ρ ((hinv ρ).2 u0 h0)
      rw [hu] at h
      cases h

/-- Storing a rejected pair keeps the relation to the reference. -/
theorem related_storeAll (reference state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state) (ρ : Randomness)
    (hs : state.cache (blk parameter data message ρ) = none) (u : DigestCall → HashOutput)
    (hu : ¬Landed parameter (pairIndex u)) :
    Related parameter data message reference (storeAll (pblk parameter data message ρ) u state) := by
  have href : reference.cache (blk parameter data message ρ) = none := by
    rcases hrel ρ with h | ⟨h, _⟩
    · rw [← h]; exact hs
    · exact h
  intro ρ'
  by_cases hρ : ρ' = ρ
  · subst hρ
    exact Or.inr ⟨href, u, pcache_of_all fun call =>
      storeAll_cache_self _ (pblk_injective parameter data message _) u state call, hu⟩
  · have h : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
        (pblk parameter data message ρ' call) = state.cache (pblk parameter data message ρ' call) :=
      fun call => storeAll_cache_other _ _ _ _ fun call' =>
        pblk_ne_of_ne parameter data message (Ne.symm hρ) call' call
    rcases hrel ρ' with h' | ⟨h1, v, hv, hl⟩
    · exact Or.inl ((h firstCall).trans h')
    · refine Or.inr ⟨h1, v, ?_, hl⟩
      rw [← hv]
      exact congrArg _ (funext h)

/-- Storing a whole pair keeps the pair invariant. -/
theorem pairInv_storeAll (state : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message state) (ρ : Randomness)
    (u : DigestCall → HashOutput) :
    PairInv parameter data message (storeAll (pblk parameter data message ρ) u state) := by
  intro ρ'
  by_cases hρ : ρ' = ρ
  · subst hρ
    have hall : ∀ call, (storeAll (pblk parameter data message ρ') u state).cache
        (pblk parameter data message ρ' call) = some (u call) :=
      fun call => storeAll_cache_self _ (pblk_injective parameter data message _) u state call
    refine ⟨fun h => absurd ((hall firstCall).symm.trans h) (by simp), fun _ _ call => ?_⟩
    rw [hall call]
    rfl
  · have hsame : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
        (pblk parameter data message ρ' call) = state.cache (pblk parameter data message ρ' call) :=
      fun call => storeAll_cache_other _ _ _ _ fun call' =>
        pblk_ne_of_ne parameter data message (Ne.symm hρ) call' call
    exact ⟨fun h call => (hsame call).trans ((hinv ρ').1 ((hsame firstCall).symm.trans h) call),
      fun u0 h0 call => (hsame call) ▸ (hinv ρ').2 u0 ((hsame firstCall).symm.trans h0) call⟩

/-- Storing one pair leaves the others related to the reference. -/
theorem relatedOff_storeAll (reference state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state) (ρ : Randomness)
    (u : DigestCall → HashOutput) :
    RelatedOff parameter data message reference
      (storeAll (pblk parameter data message ρ) u state) ρ := by
  intro ρ' hρ'
  have h : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
      (pblk parameter data message ρ' call) = state.cache (pblk parameter data message ρ' call) :=
    fun call => storeAll_cache_other _ _ _ _ fun call' =>
      pblk_ne_of_ne parameter data message (Ne.symm hρ') call' call
  rcases hrel ρ' with h' | ⟨h1, v, hv, hl⟩
  · exact Or.inl ((h firstCall).trans h')
  · refine Or.inr ⟨h1, v, ?_, hl⟩
    rw [← hv]
    exact congrArg _ (funext h)

end Pairs

section Scan

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- The status of the randomizers of the message in a state. -/
noncomputable def stOf (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness) : St :=
  (pcache parameter data message s ρ).elim .fresh fun u =>
    if Landed parameter (pairIndex u) then .hit else .miss

theorem card_tuple : (Fintype.card (DigestCall → HashOutput) : ℝ≥0∞) =
    (Fintype.card HashOutput : ℝ≥0∞) ^ digestCalls := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- **One trial of the scan**, with any continuation. A trial reads the whole pair: a cached pair
is read from the cache, a fresh one is drawn whole (`interp_presampleAll_le`). -/
theorem trial_boundS
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate) (ρ : Randomness)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (W : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hWabort : ∀ s', W none s' = 0)
    (hWstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → W r s' ≤ W r (s'.store y v))
    (hWfin : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        W out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0))
    (bound : ℝ≥0∞) (state : DebtState HashInput HashOutput Coordinate)
    (hrel : Related parameter data message reference state)
    (hinv : PairInv parameter data message state)
    (hpair : ∀ call, state.cache (pblk parameter data message ρ call) =
      reference.cache (pblk parameter data message ρ call))
    (cont : OracleComp CostSpec (Option Signature))
    (hih : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
      (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
        ∑' out, Pr[= out | interp tg initial model cont b s'] * W out.1.1 out.2 ≤ bound)
    (budget : ℕ) :
    ∑' out, Pr[= out | interp tg initial model
        (trialReads parameter data message ρ >>= fun outputs =>
          if Landed parameter (pairIndex outputs) then finishCostSource parameter data message ρ
          else cont) budget state] *
        W out.1.1 out.2 ≤
      (pcache parameter data message state ρ).elim
        (∑' u, Pr[= u | ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))] *
          (if Landed parameter (pairIndex u) then gf (viewOf u) else bound))
        (fun u => if Landed parameter (pairIndex u) then poolValue parameter data message reference gp ρ
          else bound) := by
  have hfinish : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∑' out, Pr[= out | interp tg initial model (finishCostSource parameter data message ρ) b s'] *
          W out.1.1 out.2 ≤ pairWeight parameter data message reference gf gp ρ u := by
    intro s' u b hrel' hs'
    refine le_trans (ENNReal.tsum_le_tsum fun out => ?_) (finish_boundAll tg initial model parameter data message ρ
      (hparse ρ) s' u hs' _ b)
    by_cases hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s')
    · exact mul_le_mul_right (hWfin s' u b hrel' hs' out hout) _
    · rw [probOutput_eq_zero_of_not_mem_support hout, zero_mul, zero_mul]
  have hpcref : pcache parameter data message reference ρ = pcache parameter data message state ρ := by
    unfold pcache
    exact congrArg _ (funext fun call => (hpair call).symm)
  /- After the reads, from a state that holds the pair at `u`. -/
  have hafter : ∀ (s' : DebtState HashInput HashOutput Coordinate) (u : DigestCall → HashOutput),
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) → ∀ b,
      ∑' out, Pr[= out | interp tg initial model
          (trialReads parameter data message ρ >>= fun outputs =>
            if Landed parameter (pairIndex outputs) then finishCostSource parameter data message ρ
            else cont) b s'] * W out.1.1 out.2 ≤
        ∑' out, Pr[= out | interp tg initial model
          (if Landed parameter (pairIndex u) then finishCostSource parameter data message ρ else cont)
            (b - digestCalls) s'] * W out.1.1 out.2 :=
    fun s' u hs' b => cached_reads_le tg initial model (pblk parameter data message ρ) (hparse ρ) s' u hs'
      _ (fun r _ s => W r s) hWabort b
  cases hc : pcache parameter data message state ρ with
  | some u =>
      have hall := fun call => pcache_cached hc call
      refine le_trans (hafter state u hall budget) ?_
      simp only [Option.elim]
      by_cases hl : Landed parameter (pairIndex u)
      · rw [if_pos hl, if_pos hl]
        have href : reference.cache (blk parameter data message ρ) ≠ none := by
          rw [← hpair firstCall, hall firstCall]; simp
        have hpv : poolValue parameter data message reference gp ρ = gp ρ (viewOf u) := by
          unfold poolValue
          rw [hpcref, hc]
          simp only [Option.elim]
          rw [if_pos hl]
        have hpw : pairWeight parameter data message reference gf gp ρ u = gp ρ (viewOf u) := by
          unfold pairWeight
          rw [if_neg href]
        rw [hpv, ← hpw]
        exact hfinish state u _ (fun ρ' _ => hrel ρ') hall
      · rw [if_neg hl, if_neg hl]
        exact hih state hrel hinv (fun _ _ => rfl) _
  | none =>
      have hfresh : ∀ call, state.cache (pblk parameter data message ρ call) = none :=
        fresh_of_pcache_none parameter data message state hinv ρ hc
      have href : reference.cache (blk parameter data message ρ) = none := by
        rw [← hpair firstCall]; exact hfresh firstCall
      simp only [Option.elim]
      refine le_trans (interp_presampleAll_le tg initial model _ budget (fun out => W out.1.1 out.2)
        (fun out y v hy => hWstore out.1.1 out.2 y v hy) (pblk parameter data message ρ)
        (pblk_injective parameter data message ρ) (hkind ρ) state hfresh) ?_
      rw [tsum_uniform_eq, card_tuple]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => ?_)
      have hall : ∀ call, (storeAll (pblk parameter data message ρ) u state).cache
          (pblk parameter data message ρ call) = some (u call) :=
        fun call => storeAll_cache_self _ (pblk_injective parameter data message ρ) u state call
      refine le_trans (hafter _ u hall budget) ?_
      by_cases hl : Landed parameter (pairIndex u)
      · rw [if_pos hl, if_pos hl]
        have hpw : pairWeight parameter data message reference gf gp ρ u = gf (viewOf u) := by
          unfold pairWeight
          rw [if_pos href, if_pos hl]
        rw [← hpw]
        exact hfinish _ u _ (relatedOff_storeAll parameter data message reference state hrel ρ u) hall
      · rw [if_neg hl, if_neg hl]
        exact hih _ (related_storeAll parameter data message reference state hrel ρ (hfresh firstCall) u hl)
          (pairInv_storeAll parameter data message state hinv ρ u)
          (fun x hx => storeAll_cache_other _ _ _ _ fun call => Ne.symm (hx call)) _

/-- **The scan from a start.** The weight of the signed pair is at most the walk value over the
reference cache: a cached landed pair pays its pool value, a fresh pair that lands pays the fresh
average. The state may differ from the reference by rejected pairs behind the start. -/
theorem scan_boundW
    (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (hkind : ∀ ρ call, tg.kind (pblk parameter data message ρ call) = .none)
    (reference : DebtState HashInput HashOutput Coordinate)
    (gf : Lifetime.KeptDigestView → ℝ≥0∞) (gp : Randomness → Lifetime.KeptDigestView → ℝ≥0∞)
    (W : Option (Option Signature) → DebtState HashInput HashOutput Coordinate → ℝ≥0∞)
    (hWabort : ∀ s', W none s' = 0)
    (hWstore : ∀ r (s' : DebtState HashInput HashOutput Coordinate) (y : HashInput) (v : HashOutput),
      s'.cache y = none → W r s' ≤ W r (s'.store y v))
    (hWnone : ∀ s' : DebtState HashInput HashOutput Coordinate, Related parameter data message reference s' →
      W (some none) s' = 0)
    (hWfin : ∀ (ρ : Randomness) (s' : DebtState HashInput HashOutput Coordinate)
      (u : DigestCall → HashOutput) (b : ℕ),
      RelatedOff parameter data message reference s' ρ →
      (∀ call, s'.cache (pblk parameter data message ρ call) = some (u call)) →
      ∀ out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) b s'),
        W out.1.1 out.2 ≤ (if out.1.1.isSome then (pcache parameter data message out.2 ρ).elim 0
          (pairWeight parameter data message reference gf gp ρ) else 0)) :
    ∀ attempts, attempts ≤ 2 ^ 128 → ∀ budget state ρ, Related parameter data message reference state →
      PairInv parameter data message state →
      (∀ i, i < attempts → ∀ call,
        state.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call) =
        reference.cache (pblk parameter data message ((nextRand (data.steps message) ^ i) ρ) call)) →
      ∑' out, Pr[= out | interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget state] *
          W out.1.1 out.2 ≤
        walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
          (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts ρ := by
  intro attempts
  induction attempts with
  | zero =>
      intro _ budget state ρ hrel _ _
      change ∑' out, Pr[= out | interp tg initial model (pure none) budget state] * W out.1.1 out.2 ≤ _
      rw [interp_pure, tsum_probOutput_pure_mul]
      change W (some none) state ≤ _
      rw [hWnone state hrel]
      exact bot_le
  | succ attempts ih =>
      intro hA budget state ρ hrel hinv hahead
      rw [signCostSourceLoop_succ]
      have hnext : ∀ s', Related parameter data message reference s' → PairInv parameter data message s' →
          (∀ x, (∀ call, x ≠ pblk parameter data message ρ call) → s'.cache x = state.cache x) → ∀ b,
          ∑' out, Pr[= out | interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts (nextRand (data.steps message) ρ)) b s'] *
            W out.1.1 out.2 ≤
          walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand (data.steps message) ρ) := by
        intro s' hrel' hinv' hsame b
        refine ih (Nat.le_of_succ_le hA) b s' (nextRand (data.steps message) ρ) hrel' hinv' fun i hi call => ?_
        have hpow : (nextRand (data.steps message) ^ i) (nextRand (data.steps message) ρ) = (nextRand (data.steps message) ^ (i + 1)) ρ := by
          rw [pow_succ, Equiv.Perm.mul_apply]
        rw [hpow, hsame _ fun call' => pblk_ne_of_ne parameter data message
          (nextRand_pow_ne (data.steps message) ρ (i + 1) (Nat.succ_pos i) (by omega)) call call']
        exact hahead (i + 1) (Nat.succ_lt_succ hi) call
      refine le_trans (trial_boundS tg initial model parameter data message hparse hkind reference ρ gf gp W hWabort
        hWstore (hWfin ρ) _ state hrel hinv (hahead 0 (Nat.succ_pos attempts)) _ hnext budget) ?_
      have h0 : pcache parameter data message state ρ = pcache parameter data message reference ρ := by
        unfold pcache
        exact congrArg _ (funext fun call => hahead 0 (Nat.succ_pos attempts) call)
      rw [h0]
      cases hc : pcache parameter data message reference ρ with
      | none =>
          have hst : stOf parameter data message reference ρ = .fresh := by simp [stOf, hc]
          rw [walk_succ_fresh _ _ _ _ hst]
          simp only [Option.elim]
          set bound := walk (nextRand (data.steps message)) ForsPrice.landing (stOf parameter data message reference)
            (poolValue parameter data message reference gp) (Domination.freshAvg Finset.univ gf) 0 attempts
            (nextRand (data.steps message) ρ)
          have hsplit : (∑' u, Pr[= u | ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))] *
              (if Landed parameter (pairIndex u) then gf (viewOf u) else bound)) =
              (∑' u, Pr[= u | ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))] *
                (if Landed parameter (pairIndex u) then gf (viewOf u) else 0)) +
              bound * ∑' u, Pr[= u | ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))] *
                (if Landed parameter (pairIndex u) then 0 else 1) := by
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            refine tsum_congr fun u => ?_
            split_ifs
            · simp
            · simp [mul_comm]
          rw [hsplit, unlanded_mass parameter, fresh_view_mean parameter gf, mul_comm bound]
      | some u =>
          simp only [Option.elim]
          by_cases hl : Landed parameter (pairIndex u)
          · have hst : stOf parameter data message reference ρ = .hit := by simp [stOf, hc, hl]
            rw [walk_succ_hit _ _ _ _ hst, if_pos hl]
          · have hst : stOf parameter data message reference ρ = .miss := by simp [stOf, hc, hl]
            rw [walk_succ_miss _ _ _ _ hst, if_neg hl]

end Scan

section Post

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
  (parameter : PublicParameter) (data : PublicData) (message : Message)

/-- **The scan, support.** -/
theorem scan_post (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ ρ digest budget (s1 : DebtState HashInput HashOutput Coordinate), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail) :
    ∀ attempts budget (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness), Prepared initial s →
      ∀ out ∈ support (interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget s),
        ∀ r, out.1.1 = some r → SignPost parameter data message Fail s out.2 out.1.2.1 r := by
  intro attempts
  induction attempts with
  | zero =>
      intro budget s ρ _ out hout r hr
      change out ∈ support (interp tg initial model (pure none) budget s) at hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      cases hr
      exact Or.inl ⟨rfl, rfl, fun ρ => RelatedAt.refl parameter data message s ρ⟩
  | succ attempts ih =>
      intro budget s ρ hprep out hout r hr
      rw [signCostSourceLoop_succ, trialReads] at hout
      obtain ⟨u, b, s', o, hext, hs', hstate, hother, ho, hres, hrev, hst⟩ :=
        all_read_support tg initial model _ (pblk_injective parameter data message ρ) (hparse ρ) s
          _ budget out hout (by rw [hr]; simp)
      have hprep1 : Prepared initial s' := fun x v hx => hext.1 x v (hprep x v hx)
      rw [hst, hrev]
      rw [hres] at hr
      by_cases hl : Landed parameter (pairIndex u)
      · rw [if_pos hl] at ho
        obtain ⟨u', hu0s, hpc, hfother, hfrev, hfsig, hffail⟩ :=
          finish_post tg initial model parameter data message hparse Fail hfail ρ _ s' hprep1 o ho r hr
        have hu : u' = u := funext fun call => by
          rcases hu0s call with h | h
          · rw [hs' call] at h; cases h
          · exact (Option.some_inj.1 (h.symm.trans (hs' call)))
        subst hu
        refine Or.inr ⟨ρ, u', ⟨hpc, hl, ?_, fun ρ' hρ' => Or.inl fun call => ?_⟩, hfrev, hfsig, fun hn => ?_⟩
        · rcases hstate firstCall with h | h
          · exact Or.inl h
          · exact Or.inr h
        · exact (hfother _ (msgInput_digestInput parameter data.root message ρ' call)
            (fun call' => pblk_ne_of_ne parameter data message hρ' call call')).trans
            (hother _ fun call' => pblk_ne_of_ne parameter data message hρ' call call')
        · obtain ⟨hrv, hfl⟩ := hffail hn
          exact ⟨hrv, fun _ => hfl⟩
      · rw [if_neg hl] at ho
        have hrel1 : ∀ ρ', RelatedAt parameter data message s s' ρ' := by
          intro ρ'
          by_cases hρ : ρ' = ρ
          · subst hρ
            exact Or.inr ⟨u, pcache_of_all hs', hl⟩
          · exact Or.inl fun call => hother _ fun call' => pblk_ne_of_ne parameter data message hρ call call'
        have hext2 := interp_extends tg initial model _ _ s' o ho
        rcases ih _ s' (nextRand (data.steps message) ρ) hprep1 o ho r hr with ⟨hrn, hrv, hrel⟩ | ⟨ρs, w, hsel, hrev', hsig, hfl⟩
        · exact Or.inl ⟨hrn, hrv, fun ρ' => (hrel1 ρ').trans parameter data message (hrel ρ')⟩
        · obtain ⟨hs0, hland, hs0r, hothers⟩ := hsel
          have hr1 := hrel1 ρs
          have hrejected : ∀ v, pcache parameter data message s' ρs = some v → ¬Landed parameter (pairIndex v) →
              False := by
            intro v hv hnl
            have hv2 : pcache parameter data message o.2 ρs = some v :=
              pcache_of_all fun call => hext2.1 _ _ (pcache_cached hv call)
            rw [hs0] at hv2
            cases hv2
            exact hnl hland
          refine Or.inr ⟨ρs, w, ⟨hs0, hland, ?_, fun ρ' hρ' =>
            (hrel1 ρ').trans parameter data message (hothers ρ' hρ')⟩, hrev', hsig, fun hn => ?_⟩
          · rcases hr1 with he | ⟨v, hv, hnl⟩
            · rw [← he firstCall]; exact hs0r
            · exact (hrejected v hv hnl).elim
          · obtain ⟨hrv, hfl'⟩ := hfl hn
            refine ⟨hrv, fun hnone => hfl' ?_⟩
            rcases hr1 with he | ⟨v, hv, hnl⟩
            · rw [he firstCall]; exact hnone
            · exact (hrejected v hv hnl).elim

/-- **The scan signer, support.** -/
theorem source_post (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ ρ digest budget (s1 : DebtState HashInput HashOutput Coordinate), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data message ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (budget : ℕ) (s : DebtState HashInput HashOutput Coordinate) (hprep : Prepared initial s) :
    ∀ out ∈ support (interp tg initial model (signCostSource parameter data message) budget s),
      ∀ r, out.1.1 = some r → SignPost parameter data message Fail s out.2 out.1.2.1 r := by
  intro out hout r hr
  unfold signCostSource at hout
  rw [interp_liftProb_bind, support_bind] at hout
  obtain ⟨ρ, _, hout⟩ := Set.mem_iUnion₂.1 hout
  exact scan_post tg initial model parameter data message hparse Fail hfail _ budget s ρ hprep out hout r hr

/-- A completed final assembly holds every block of the pair it signed: its digest call reads
them all, and the run only grows the cache. -/
theorem finish_pcache (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (ρ : Randomness) (budget : ℕ) (s' : DebtState HashInput HashOutput Coordinate)
    (out : Run HashInput Coordinate (Option Signature) × DebtState HashInput HashOutput Coordinate)
    (hout : out ∈ support (interp tg initial model (finishCostSource parameter data message ρ) budget s'))
    (hsome : out.1.1 ≠ none) (call : DigestCall) :
    (out.2.cache (pblk parameter data message ρ call)).isSome := by
  rw [finishCostSource_eq] at hout
  obtain ⟨u, b, s2, o, _, hs2, _, _, ho, _, _, hst⟩ :=
    all_read_support tg initial model _ (pblk_injective parameter data message ρ) (hparse ρ) s'
      _ budget out hout hsome
  rw [hst, (interp_extends tg initial model _ b s2 o ho).1 _ _ (hs2 call)]
  rfl

/-- **The scan keeps the pair invariant** of a call that completes. An aborted call can leave a
pair half read, so the invariant needs the result. -/
theorem scan_pairInv (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none) :
    ∀ attempts budget (s : DebtState HashInput HashOutput Coordinate) (ρ : Randomness),
      PairInv parameter data message s →
      ∀ out ∈ support (interp tg initial model (signCostSourceLoop parameter data message (data.step message) attempts ρ) budget s),
        ∀ r, out.1.1 = some r → PairInv parameter data message out.2 := by
  intro attempts
  induction attempts with
  | zero =>
      intro budget s ρ hinv out hout _ _
      change out ∈ support (interp tg initial model (pure none) budget s) at hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hinv
  | succ attempts ih =>
      intro budget s ρ hinv out hout r hr
      rw [signCostSourceLoop_succ, trialReads] at hout
      obtain ⟨u, b, s', o, _, hs', _, hother, ho, hres, _, hst⟩ :=
        all_read_support tg initial model _ (pblk_injective parameter data message ρ) (hparse ρ) s
          _ budget out hout (by rw [hr]; simp)
      rw [hst]
      rw [hres] at hr
      have hinv1 : PairInv parameter data message s' := by
        intro ρ'
        by_cases hρ : ρ' = ρ
        · subst hρ
          refine ⟨fun h => absurd ((hs' firstCall).symm.trans h) (by simp), fun _ _ call => ?_⟩
          rw [hs' call]
          rfl
        · have hsame : ∀ call, s'.cache (pblk parameter data message ρ' call) =
              s.cache (pblk parameter data message ρ' call) := fun call =>
            hother _ fun call' => pblk_ne_of_ne parameter data message hρ call call'
          exact ⟨fun h call => (hsame call).trans ((hinv ρ').1 ((hsame firstCall).symm.trans h) call),
            fun u0 h0 call => (hsame call) ▸ (hinv ρ').2 u0 ((hsame firstCall).symm.trans h0) call⟩
      by_cases hl : Landed parameter (pairIndex u)
      · rw [if_pos hl] at ho
        have hkeep := finish_keeps_msg tg initial model parameter data message ρ b s' o ho
        have hall := finish_pcache tg initial model parameter data message hparse ρ b s' o ho
          (by rw [hr]; simp)
        intro ρ'
        by_cases hρ : ρ' = ρ
        · subst hρ
          refine ⟨fun h call => ?_, fun _ _ call => hall call⟩
          exfalso
          have hs := hall firstCall
          rw [show o.2.cache (pblk parameter data message ρ' firstCall) = none from h] at hs
          simp at hs
        · have hcall : ∀ call, o.2.cache (pblk parameter data message ρ' call) =
              s'.cache (pblk parameter data message ρ' call) := fun call =>
            hkeep _ (msgInput_digestInput parameter data.root message ρ' call)
              fun c' => pblk_ne_of_ne parameter data message hρ call c'
          refine ⟨fun h call => (hcall call).trans ((hinv1 ρ').1 ((hcall firstCall).symm.trans h) call),
            fun v h0 call => ?_⟩
          rw [hcall call]
          exact (hinv1 ρ').2 v ((hcall firstCall).symm.trans h0) call
      · rw [if_neg hl] at ho
        exact ih _ s' _ hinv1 o ho r hr

/-- **The scan signer keeps the pair invariant** of a call that completes. -/
theorem source_pairInv (hparse : ∀ ρ call, model.parse (pblk parameter data message ρ call) = none)
    (budget : ℕ) (s : DebtState HashInput HashOutput Coordinate)
    (hinv : PairInv parameter data message s) :
    ∀ out ∈ support (interp tg initial model (signCostSource parameter data message) budget s),
      ∀ r, out.1.1 = some r → PairInv parameter data message out.2 := by
  intro out hout r hr
  unfold signCostSource at hout
  rw [interp_liftProb_bind, support_bind] at hout
  obtain ⟨ρ, _, hout⟩ := Set.mem_iUnion₂.1 hout
  exact scan_pairInv tg initial model parameter data message hparse _ budget s ρ hinv out hout r hr

/-- The scan only queries message inputs of the signed message. -/
theorem avoids_scan :
    ∀ attempts ρ, Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate)
      (fun x => IsMsgInput x ∧ ∀ ρ call, x ≠ pblk parameter data message ρ call)
      (signCostSourceLoop parameter data message (data.step message) attempts ρ) := by
  intro attempts
  induction attempts with
  | zero => intro ρ; exact avoids_pure _ _
  | succ attempts ih =>
      intro ρ
      rw [signCostSourceLoop_succ, trialReads]
      refine avoids_bind _ (avoids_sequenceFin _ _ fun call => avoids_read _ _ fun hx => hx.2 ρ call rfl)
        fun outputs => ?_
      split_ifs
      · rw [finishCostSource_eq]
        exact avoids_bind _ (avoids_sequenceFin _ _ fun call =>
          avoids_read _ _ fun hx => hx.2 ρ call rfl)
          fun _ => avoids_mono (fun x hx => hx.1) (avoids_finishRest parameter data message ρ _)
      · exact ih _

theorem avoids_source :
    Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate)
      (fun x => IsMsgInput x ∧ ∀ ρ call, x ≠ pblk parameter data message ρ call)
      (signCostSource parameter data message) :=
  avoids_bind _ (avoids_liftProb _ _) fun ρ => avoids_scan parameter data message _ ρ

end Post

end FORS.Security.GraphView
