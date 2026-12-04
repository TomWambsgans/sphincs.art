import FORS.SeedGame.Eliminate
import FORS.SeedGame.Collision
import FORS.Classification.Win

/-!
# Proof of seed: a seed must be touched, and each touched seed is fresh

In the seed-free run (`seedRun`), the adversary's answers are `graphFn`: the honest graph is
programmed, and every input that names a seed is read from the uniform table. A win is key
generation from the candidate seed `x` giving the public key, and key generation from `x` queries
`tag || x || 0`: the run touches the derivations of `x` (`SeedSet P x`, `win_touches`).

For each seed `y`, whether the run touches `SeedSet P y` does not depend on the table there
(`probEvent_hits_congr`), while whether `Gen(y)` is the public key does, and only through
`P`'s derivation `tag || y || 0` and the secrets `P || ADRS || y`. Resampling these entries
(`Resample.evalDist_overwrite`) makes them independent uniform values: `y` is a seed of the public
key with probability `2^-D` (its parameter) times the probability that uniform secrets give the
public root (`touched_good_eq`). A run touches at most `q` seeds, so a win has probability at most
`q · 2^-D` times that root probability (`probEvent_win_le`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (128, 160 or 192). -/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame.Wald

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness Tree Resample Collision Short HiddenBridge

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### Runs under a fixed answer function -/

section Runs

variable (f : HashInput → HashOutput) (table : HiddenGraph.Table)

theorem costRun_bind_support {α β : Type} (oa : OracleComp CostSpec α)
    (k : α → OracleComp CostSpec β) (result : β × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (oa >>= k))) :
    ∃ first ∈ support (costRun f table oa), ∃ second ∈ support (costRun f table (k first.1)),
      result = (second.1, first.2 ++ second.2) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      refine ⟨(value, []), by rw [costRun_pure]; simp, result, ?_, by simp⟩
      simpa only [pure_bind] using hresult
  | query_bind input next ih =>
      rw [bind_assoc, costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      obtain ⟨first, hfirst, second, hsecond, rfl⟩ := ih answer inner hinner
      refine ⟨(first.1, recorded input ++ first.2), ?_, second, hsecond, ?_⟩
      · rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨first, hfirst, rfl⟩⟩
      · simp only [List.append_assoc]

/-- A lifted hash computation evaluates with the fixed function and records its queried inputs. -/
theorem costRun_liftHash_support {α : Type} (oa : OracleComp HashSpec α)
    (result : α × List (Entry HashInput))
    (hresult : result ∈ support (costRun f table (liftM oa : OracleComp CostSpec α))) :
    result = (evalWithAnswerFn f oa, (queriedInputs f oa).map Sum.inl) := by
  induction oa using OracleComp.inductionOn generalizing result with
  | pure value =>
      rw [liftM_pure, costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      rw [hresult]
      simp
  | query_bind input next ih =>
      rw [liftM_bind] at hresult
      change result ∈ support (costRun f table
        (liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= fun answer =>
          (liftM (next answer) : OracleComp CostSpec α))) at hresult
      rw [costRun_query_bind, mem_support_bind_iff] at hresult
      obtain ⟨answer, hanswer, hresult⟩ := hresult
      have hanswer' : answer = f input := by
        simp [fixedCostP] at hanswer
        exact hanswer
      subst answer
      rw [support_map] at hresult
      obtain ⟨inner, hinner, rfl⟩ := hresult
      rw [ih _ inner hinner]
      simp only [recorded, queriedInputs_query_bind, List.map_cons, List.singleton_append]
      rfl

/-- A capped run that returns a value is a run of the program. -/
theorem costRun_cap_support {α : Type} (computation : OracleComp CostSpec α) (budget : Nat)
    (value : α) (entries : List (Entry HashInput))
    (hresult : (some value, entries) ∈ support (costRun f table (cap computation budget))) :
    (value, entries) ∈ support (costRun f table computation) := by
  induction computation using OracleComp.inductionOn generalizing budget entries with
  | pure value' =>
      rw [cap_pure', costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
      simp only [Prod.mk.injEq, Option.some.injEq] at hresult
      obtain ⟨rfl, rfl⟩ := hresult
      rw [costRun_pure]
      simp
  | query_bind input next ih =>
      rw [cap_query_bind'] at hresult
      split at hresult
      · rw [costRun_query_bind, mem_support_bind_iff] at hresult
        obtain ⟨answer, hanswer, hresult⟩ := hresult
        rw [support_map] at hresult
        obtain ⟨tail, htail, heq⟩ := hresult
        obtain ⟨tail1, tail2⟩ := tail
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [costRun_query_bind, mem_support_bind_iff]
        exact ⟨answer, hanswer, by rw [support_map]; exact ⟨(value, tail2), ih answer _ tail2 htail, rfl⟩⟩
      · rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hresult
        simp at hresult

/-- Two answer functions that agree off the marked inputs hit them with the same probability. -/
theorem probEvent_hits_congr (f' : HashInput → HashOutput) (marked : HashInput → Prop)
    (hagree : ∀ input, ¬marked input → f input = f' input) {α : Type}
    (computation : OracleComp CostSpec α) :
    Pr[fun result => Hits marked result.2 | costRun f table computation] =
      Pr[fun result => Hits marked result.2 | costRun f' table computation] := by
  induction computation using OracleComp.inductionOn with
  | pure value => rw [costRun_pure, costRun_pure]
  | query_bind input next ih =>
      by_cases hmarked : ∃ bytes, input = .inl (.inr (.inl bytes)) ∧ marked bytes
      · obtain ⟨bytes, rfl, hbytes⟩ := hmarked
        have hone : ∀ g : HashInput → HashOutput, Pr[fun result => Hits marked result.2 |
            costRun g table (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= next)] = 1 := by
          intro g
          rw [probEvent_eq_one_iff]
          refine ⟨by simp, fun result hresult => ?_⟩
          rw [costRun_query_bind, mem_support_bind_iff] at hresult
          obtain ⟨answer, _, hmap⟩ := hresult
          rw [support_map] at hmap
          obtain ⟨tail, _, rfl⟩ := hmap
          exact ⟨bytes, by simp [recorded], hbytes⟩
        rw [hone f, hone f']
      · have hsame : fixedCostP f table input = fixedCostP f' table input := by
          rcases input with (draw | (bytes | coordinate)) | amount
          · rfl
          · simp only [fixedCostP]
            rw [hagree bytes (fun h => hmarked ⟨bytes, rfl, h⟩)]
          · rfl
          · rfl
        have hnot : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬marked bytes :=
          fun bytes heq h => hmarked ⟨bytes, heq, h⟩
        rw [costRun_query_bind, costRun_query_bind, hsame]
        simp only [probEvent_bind_eq_tsum, probEvent_map]
        refine tsum_congr fun answer => ?_
        congr 1
        have hhit : (fun result : α × List (Entry HashInput) => Hits marked result.2) ∘
            (fun result : α × List (Entry HashInput) => (result.1, recorded input ++ result.2)) =
            fun result => Hits marked result.2 := by
          funext result
          exact propext (hits_append_recorded marked input result.2 hnot)
        rw [hhit]
        exact ih answer

end Runs

/-! ### A win touches the candidate -/

/-- The inputs that name the seed `y` for the parameter `P`: `tag || y || 0` and `P || ADRS || y`. -/
def SeedSet (parameter : PublicParameter) (seed : MasterSeed) (input : HashInput) : Prop :=
  input = seedHashInput seed 0 ∨ ∃ domain, input = keygenHashInput parameter domain seed

/-- The seed gives the public key under `g`. -/
def Good (g : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed) : Prop :=
  (evalWithAnswerFn g (Seeded.keygenFromSeed seed :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey))).1 = pk

theorem queriedInputs_keygen (g : QueryImpl HashSpec Id) (seed : MasterSeed) :
    seedHashInput seed 0 ∈ queriedInputs g (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) := by
  have h : (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) =
      (deriveParameter seed : OracleComp HashSpec PublicParameter) >>= fun parameter => do
        let prf ← derivePrf seed
        let root ← Seeded.treeRoot parameter topLayer rootTree seed
        return (⟨root, parameter⟩, ⟨seed, parameter, root, prf⟩) := rfl
  rw [h, queriedInputs_bind]
  have hp : queriedInputs g (deriveParameter seed : OracleComp HashSpec PublicParameter) =
      [seedHashInput seed 0] := by
    change queriedInputs g (liftM (HashSpec.query (seedHashInput seed 0)) >>=
      fun answer => pure (truncateHash answer)) = _
    rw [queriedInputs_query_bind, queriedInputs_pure]
  rw [hp]
  simp

/-- A winning run of the seed-free seed game touches the derivations of a seed whose key is the
public key. -/
theorem win_touches (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable)
    (result : Option Bool × List (Entry HashInput))
    (hresult : result ∈ support (seedRun adversary q material answers table rnd))
    (hwin : Win result) :
    ∃ seed, Hits (SeedSet (SeedModel.parameter material) seed) result.2 ∧
      Good (graphFn material answers table)
        ⟨(publicData (labelsOf material answers) (highsOf rnd)).root, SeedModel.parameter material⟩
        seed := by
  obtain ⟨value, hvalue, rfl⟩ := hwin
  obtain ⟨out, entries⟩ := result
  simp only at hvalue
  subst hvalue
  unfold seedRun at hresult
  have hrun := costRun_cap_support _ _ _ _ _ _ hresult
  unfold seedCostGame at hrun
  obtain ⟨_, _, second, hsecond, heq⟩ := costRun_bind_support _ _ _ _ _ hrun
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hsecond1, rfl⟩ := heq
  unfold seedCostRest at hsecond
  obtain ⟨inter, _, third, hthird, heq3⟩ := costRun_bind_support _ _ _ _ _ hsecond
  obtain ⟨⟨candidate, log⟩, interEntries⟩ := inter
  obtain ⟨keysR, hkeysR, fourth, hfourth, heq4⟩ := costRun_bind_support _ _ _ _ _ hthird
  rw [costRun_liftHash_support _ _ _ _ hkeysR] at hfourth heq4
  rw [costRun_pure, support_pure, Set.mem_singleton_iff] at hfourth
  subst hfourth
  refine ⟨candidate, ?_, ?_⟩
  · refine ⟨seedHashInput candidate 0, ?_, Or.inl rfl⟩
    rw [heq3, heq4]
    simp only [List.mem_append, List.mem_map]
    exact Or.inr (Or.inr (Or.inl ⟨_, queriedInputs_keygen _ candidate, rfl⟩))
  · have h1 : third.1 = true := by
      rw [heq3] at hsecond1
      exact hsecond1.symm
    rw [heq4] at h1
    simpa [Good] using h1

/-! ### Resampling a seed's derivations -/

/-- A union bound over a countable family of events. -/
theorem probEvent_exists_le_tsum {α ι : Type} (mx : ProbComp α) (event : ι → α → Prop) :
    Pr[fun x => ∃ i, event i x | mx] ≤ ∑' i, Pr[event i | mx] := by
  simp only [probEvent_eq_tsum_ite]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact le_trans (le_of_eq (by simp [hi])) (ENNReal.le_tsum i)
  · exact zero_le

section Fixed

variable (material : Material) (answers : CanonicalGraphLabels)

theorem graphFn_congr (table table' : Eager.Table) (input : HashInput)
    (h : ∀ hs : IsShort input, table ⟨input, hs⟩ = table' ⟨input, hs⟩) :
    graphFn material answers table input = graphFn material answers table' input := by
  by_cases hs : IsShort input <;> simp [graphFn, extend, hs, h]

theorem graphFn_seed (table : Eager.Table) (input : HashInput) (hs : IsShort input)
    (hnot : ∀ parameter domain payload, input ≠ tweakableHashInput parameter domain payload) :
    graphFn material answers table input = table ⟨input, hs⟩ := by
  unfold graphFn extend graphCache
  rw [HiddenGraph.programGraphCache_preserves_other (hmiss := fun position _ heq =>
    hnot _ _ _ heq)]
  simp [hs]

end Fixed

/-- `tag || y || 0` as a short input. -/
def dpt (seed : MasterSeed) : ShortIn :=
  ⟨seedHashInput seed 0, by have := bound_ge; have := hashBytes_le; simp only [IsShort, seedHashInput_length]; omega⟩

/-- `P || ADRS || y` as a short input. -/
def kpt (parameter : PublicParameter) (seed : MasterSeed) (domain : KeygenDomain) : ShortIn :=
  ⟨keygenHashInput parameter domain seed, by
    have := bound_ge; have := hashBytes_le; simp only [IsShort, keygenHashInput_length']; omega⟩

theorem kpt_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (kpt parameter seed) := by
  intro d d' h
  exact (keygenInput_injective (congrArg Subtype.val h)).2.1

theorem kpt_ne_dpt (parameter : PublicParameter) (seed : MasterSeed) (domain : KeygenDomain) :
    kpt parameter seed domain ≠ dpt seed := by
  intro h
  have := congrArg (fun i : ShortIn => i.val.length) h
  simp only [kpt, dpt, keygenHashInput_length', seedHashInput_length] at this
  omega

noncomputable instance : SampleableType (Unit → HashOutput) := SampleableType.ofFintype _

/-- The table with `tag || y || 0` set to `u1 ()` and every `P || ADRS || y` set to `u2 ADRS`. -/
noncomputable def resample (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u1 : Unit → HashOutput) (u2 : Outputs) : Eager.Table :=
  overwrite (kpt parameter seed) (overwrite (fun _ : Unit => dpt seed) table u1) u2

theorem unit_injective (seed : MasterSeed) : Function.Injective (fun _ : Unit => dpt seed) :=
  fun _ _ _ => rfl

theorem resample_dpt (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u1 : Unit → HashOutput) (u2 : Outputs) :
    resample parameter seed table u1 u2 (dpt seed) = u1 () := by
  unfold resample
  rw [overwrite_apply_of_not _ _ (fun d => kpt_ne_dpt parameter seed d)]
  exact overwrite_apply (unit_injective seed) table u1 ()

theorem resample_kpt (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u1 : Unit → HashOutput) (u2 : Outputs) (domain : KeygenDomain) :
    resample parameter seed table u1 u2 (kpt parameter seed domain) = u2 domain :=
  overwrite_apply (kpt_injective parameter seed) _ u2 domain

theorem resample_other (parameter : PublicParameter) (seed : MasterSeed) (table : Eager.Table)
    (u1 : Unit → HashOutput) (u2 : Outputs) (input : ShortIn) (hd : input ≠ dpt seed)
    (hk : ∀ domain, input ≠ kpt parameter seed domain) :
    resample parameter seed table u1 u2 input = table input := by
  unfold resample
  rw [overwrite_apply_of_not _ _ (fun d h => hk d h.symm),
    overwrite_apply_of_not _ _ (fun _ h => hd h.symm)]

section Seed

variable (material : Material) (answers : CanonicalGraphLabels) (parameter : PublicParameter)
  (seed : MasterSeed) (table : Eager.Table) (u1 : Unit → HashOutput) (u2 : Outputs)

theorem graphFn_resample_tweak (parameter' : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    graphFn material answers (resample parameter seed table u1 u2)
        (tweakableHashInput parameter' domain payload) =
      graphFn material answers table (tweakableHashInput parameter' domain payload) := by
  refine graphFn_congr material answers _ _ _ (fun hs => resample_other _ _ _ _ _ _ ?_ ?_)
  · intro h
    have := congrArg (fun i : ShortIn => i.val.length) h
    simp only [dpt, tweakableHashInput_length', seedHashInput_length] at this
    have := hashBytes_ge
    omega
  · intro d h
    exact keygenInput_ne_hashInput _ _ _ _ _ _ (congrArg Subtype.val h).symm

theorem graphFn_resample_off (input : HashInput) (hnot : ¬SeedSet parameter seed input) :
    graphFn material answers (resample parameter seed table u1 u2) input =
      graphFn material answers table input := by
  refine graphFn_congr material answers _ _ _ (fun hs => resample_other _ _ _ _ _ _ ?_ ?_)
  · intro h
    exact hnot (Or.inl (congrArg Subtype.val h))
  · intro d h
    exact hnot (Or.inr ⟨d, congrArg Subtype.val h⟩)

/-- `y` is a seed of `⟨root, P⟩` under the resampled table exactly when its parameter entry
starts with `P` and its secret entries give the root. -/
theorem good_resample (root : Digest) :
    Good (graphFn material answers (resample parameter seed table u1 u2)) ⟨root, parameter⟩ seed ↔
      truncateHash (u1 ()) = parameter ∧
        rootVal (graphFn material answers table) parameter (secretsOfOutputs u2) = root := by
  have hd : graphFn material answers (resample parameter seed table u1 u2) (seedHashInput seed 0) =
      u1 () := by
    rw [graphFn_seed material answers _ (seedHashInput seed 0) (dpt seed).2 (fun p d payload h => by
      have := congrArg List.length h
      rw [seedHashInput_length, tweakableHashInput_length'] at this
      have := hashBytes_ge
      omega)]
    exact resample_dpt parameter seed table u1 u2
  have hk : ∀ domain, graphFn material answers (resample parameter seed table u1 u2)
      (keygenHashInput parameter domain seed) = u2 domain := by
    intro domain
    rw [graphFn_seed material answers _ (keygenHashInput parameter domain seed)
      (kpt parameter seed domain).2 (fun p d payload h => keygenInput_ne_hashInput _ _ _ _ _ _ h)]
    exact resample_kpt parameter seed table u1 u2 domain
  have htweak : TweakAgree (graphFn material answers (resample parameter seed table u1 u2))
      (graphFn material answers table) parameter :=
    fun domain payload => graphFn_resample_tweak material answers parameter seed table u1 u2 _ _ _
  unfold Good
  rw [eval_keygenFromSeed, hd]
  constructor
  · intro h
    simp only [PublicKey.mk.injEq] at h
    obtain ⟨hroot, hparam⟩ := h
    refine ⟨hparam, ?_⟩
    rw [hparam] at hroot
    rw [← hroot, ← rootVal_congr htweak]
    congr 1
    funext domain
    simp only [secretsOf, secretsOfOutputs, hk]
  · rintro ⟨hparam, hroot⟩
    rw [hparam]
    simp only [PublicKey.mk.injEq, and_true]
    rw [rootVal_congr htweak, ← hroot]
    congr 1
    funext domain
    simp only [secretsOf, secretsOfOutputs, hk]

end Seed

/-- Averaging over a uniform table is averaging over the table overwritten on the image of an
injective map. -/
theorem tsum_overwrite {J : Type} [Fintype J] [DecidableEq J] [SampleableType (J → HashOutput)]
    {ι : J → ShortIn} (hι : Function.Injective ι) (Φ : Eager.Table → ℝ≥0∞) :
    ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] * Φ table =
      ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
        ∑' u, Pr[= u | ($ᵗ (J → HashOutput) : ProbComp (J → HashOutput))] *
          Φ (overwrite ι table u) := by
  have h := evalDist_overwrite (D := ShortIn) (R := HashOutput) hι
  rw [evalDist_ext_iff] at h
  calc _ = ∑' table, Pr[= table | (do
          let g ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let u ← ($ᵗ (J → HashOutput) : ProbComp (J → HashOutput))
          pure (overwrite ι g u))] * Φ table := tsum_congr fun table => by rw [h table]
    _ = _ := by
      rw [tsum_probOutput_bind_mul]
      refine tsum_congr fun table => ?_
      congr 1
      rw [tsum_probOutput_bind_mul]
      refine tsum_congr fun u => ?_
      rw [tsum_probOutput_pure_mul]

/-- The probability that uniform secrets give the root `root` under `g`. -/
noncomputable def rootProb (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (root : Digest) : ℝ≥0∞ :=
  Pr[fun v : Outputs => rootVal g parameter (secretsOfOutputs v) = root |
    ($ᵗ Outputs : ProbComp Outputs)]

theorem tsum_indicator (mx : ProbComp (Unit → HashOutput)) (event : (Unit → HashOutput) → Prop)
    [DecidablePred event] :
    ∑' u, Pr[= u | mx] * (if event u then 1 else 0) = Pr[event | mx] := by
  rw [probEvent_eq_tsum_ite]
  refine tsum_congr fun u => ?_
  by_cases h : event u <;> simp [h]

/-- **One seed.** Weighting a quantity that does not see a seed's derivations by whether the
seed gives the public key is weighting it by `2^-D` times the root probability. -/
theorem touched_good_eq (material : Material) (answers : CanonicalGraphLabels)
    (parameter : PublicParameter) (root : Digest) (seed : MasterSeed)
    (H : Eager.Table → ℝ≥0∞)
    (hH : ∀ table u1 u2, H (resample parameter seed table u1 u2) = H table) :
    ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
        (H table * (if Good (graphFn material answers table) ⟨root, parameter⟩ seed then 1 else 0)) =
      ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
        (H table * (eps * rootProb (graphFn material answers table) parameter root)) := by
  rw [tsum_overwrite (kpt_injective parameter seed), tsum_overwrite (unit_injective seed)]
  refine tsum_congr fun table => ?_
  congr 1
  have hstep : ∀ (u1 : Unit → HashOutput) (u2 : Outputs),
      H (overwrite (kpt parameter seed) (overwrite (fun _ : Unit => dpt seed) table u1) u2) *
        (if Good (graphFn material answers
            (overwrite (kpt parameter seed) (overwrite (fun _ : Unit => dpt seed) table u1) u2))
            ⟨root, parameter⟩ seed then 1 else 0) =
      H table * ((if truncateHash (u1 ()) = parameter then 1 else 0) *
        (if rootVal (graphFn material answers table) parameter (secretsOfOutputs u2) = root
          then 1 else 0)) := by
    intro u1 u2
    have hres : overwrite (kpt parameter seed) (overwrite (fun _ : Unit => dpt seed) table u1) u2 =
        resample parameter seed table u1 u2 := rfl
    rw [hres, hH, good_resample]
    by_cases ha : truncateHash (u1 ()) = parameter <;>
      by_cases hb : rootVal (graphFn material answers table) parameter (secretsOfOutputs u2) = root <;>
      simp [ha, hb]
  simp only [hstep]
  have hinner : ∀ u1 : Unit → HashOutput,
      ∑' u2, Pr[= u2 | ($ᵗ Outputs : ProbComp Outputs)] *
        (H table * ((if truncateHash (u1 ()) = parameter then 1 else 0) *
          (if rootVal (graphFn material answers table) parameter (secretsOfOutputs u2) = root
            then 1 else 0))) =
        H table * ((if truncateHash (u1 ()) = parameter then 1 else 0) *
          rootProb (graphFn material answers table) parameter root) := by
    intro u1
    rw [rootProb, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u2 => ?_
    split <;> simp [mul_comm]
  simp only [hinner]
  have hpoint := probEvent_point (D := Unit) (R := HashOutput) ()
    (fun u => truncateHash u = parameter)
  rw [probEvent_truncate_eq] at hpoint
  calc _ = ∑' u1 : Unit → HashOutput, H table * rootProb (graphFn material answers table) parameter root *
        (Pr[= u1 | ($ᵗ (Unit → HashOutput) : ProbComp _)] *
          (if truncateHash (u1 ()) = parameter then 1 else 0)) := tsum_congr fun u1 => by ring
    _ = H table * rootProb (graphFn material answers table) parameter root *
        ∑' u1 : Unit → HashOutput, Pr[= u1 | ($ᵗ (Unit → HashOutput) : ProbComp _)] *
          (if truncateHash (u1 ()) = parameter then 1 else 0) := ENNReal.tsum_mul_left
    _ = _ := by
        rw [tsum_indicator, hpoint]
        ring

/-- A capped run touches at most `q` seeds. -/
theorem tsum_hits_le (parameter : PublicParameter) (q : Nat) (entries : List (Entry HashInput))
    (hcost : traceCost entries ≤ q) :
    ∑' seed : MasterSeed, (if Hits (SeedSet parameter seed) entries then 1 else 0 : ℝ≥0∞) ≤ q := by
  let ordinary : List HashInput := entries.filterMap fun entry => match entry with
    | .inl input => some input
    | .inr _ => none
  have hsub : (Finset.univ.filter fun seed : MasterSeed => Hits (SeedSet parameter seed) entries) ⊆
      (ordinary.filterMap SeedGuess.parseSeed).toFinset := by
    intro seed hseed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hseed
    obtain ⟨input, hmem, hset⟩ := hseed
    have hhit : SeedGuess.SeedHit input seed := by
      rcases hset with h | ⟨domain, h⟩
      · exact Or.inr ⟨0, h.symm⟩
      · exact Or.inl ⟨parameter, domain, h.symm⟩
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨input, ?_, (SeedGuess.parseSeed_eq_some_iff input seed).mpr hhit⟩
    simp only [ordinary, List.mem_filterMap]
    exact ⟨.inl input, hmem, rfl⟩
  have hcard := (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans
    ((List.length_filterMap_le _ _).trans ((ordinary_length_le_cost entries).trans hcost)))
  rw [tsum_fintype, Finset.sum_boole]
  exact_mod_cast hcard

/-- The seed-free run of a table touches at most `q` seeds on average. -/
theorem tsum_probEvent_hits_le (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ∑' seed, Pr[fun result => Hits (SeedSet (SeedModel.parameter material) seed) result.2 |
      seedRun adversary q material answers table rnd] ≤ q := by
  simp only [probEvent_eq_tsum_ite]
  rw [ENNReal.tsum_comm]
  calc _ ≤ ∑' result, Pr[= result | seedRun adversary q material answers table rnd] * (q : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun result => ?_
        by_cases hres : result ∈ support (seedRun adversary q material answers table rnd)
        · have hcost := costRun_cap_cost_le _ _ _ q result hres
          calc _ = ∑' seed, Pr[= result | seedRun adversary q material answers table rnd] *
                (if Hits (SeedSet (SeedModel.parameter material) seed) result.2 then 1 else 0) :=
                tsum_congr fun seed => by split <;> simp
            _ = _ * ∑' seed, (if Hits (SeedSet (SeedModel.parameter material) seed) result.2
                then 1 else 0) := ENNReal.tsum_mul_left
            _ ≤ _ := mul_le_mul' le_rfl (tsum_hits_le _ q result.2 hcost)
        · rw [probOutput_eq_zero_of_not_mem_support hres]
          simp
    _ ≤ q := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le tsum_probOutput_le_one

/-- **The seed-free win.** For fixed material, labels and randomizers, a win has probability at
most `q · 2^-D` times the probability that uniform secrets give the public root. -/
theorem probEvent_win_le (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (rnd : RTable) :
    Pr[Win | ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
        seedRun adversary q material answers table rnd] ≤
      q * eps * Pr[fun x : Eager.Table × Outputs =>
          rootVal (graphFn material answers x.1) (SeedModel.parameter material)
            (secretsOfOutputs x.2) = (publicData (labelsOf material answers) (highsOf rnd)).root |
        do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v)] := by
  set parameter := SeedModel.parameter material
  set root := (publicData (labelsOf material answers) (highsOf rnd)).root
  let hits : MasterSeed → Eager.Table → ℝ≥0∞ := fun seed table =>
    Pr[fun result => Hits (SeedSet parameter seed) result.2 |
      seedRun adversary q material answers table rnd]
  have hper : ∀ table, Pr[Win | seedRun adversary q material answers table rnd] ≤
      ∑' seed, hits seed table *
        (if Good (graphFn material answers table) ⟨root, parameter⟩ seed then 1 else 0) := by
    intro table
    calc _ ≤ Pr[fun result => ∃ seed, Hits (SeedSet parameter seed) result.2 ∧
          Good (graphFn material answers table) ⟨root, parameter⟩ seed |
          seedRun adversary q material answers table rnd] :=
          probEvent_mono fun result hres hwin =>
            win_touches adversary q material answers table rnd result hres hwin
      _ ≤ _ := probEvent_exists_le_tsum _ _
      _ = _ := tsum_congr fun seed => by
          by_cases hgood : Good (graphFn material answers table) ⟨root, parameter⟩ seed
          · simp only [hgood, and_true, if_true, mul_one]
            rfl
          · simp [hgood]
  have hinv : ∀ seed table u1 u2, hits seed (resample parameter seed table u1 u2) = hits seed table := by
    intro seed table u1 u2
    simp only [hits, seedRun]
    exact probEvent_hits_congr _ _ _ _ (fun input hnot =>
      graphFn_resample_off material answers parameter seed table u1 u2 input hnot) _
  rw [probEvent_bind_eq_tsum]
  calc _ ≤ ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
        ∑' seed, hits seed table *
          (if Good (graphFn material answers table) ⟨root, parameter⟩ seed then 1 else 0) :=
        ENNReal.tsum_le_tsum fun table => mul_le_mul' le_rfl (hper table)
    _ = ∑' seed, ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
          (hits seed table *
            (if Good (graphFn material answers table) ⟨root, parameter⟩ seed then 1 else 0)) := by
        simp only [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ = ∑' seed, ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
          (hits seed table * (eps * rootProb (graphFn material answers table) parameter root)) :=
        tsum_congr fun seed => touched_good_eq material answers parameter root seed (hits seed)
          (hinv seed)
    _ = ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
          (eps * rootProb (graphFn material answers table) parameter root *
            ∑' seed, hits seed table) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun table => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun seed => ?_
        ring
    _ ≤ ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
          (eps * rootProb (graphFn material answers table) parameter root * q) :=
        ENNReal.tsum_le_tsum fun table => mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (tsum_probEvent_hits_le adversary q material answers table rnd))
    _ = q * eps * ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
          rootProb (graphFn material answers table) parameter root := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun table => ?_
        ring
    _ = _ := by
        congr 1
        rw [probEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        congr 1
        rw [rootProb, show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) =
            (fun v => (table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by rw [bind_pure_comp],
          probEvent_map]
        rfl

end FORS.SeedGame.Wald
