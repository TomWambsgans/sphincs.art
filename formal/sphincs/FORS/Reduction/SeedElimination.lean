import FORS.Reduction.WinValue

/-! **Seed elimination for the deterministic-randomizer game.** The SUF-CMA advantage against
`Seeded.sign` is at most the seed-free, budget-capped win probability of the internalized
memoizing adversary, plus `2 q / 2^256` for naming the hidden key: the seed (in a derivation input)
or `SK.prf` (in a randomizer input `SK.prf || P || M'`).

`SK.prf = H(tag || S || 1)` is a seed derivation, programmed with the rest of the key material, so it
is an independent uniform 256-bit value next to the seed. The eager table is split at the
randomizer inputs of that `SK.prf` into an independent uniform randomizer table; the two runs agree
until such an input is queried. Each query names the seed or `SK.prf` with probability at most
`2^-256` apiece, so the term stays `2 q / 2^256`. Memoizing and then averaging
the randomizer table (one base `R0` per message, each read at most once) gives the fresh-randomizer cost game. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Det

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView Reduce DetValue

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### Randomizer-derivation inputs -/

/-- This input derives a randomizer from the given `SK.prf`. -/
def RandHit (input : HashInput) (prf : HashOutput) : Prop :=
  ∃ parameter message, randomizerHashInput prf parameter message = input

theorem randHit_unique {input : HashInput} {prf prf' : HashOutput}
    (h : RandHit input prf) (h' : RandHit input prf') : prf = prf' := by
  obtain ⟨parameter, message, heq⟩ := h
  obtain ⟨parameter', message', heq'⟩ := h'
  exact (randomizerHashInput_injective (heq.trans heq'.symm)).1

theorem randHit_probability_le (input : HashInput) :
    Pr[RandHit input | ($ᵗ HashOutput : ProbComp HashOutput)] ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  rw [probEvent_uniformSample]
  have hcard : (Finset.univ.filter (RandHit input)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro prf hprf prf' hprf'
    exact randHit_unique (Finset.mem_filter.mp hprf).2 (Finset.mem_filter.mp hprf').2
  rw [show Fintype.card HashOutput = 2 ^ 256 by simp [hashOutputBits], Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

/-- The hidden key: the seed and `SK.prf`, independent and uniform. -/
noncomputable def sampleKeys : ProbComp (MasterSeed × HashOutput) := do
  let seed ← sampleMasterSeed
  let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
  return (seed, prf)

/-- The inputs whose answers the seed-free run must not see: a derivation from the seed, or a
randomizer derivation from `SK.prf`. -/
def Marked (keys : MasterSeed × HashOutput) (input : HashInput) : Prop :=
  SeedGuess.SeedHit input keys.1 ∨ RandHit input keys.2

/-- An event of the seed alone has its probability under the seed. -/
theorem probEvent_sampleKeys_le {P : MasterSeed → HashOutput → Prop} (bound : ℝ≥0∞)
    (h : ∀ seed, Pr[P seed | ($ᵗ HashOutput : ProbComp HashOutput)] ≤ bound) :
    Pr[fun keys => P keys.1 keys.2 | sampleKeys] ≤ bound := by
  unfold sampleKeys
  rw [probEvent_bind_eq_tsum]
  calc _ ≤ ∑' seed, Pr[= seed | sampleMasterSeed] * bound := by
        refine ENNReal.tsum_le_tsum fun seed => mul_le_mul' le_rfl ?_
        simp only [bind_pure_comp, probEvent_map]
        exact h seed
    _ ≤ bound := DetValue.tsum_prob_mul_le _ _

theorem marked_probability_le (input : HashInput) :
    Pr[fun keys => Marked keys input | sampleKeys] ≤ 2 / (2 : ℝ≥0∞) ^ 256 := by
  calc
    _ ≤ Pr[fun keys : MasterSeed × HashOutput => SeedGuess.SeedHit input keys.1 | sampleKeys] +
        Pr[fun keys : MasterSeed × HashOutput => RandHit input keys.2 | sampleKeys] :=
      probEvent_or_le _ _ _
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 256 + 1 / (2 : ℝ≥0∞) ^ 256 := by
      refine add_le_add ?_ (probEvent_sampleKeys_le (P := fun _ prf => RandHit input prf) _
        fun _ => randHit_probability_le input)
      unfold sampleKeys
      rw [probEvent_bind_eq_tsum]
      calc _ ≤ ∑' seed, Pr[= seed | sampleMasterSeed] *
            (if SeedGuess.SeedHit input seed then 1 else 0) := by
            refine ENNReal.tsum_le_tsum fun seed => mul_le_mul' le_rfl ?_
            simp only [bind_pure_comp, probEvent_map]
            split_ifs with hs
            · exact probEvent_le_one
            · simp [Function.comp_def, hs]
        _ = Pr[SeedGuess.SeedHit input | sampleMasterSeed] := by
            rw [probEvent_eq_tsum_ite]
            refine tsum_congr fun seed => ?_
            split_ifs <;> simp
        _ ≤ 1 / (2 : ℝ≥0∞) ^ 256 := SeedGuess.seedHit_probability_le input
    _ = _ := by rw [← ENNReal.add_div]; norm_num

/-- Ordinary entries of a trace. -/
def ordinaryCount : List (Entry HashInput) → Nat
  | [] => 0
  | .inl _ :: rest => ordinaryCount rest + 1
  | .inr _ :: rest => ordinaryCount rest

theorem ordinaryCount_le_traceCost (entries : List (Entry HashInput)) :
    ordinaryCount entries ≤ traceCost entries := by
  induction entries with
  | nil => simp [ordinaryCount, traceCost]
  | cons entry rest ih =>
      cases entry with
      | inl input => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega
      | inr amount => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega

theorem trace_marked_probability (entries : List (Entry HashInput)) :
    Pr[fun keys => Hits (Marked keys) entries | sampleKeys] ≤
      ordinaryCount entries * (2 / (2 : ℝ≥0∞) ^ 256) := by
  induction entries with
  | nil => simp [Hits, ordinaryCount]
  | cons entry rest ih =>
      cases entry with
      | inl input =>
          have hevent : (fun keys => Hits (Marked keys) (.inl input :: rest)) =
              fun keys => Marked keys input ∨ Hits (Marked keys) rest := by
            funext keys
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
                exact Or.inl hm
              · exact Or.inr ⟨x, hx, hm⟩
            · rintro (hm | ⟨x, hx, hm⟩)
              · exact ⟨input, List.mem_cons_self, hm⟩
              · exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          refine (probEvent_or_le _ _ _).trans ?_
          refine (add_le_add (marked_probability_le input) ih).trans (le_of_eq ?_)
          simp only [ordinaryCount, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rw [add_comm]
      | inr amount =>
          have hevent : (fun keys => Hits (Marked keys) (.inr amount :: rest)) =
              fun keys => Hits (Marked keys) rest := by
            funext keys
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
              · exact ⟨x, hx, hm⟩
            · rintro ⟨x, hx, hm⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          simpa only [ordinaryCount] using ih

/-- Naming the hidden seed or `SK.prf` in a key-independent run whose traces cost at most `q`. -/
theorem marked_hit_le {Ω : Type} (program : ProbComp Ω) (entries : Ω → List (Entry HashInput)) (q : ℕ)
    (hcost : ∀ result ∈ support program, traceCost (entries result) ≤ q) :
    Pr[fun pair : (MasterSeed × HashOutput) × Ω => Hits (Marked pair.1) (entries pair.2) |
      sampleKeys >>= fun keys => (fun result => (keys, result)) <$> program] ≤
      2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  calc
    _ = Pr[fun pair : (MasterSeed × HashOutput) × Ω => Hits (Marked pair.1) (entries pair.2) |
          program >>= fun result => (fun keys => (keys, result)) <$> sampleKeys] := by
      simp only [← bind_pure_comp]
      exact probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_bind_bind_swap _ _ _)
    _ ≤ ∑' result, Pr[= result | program] * (q * (2 / (2 : ℝ≥0∞) ^ 256)) := by
      rw [probEvent_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun result => ?_
      by_cases hr : result ∈ support program
      · refine mul_le_mul' le_rfl ?_
        rw [probEvent_map]
        refine (trace_marked_probability (entries result)).trans ?_
        refine mul_le_mul' ?_ le_rfl
        exact_mod_cast (ordinaryCount_le_traceCost _).trans (hcost result hr)
      · rw [probOutput_eq_zero_of_not_mem_support hr]
        simp
    _ ≤ q * (2 / (2 : ℝ≥0∞) ^ 256) := tsum_prob_mul_le _ _
    _ = 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]

/-! ### Splitting the eager table at the randomizer-derivation inputs of `SK.prf` -/

/-- The short input deriving the randomizer base of `message`. -/
def randIn (prf : HashOutput) (parameter : PublicParameter) (message : Message) : ShortIn :=
  ⟨randomizerHashInput prf parameter message, randomizerHashInput_short prf parameter message⟩

theorem randIn_injective {prf : HashOutput} {parameter : PublicParameter} {message message' : Message}
    (h : randIn prf parameter message = randIn prf parameter message') :
    message = message' :=
  (randomizerHashInput_injective (congrArg Subtype.val h)).2.2

/-- The table with its randomizer-derivation entries for `(SK.prf, parameter)` taken from `rnd`. -/
noncomputable def plant (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) : Eager.Table := fun input =>
  if h : ∃ message : Message, input = randIn prf parameter message then
    rnd (Classical.choose h)
  else table input

theorem plant_randIn (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (message : Message) :
    plant prf parameter table rnd (randIn prf parameter message) = rnd message := by
  have h : ∃ message' : Message,
      randIn prf parameter message = randIn prf parameter message' := ⟨message, rfl⟩
  rw [plant, dif_pos h]
  rw [randIn_injective (Classical.choose_spec h).symm]

theorem plant_other (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (input : ShortIn) (hinput : ∀ message, input ≠ randIn prf parameter message) :
    plant prf parameter table rnd input = table input := by
  rw [plant, dif_neg]
  rintro ⟨message, hmessage⟩
  exact hinput message hmessage

/-- Swap the randomizer entries of a table with an independent randomizer table. -/
noncomputable def swapPair (prf : HashOutput) (parameter : PublicParameter)
    (pair : Eager.Table × RTable) : Eager.Table × RTable :=
  (plant prf parameter pair.1 pair.2, fun message => pair.1 (randIn prf parameter message))

theorem swapPair_involutive (prf : HashOutput) (parameter : PublicParameter) :
    Function.Involutive (swapPair prf parameter) := by
  rintro ⟨table, rnd⟩
  simp only [swapPair, plant_randIn, Prod.mk.injEq, and_true]
  funext input
  by_cases h : ∃ message : Message, input = randIn prf parameter message
  · obtain ⟨message, rfl⟩ := h
    rw [plant_randIn]
  · have hother : ∀ message, input ≠ randIn prf parameter message :=
      fun message heq => h ⟨message, heq⟩
    rw [plant_other _ _ _ _ _ hother, plant_other _ _ _ _ _ hother]

noncomputable local instance pairSampleable : SampleableType (Eager.Table × RTable) :=
  SampleableType.ofFintype _

/-- A uniform table is a uniform table with its randomizer entries replaced by an independent
uniform randomizer table. -/
theorem evalDist_table_split {β : Type} (prf : HashOutput) (parameter : PublicParameter)
    (F : Eager.Table → ProbComp β) :
    𝒟[($ᵗ Eager.Table : ProbComp Eager.Table) >>= F] =
      𝒟[do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let rnd ← ($ᵗ RTable : ProbComp RTable)
        F (plant prf parameter table rnd)] := by
  have hfst : 𝒟[Prod.fst <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))] =
      𝒟[($ᵗ Eager.Table : ProbComp Eager.Table)] := evalDist_map_fst_uniformSample_prod
  have hswap : 𝒟[swapPair prf parameter <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))] =
      𝒟[($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))] :=
    evalDist_map_bijective_uniform_cross _ _ (swapPair_involutive prf parameter).bijective
  have hpair := evalDist_independent_uniform_pair (α := Eager.Table) (β := RTable)
  calc
    _ = 𝒟[(Prod.fst <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) >>= F] := by
      rw [evalDist_bind, evalDist_bind, hfst]
    _ = 𝒟[($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable)) >>= fun pair => F pair.1] := by
      rw [bind_map_left]
    _ = 𝒟[(swapPair prf parameter <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) >>=
          fun pair => F pair.1] := by
      rw [evalDist_bind, evalDist_bind, hswap]
    _ = 𝒟[($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable)) >>=
          fun pair => F (plant prf parameter pair.1 pair.2)] := by
      rw [bind_map_left]
      simp only [swapPair]
    _ = 𝒟[(do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let rnd ← ($ᵗ RTable : ProbComp RTable)
          pure (table, rnd)) >>= fun pair => F (plant prf parameter pair.1 pair.2)] := by
      rw [evalDist_bind, evalDist_bind, hpair]
    _ = _ := by simp only [bind_assoc, pure_bind]

/-! ### Splitting the randomizer table into base randomizers and step halves -/

/-- The step halves of a randomizer table. -/
def highsOf (rnd : RTable) : LTable := fun message => upperHash (rnd message)

/-- The step halves read back from a table are the kept parts of the given ones (the given ones at
16 bytes). -/
theorem highsOf_joinTable (lows highs : LTable) :
    highsOf (joinTable lows highs) = fun message => clipHigh (highs message) := by
  funext message
  exact upperHash_joinHalves _ _

theorem joinTable_clipHigh (lows highs : LTable) :
    joinTable lows (fun message => clipHigh (highs message)) = joinTable lows highs := by
  funext message
  exact joinHalves_clipHigh _ _

noncomputable local instance halvesSampleable : SampleableType (LTable × LTable) :=
  SampleableType.ofFintype _

/-- Every randomizer table is the join of the same number of pairs of tables: its base randomizers
are read back, and so are its step halves up to the bits that a hash output drops (none at 16
bytes). -/
theorem card_fiber_joinTable (rnd : RTable) :
    (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd).card =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).card := by
  have h : (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd) =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).map
        ⟨fun highs => ((fun message => truncateHash (rnd message)),
            (fun message => highs message + upperHash (rnd message))),
          fun left right heq => funext fun message => by
            have h := congrArg (· - upperHash (rnd message))
              (congrFun (congrArg Prod.snd heq) message)
            simpa only [BitVec.add_sub_cancel] using h⟩ := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hpair
      have hjoin : ∀ message, joinHalves (pair.1 message) (pair.2 message) = rnd message :=
        fun message => congrFun hpair message
      refine ⟨fun message => pair.2 message - upperHash (rnd message), fun message => ?_, ?_⟩
      · rw [← clipHigh_add_eq_iff _ (upperHash (rnd message)), BitVec.sub_add_cancel,
          clipHigh_upperHash, ← hjoin message, upperHash_joinHalves]
      · refine Prod.ext (funext fun message => ?_) (funext fun message => ?_)
        · show truncateHash (rnd message) = pair.1 message
          rw [← hjoin message, truncateHash_joinHalves]
        · show pair.2 message - upperHash (rnd message) + upperHash (rnd message) = pair.2 message
          exact BitVec.sub_add_cancel _ _
    · rintro ⟨highs, hzero, rfl⟩
      funext message
      show joinHalves (truncateHash (rnd message)) (highs message + upperHash (rnd message)) =
        rnd message
      rw [← joinHalves_clipHigh, (clipHigh_add_eq_iff _ _).2 (hzero message), joinHalves_clipHigh,
        joinHalves_truncate]
  rw [h, Finset.card_map]

/-- A uniform randomizer table is a uniform table of step halves and an independent uniform table
of base randomizers. -/
theorem evalDist_rtable_split {β : Type} (F : RTable → ProbComp β) :
    𝒟[($ᵗ RTable : ProbComp RTable) >>= F] =
      𝒟[do
        let highs ← ($ᵗ LTable : ProbComp LTable)
        let lows ← ($ᵗ LTable : ProbComp LTable)
        F (joinTable lows highs)] := by
  have hjoin : 𝒟[(fun pair : LTable × LTable => joinTable pair.1 pair.2) <$>
      ($ᵗ (LTable × LTable) : ProbComp (LTable × LTable))] = 𝒟[($ᵗ RTable : ProbComp RTable)] := by
    exact evalDist_map_uniform_of_fiber (fun pair : LTable × LTable => joinTable pair.1 pair.2)
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).card
      (fun rnd => by convert card_fiber_joinTable rnd)
  have hpair := evalDist_independent_uniform_pair (α := LTable) (β := LTable)
  calc
    _ = 𝒟[((fun pair : LTable × LTable => joinTable pair.1 pair.2) <$>
          ($ᵗ (LTable × LTable) : ProbComp (LTable × LTable))) >>= F] := by
      rw [evalDist_bind, evalDist_bind, hjoin]
    _ = 𝒟[(do
          let lows ← ($ᵗ LTable : ProbComp LTable)
          let highs ← ($ᵗ LTable : ProbComp LTable)
          pure (lows, highs)) >>= fun pair => F (joinTable pair.1 pair.2)] := by
      rw [bind_map_left, evalDist_bind, evalDist_bind, hpair]
    _ = 𝒟[do
          let lows ← ($ᵗ LTable : ProbComp LTable)
          let highs ← ($ᵗ LTable : ProbComp LTable)
          F (joinTable lows highs)] := by simp only [bind_assoc, pure_bind]
    _ = _ := evalDist_bind_bind_swap _ _ _

/-! ### One sample -/

theorem flatMap_bytes16_length (values : List Digest) :
    (values.flatMap (bytesLE hashBytes)).length = hashBytes * values.length := by
  induction values with
  | nil => simp
  | cons value values ih =>
      simp only [List.flatMap_cons, List.length_append, bytesLE_length, ih, List.length_cons]
      ring

/-- A randomizer derivation is no canonical graph input: those are `n + 32 + n c` bytes for a count
`c` of values, it is `n + 77` (and `n` does not divide 45). -/
theorem randomizer_ne_canonical (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message : Message) (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets) (position : Position) (labels : CanonicalGraphLabels) :
    randomizerHashInput prf parameter message ≠
      canonicalGraphInput parameter' otsSecret ftsSecret position labels := by
  intro h
  have := congrArg List.length h
  rw [randomizerHashInput_length, canonicalGraphInput, tweakableHashInput_length',
    flatMap_bytes16_length] at this
  rcases Params.hashBytes_cases with h | h | h <;> rw [h] at this <;> omega

noncomputable local instance detLabelsSampleable' : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

theorem preparedCache_randomizer (material : Material) (seed : MasterSeed) (prf : HashOutput)
    (answers : CanonicalGraphLabels) (prf' : HashOutput) (parameter : PublicParameter) (message : Message) :
    preparedCache material seed prf answers (randomizerHashInput prf' parameter message) = none := by
  rw [preparedCache_other material seed prf answers _ (fun position h =>
    randomizer_ne_canonical _ _ _ _ _ _ _ _ h)]
  rw [programCache_other ∅ seed material prf _ (fun h => ?_) (fun h => ?_) (fun position h => ?_)]
  · rfl
  · have := congrArg List.length h
    simp [randomizerHashInput_length, parameterInput, seedHashInput_length] at this
  · have := congrArg List.length h
    simp [randomizerHashInput_length, prfInput, seedHashInput_length] at this
  · have := congrArg List.length h
    simp [randomizerHashInput_length, secretInput, keygenHashInput_length'] at this

theorem sampleFn_randomizer (material : Material) (seed : MasterSeed) (prf : HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (message : Message) :
    sampleFn material seed prf answers (plant prf (SeedModel.parameter material) table rnd)
      (randomizerHashInput prf (SeedModel.parameter material) message) = rnd message := by
  unfold sampleFn extend
  rw [preparedCache_randomizer, Option.getD_none, dif_pos (randomizerHashInput_short _ _ _)]
  exact plant_randIn prf _ table rnd message

theorem sampleFn_plant_agree (material : Material) (keys : MasterSeed × HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) (input : HashInput)
    (hnot : ¬Marked keys input) :
    sampleFn material keys.1 keys.2 answers (plant keys.2 (SeedModel.parameter material) table rnd) input =
      graphFn material answers table input := by
  rw [sampleFn_agree _ _ _ _ _ _ (fun h => hnot (Or.inl h))]
  unfold graphFn extend
  by_cases hshort : IsShort input
  · rw [dif_pos hshort, dif_pos hshort, plant_other keys.2 (SeedModel.parameter material) table rnd
      ⟨input, hshort⟩ fun message heq => hnot (Or.inr
        ⟨SeedModel.parameter material, message, (congrArg Subtype.val heq).symm⟩)]
  · rw [dif_neg hshort, dif_neg hshort]

/-- Every sample of the internalized deterministic game equals its graph-view cost game. -/
theorem sample_costGameDet (adversary : Adversary) (material : Material) (seed : MasterSeed)
    (prf : HashOutput) (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    𝒟[simulateQ (fixedRom (extend (preparedCache material seed prf answers)
          (plant prf (SeedModel.parameter material) table rnd)))
        (countHashQueries (gameAfterSeedDet adversary seed))] =
      𝒟[(simulateQ (GraphView.fixedCostSource
          (sampleFn material seed prf answers (plant prf (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed prf answers (plant prf (SeedModel.parameter material) table rnd)))
        (costGameDet (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run] := by
  set table' := plant prf (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed prf answers) table') =
      sampleFn material seed prf answers table' from rfl,
    evalDist_fixedRom_eq_fixedHashWorld, fixedHashWorld_countHashQueries,
    costGameDet_correct (sampleFn material seed prf answers table') (SeedModel.parameter material) seed
      (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed prf answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed prf answers table')
        (sample_boundary material seed prf answers table') _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed prf answers table'))
      (sample_parameter material seed prf answers table') prf
      (by simp only [derivePrf, Completeness.eval_oracleHash]; exact sample_prf material seed prf answers table')
      rnd (fun message => sampleFn_randomizer material seed prf answers table rnd message)]

/-- The seed-free capped deterministic run of one sample. -/
noncomputable def detRun (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRun (graphFn material answers table) (graphCoordinates material answers)
    (cap (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd))
      rnd adversary) q)

/-- One sample: the capped win in the deterministic game is at most the seed-free capped win
plus naming the seed or `SK.prf`. -/
theorem per_sampleDet (adversary : Adversary) (q : Nat) (material : Material)
    (keys : MasterSeed × HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q |
        simulateQ (fixedRom (extend (preparedCache material keys.1 keys.2 answers)
          (plant keys.2 (SeedModel.parameter material) table rnd)))
          (countHashQueries (gameAfterSeedDet adversary keys.1))] ≤
      Pr[Win | detRun adversary q material answers table rnd] +
        Pr[fun result => Hits (Marked keys) result.2 | detRun adversary q material answers table rnd] := by
  set table' := plant keys.2 (SeedModel.parameter material) table rnd
  have hrun := (sample_costGameDet adversary material keys.1 keys.2 answers table rnd).trans
    (evalDist_fixedCostSource _ _ _)
  rw [probEvent_congr' (fun _ _ => Iff.rfl) hrun, probEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRun_le_cap
    (sampleFn material keys.1 keys.2 answers table')
    (sampleCoordinates material keys.1 keys.2 answers table')
    (costGameDet (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd)) rnd
      adversary)
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq]
    exact probEvent_costRun_le (sampleFn material keys.1 keys.2 answers table') (graphFn material answers table)
      (graphCoordinates material answers) (Marked keys)
      (sampleFn_plant_agree material keys answers table rnd) _ Win

/-! ### The whole game -/

theorem noRepeat_internalize_memoAdv (adversary : Adversary) :
    (Memo.memoAdv (internalize adversary)).NoRepeat := by
  rw [← Memo.internalize_memoAdv]
  exact ForsPotential.noRepeat_internalize_adversary _ (Memo.memoAdv_noRepeat adversary)

attribute [local irreducible] experiment sampleMasterSeed

/-- **Seed elimination for the deterministic signer.** If the seed-free capped win of the
internalized memoizing adversary in the fresh-randomizer graph-view game is at most `B` for every
table of walk steps, the SUF-CMA advantage against `Seeded.sign` is at most `B` plus `2 q / 2^256`
for naming the hidden seed or `SK.prf`. The step halves are fixed and the base randomizers averaged. -/
theorem forgeAdvantage_le_seedFree (adversary : Adversary) (q : Nat)
    (hbound : HasHashQueryBound adversary q) (B : ℝ≥0∞)
    (hB : ∀ steps, Pr[Win | seedFreeExperiment (internalize (Memo.memoAdv adversary)) q steps] ≤ B) :
    forgeAdvantage adversary ≤ B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  unfold forgeAdvantage
  calc
    _ = Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q | experiment adversary] :=
      probEvent_congr' (fun result hresult => ⟨fun h => ⟨h, hbound result hresult⟩, And.left⟩) rfl
    _ ≤ Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q |
          experiment (internalize adversary)] := budgetedWin_le_internalize adversary q
    _ = Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q | do
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          simulateQ (fixedRom (extend (preparedCache material keys.1 keys.2 answers) table))
            (countHashQueries (gameAfterSeedDet (internalize adversary) keys.1))] := by
      refine probEvent_congr' (fun _ _ => Iff.rfl) ((evalDist_experiment_fixed adversary).trans ?_)
      refine evalDist_bind_congr' _ fun material => ?_
      rw [evalDist_bind_bind_swap]
      simp only [sampleKeys, bind_assoc, pure_bind]
    _ = Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q | do
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          simulateQ (fixedRom (extend (preparedCache material keys.1 keys.2 answers)
              (plant keys.2 (SeedModel.parameter material) table rnd)))
            (countHashQueries (gameAfterSeedDet (internalize adversary) keys.1))] := by
      refine probEvent_congr' (fun _ _ => Iff.rfl) ?_
      refine evalDist_bind_congr' _ fun material => evalDist_bind_congr' _ fun keys =>
        evalDist_bind_congr' _ fun answers => ?_
      exact evalDist_table_split keys.2 (SeedModel.parameter material) _
    _ ≤ Pr[Win | do
          let material ← sampleMaterial
          let _keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          detRun (internalize adversary) q material answers table rnd] +
        Pr[fun pair : (MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput)) =>
            Hits (Marked pair.1) pair.2.2 | do
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          (fun result => (keys, result)) <$> detRun (internalize adversary) q material answers table rnd] := by
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun material => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun keys => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun answers => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun table => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rnd => ?_
      rw [probEvent_map]
      exact per_sampleDet (internalize adversary) q material keys answers table rnd
    _ ≤ B + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      refine add_le_add ?_ ?_
      · have hsteps : ∀ steps : LTable, Pr[Win | do
            let material ← sampleMaterial
            let _keys ← sampleKeys
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let lows ← ($ᵗ LTable : ProbComp LTable)
            detRun (internalize adversary) q material answers table (joinTable lows steps)] ≤ B := by
          intro steps
          have hjoin : ∀ lows, joinTable lows steps = joinTable lows (fun m => clipHigh (steps m)) :=
            fun lows => (joinTable_clipHigh lows steps).symm
          simp only [hjoin]
          refine le_trans ?_ (hB (fun m => clipHigh (steps m)))
          unfold seedFreeExperiment
          refine probEvent_bind_mono _ _ _ _ fun material => ?_
          refine probEvent_bind_le_of _ _ _ _ fun _ => ?_
          refine probEvent_bind_mono _ _ _ _ fun answers => ?_
          refine probEvent_bind_mono _ _ _ _ fun table => ?_
          unfold detRun seedFreeRun
          simp only [highsOf_joinTable, clipHigh_clipHigh]
          rw [Memo.internalize_memoAdv]
          exact win_avg_le (graphFn material answers table) (graphCoordinates material answers)
            (SeedModel.parameter material)
            (publicData (labelsOf material answers) (fun m => clipHigh (steps m)))
            (fun m => clipHigh_clipHigh _) (internalize adversary)
            (noRepeat_internalize_memoAdv adversary) q
        have hsplit : Pr[Win | do
            let material ← sampleMaterial
            let _keys ← sampleKeys
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let rnd ← $ᵗ RTable
            detRun (internalize adversary) q material answers table rnd] =
          Pr[Win | do
            let steps ← ($ᵗ LTable : ProbComp LTable)
            let material ← sampleMaterial
            let _keys ← sampleKeys
            let answers ← $ᵗ CanonicalGraphLabels
            let table ← $ᵗ Eager.Table
            let lows ← ($ᵗ LTable : ProbComp LTable)
            detRun (internalize adversary) q material answers table (joinTable lows steps)] := by
          refine probEvent_congr' (fun _ _ => Iff.rfl) ?_
          rw [evalDist_bind_bind_swap ($ᵗ LTable : ProbComp LTable) sampleMaterial]
          refine evalDist_bind_congr' _ fun material => ?_
          rw [evalDist_bind_bind_swap ($ᵗ LTable : ProbComp LTable) sampleKeys]
          refine evalDist_bind_congr' _ fun _ => ?_
          rw [evalDist_bind_bind_swap ($ᵗ LTable : ProbComp LTable) ($ᵗ CanonicalGraphLabels)]
          refine evalDist_bind_congr' _ fun answers => ?_
          rw [evalDist_bind_bind_swap ($ᵗ LTable : ProbComp LTable) ($ᵗ Eager.Table)]
          refine evalDist_bind_congr' _ fun table => ?_
          exact evalDist_rtable_split _
        rw [hsplit]
        exact probEvent_bind_le_of _ _ _ _ fun steps => hsteps steps
      · refine probEvent_bind_le_of _ _ _ _ fun material => ?_
        rw [probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_bind_bind_swap sampleKeys
          ($ᵗ CanonicalGraphLabels) _)]
        refine probEvent_bind_le_of _ _ _ _ fun answers => ?_
        rw [probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_bind_bind_swap sampleKeys
          ($ᵗ Eager.Table) _)]
        refine probEvent_bind_le_of _ _ _ _ fun table => ?_
        rw [probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_bind_bind_swap sampleKeys
          ($ᵗ RTable) _)]
        refine probEvent_bind_le_of _ _ _ _ fun rnd => ?_
        exact marked_hit_le (detRun (internalize adversary) q material answers table rnd)
          (fun result => result.2) q (fun result hresult => costRun_cap_cost_le _ _ _ q result hresult)

end FORS.Security.Det
