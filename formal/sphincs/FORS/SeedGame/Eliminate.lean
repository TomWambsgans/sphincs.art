import FORS.SeedGame.Internalize
import FORS.Reduction.SeedElimination

/-!
# Proof of seed: eliminating the seed

The seed game in the graph view of `Reduction/SeedElimination`. The honest parties are the
seed-free graph-view key and signer (`costInteractionDet`), and the final test is key generation from
the candidate under the ordinary answers. As for SUF-CMA, the advantage is at most the seed-free
capped win plus `2 q / 2^256`, for a query on the hidden seed or on `SK.prf`
(`seedAdvantage_le_seedFree`).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame

variable [Params]

open Security Det Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView Reduce Stop
  HiddenCost SeedModel Graph Assembly Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- The seed game after key generation in the graph view: the interaction with the seed-free signer,
then key generation from the candidate. -/
noncomputable def seedCostRest (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (candidate, _log) ← (simulateQ (costInteractionDet parameter data rnd) (adversary.main pk)).run
  let keys ← liftM (Seeded.keygenFromSeed candidate :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  return decide (keys.1 = pk)

/-- The seed game in the graph view: key generation is one tick of its hash cost. -/
noncomputable def seedCostGame (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  HiddenCost.tick Prefix.keygenHashCost
  seedCostRest parameter data rnd adversary

theorem fixedCostSource_seedRest (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (seedCostRest parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (do
        let pk : PublicKey := ⟨data.root, parameter⟩
        let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
          (simulateQ (QueryImpl.ofLift OracleWorld
            (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
            signingOracle ⟨seed, parameter, data.root, prf⟩) (adversary.main pk)).run
        check pk candidate) := by
  simp only [seedCostRest, check, simulateQ_bind, simulateQ_pure,
    QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_interactionDet f parameter seed data table hdata htable prf rnd hrnd,
    fixedCostSource_lift_hash]

/-- Fixed-oracle equality for the whole seed game, with its original hash budget. -/
theorem seedCostGame_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : evalWithAnswerFn f (deriveParameter seed : OracleComp HashSpec PublicParameter) =
      parameter)
    (prf : HashOutput) (hprf : evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf)
    (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (seedCostGame parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (gameAfterSeed adversary seed) := by
  simp only [seedCostGame, gameAfterSeed, simulateQ_bind, fixedCostSource_tick]
  rw [fixedWorldCost_keygen_graph f parameter seed data hdata hparameter prf hprf]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind]
  rw [fixedCostSource_seedRest f parameter seed data table hdata htable prf rnd hrnd]
  simp only [simulateQ_bind, WriterT.run_bind]

/-- Every sample of the internalized seed game equals its graph-view cost game. -/
theorem sample_seedCostGame (adversary : Adversary) (material : Material) (seed : MasterSeed)
    (prf : HashOutput) (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    𝒟[simulateQ (fixedRom (extend (preparedCache material seed prf answers)
          (plant prf (SeedModel.parameter material) table rnd)))
        (countHashQueries (gameAfterSeed adversary seed))] =
      𝒟[(simulateQ (GraphView.fixedCostSource
          (sampleFn material seed prf answers (plant prf (SeedModel.parameter material) table rnd))
          (sampleCoordinates material seed prf answers
            (plant prf (SeedModel.parameter material) table rnd)))
        (seedCostGame (SeedModel.parameter material)
          (GraphView.publicData (labelsOf material answers) (highsOf rnd)) rnd
          adversary)).run] := by
  set table' := plant prf (SeedModel.parameter material) table rnd
  rw [show (extend (preparedCache material seed prf answers) table') =
      sampleFn material seed prf answers table' from rfl,
    evalDist_fixedRom_eq_fixedHashWorld, fixedHashWorld_countHashQueries,
    seedCostGame_correct (sampleFn material seed prf answers table') (SeedModel.parameter material)
      seed (GraphView.publicData (labelsOf material answers) (highsOf rnd))
      (sampleCoordinates material seed prf answers table')
      (GraphView.publicData_correct _ _ _ _ (sample_consistent material seed prf answers table')
        (sample_boundary material seed prf answers table') _)
      (GraphView.coordinates_correct _ _ _ _ (sample_consistent material seed prf answers table'))
      (sample_parameter material seed prf answers table') prf
      (by simp only [derivePrf, Completeness.eval_oracleHash]
          exact sample_prf material seed prf answers table')
      rnd (fun message => sampleFn_randomizer material seed prf answers table rnd message)]

/-- One seed-free capped run of the seed game: the adversary's answers are `graphFn`, which
programs the honest graph and nothing of the seed. -/
noncomputable def seedRun (adversary : Adversary) (q : Nat) (material : Material)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    ProbComp (Option Bool × List (Entry HashInput)) :=
  costRun (graphFn material answers table) (graphCoordinates material answers)
    (cap (seedCostGame (SeedModel.parameter material)
      (publicData (labelsOf material answers) (highsOf rnd)) rnd adversary) q)

/-- One sample: the capped win of the seed game is at most the seed-free capped win plus naming
the seed or `SK.prf`. -/
theorem per_sample (adversary : Adversary) (q : Nat) (material : Material)
    (keys : MasterSeed × HashOutput)
    (answers : CanonicalGraphLabels) (table : Eager.Table) (rnd : RTable) :
    Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q |
        simulateQ (fixedRom (extend (preparedCache material keys.1 keys.2 answers)
          (plant keys.2 (SeedModel.parameter material) table rnd)))
          (countHashQueries (gameAfterSeed adversary keys.1))] ≤
      Pr[Win | seedRun adversary q material answers table rnd] +
        Pr[fun result => Hits (Marked keys) result.2 | seedRun adversary q material answers table rnd] := by
  set table' := plant keys.2 (SeedModel.parameter material) table rnd
  have hrun := (sample_seedCostGame adversary material keys.1 keys.2 answers table rnd).trans
    (evalDist_fixedCostSource _ _ _)
  rw [probEvent_congr' (fun _ _ => Iff.rfl) hrun, probEvent_map]
  refine le_trans (le_of_eq ?_) (le_trans (probEvent_costRun_le_cap
    (sampleFn material keys.1 keys.2 answers table')
    (sampleCoordinates material keys.1 keys.2 answers table')
    (seedCostGame (SeedModel.parameter material) (publicData (labelsOf material answers) (highsOf rnd))
      rnd adversary)
    q (fun value => value = true)) ?_)
  · rfl
  · rw [sampleCoordinates_eq]
    exact probEvent_costRun_le (sampleFn material keys.1 keys.2 answers table')
      (graphFn material answers table)
      (graphCoordinates material answers) (Marked keys)
      (sampleFn_plant_agree material keys answers table rnd) _ Win

attribute [local irreducible] experiment sampleMasterSeed

noncomputable local instance eliminateLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- The seed-free experiment of the seed game. -/
noncomputable def seedFreeExperiment (adversary : Adversary) (q : Nat) :
    ProbComp (Option Bool × List (Entry HashInput)) := do
  let material ← sampleMaterial
  let answers ← $ᵗ CanonicalGraphLabels
  let rnd ← $ᵗ RTable
  let table ← $ᵗ Eager.Table
  seedRun adversary q material answers table rnd

/-- **Seed elimination for the seed game.** The advantage is at most the seed-free capped win of
the internalized adversary plus `2 q / 2^256` for a query on the hidden seed or on `SK.prf`. -/
theorem seedAdvantage_le_seedFree (adversary : Adversary) (q : Nat)
    (hbound : QueryBound adversary q) :
    advantage adversary ≤
      Pr[Win | seedFreeExperiment (internalize adversary) q] + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
  unfold advantage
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
            (countHashQueries (gameAfterSeed (internalize adversary) keys.1))] := by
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
            (countHashQueries (gameAfterSeed (internalize adversary) keys.1))] := by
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
          seedRun (internalize adversary) q material answers table rnd] +
        Pr[fun pair : (MasterSeed × HashOutput) × (Option Bool × List (Entry HashInput)) =>
            Hits (Marked pair.1) pair.2.2 | do
          let material ← sampleMaterial
          let keys ← sampleKeys
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← $ᵗ Eager.Table
          let rnd ← $ᵗ RTable
          (fun result => (keys, result)) <$> seedRun (internalize adversary) q material answers table rnd] := by
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun material => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun keys => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun answers => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun table => ?_
      refine probEvent_bind_le_add _ _ _ _ _ _ _ fun rnd => ?_
      rw [probEvent_map]
      exact per_sample (internalize adversary) q material keys answers table rnd
    _ ≤ Pr[Win | seedFreeExperiment (internalize adversary) q] + 2 * (q / (2 : ℝ≥0∞) ^ 256) := by
      refine add_le_add (le_of_eq ?_) ?_
      · refine probEvent_congr' (fun _ _ => Iff.rfl) ?_
        unfold seedFreeExperiment
        refine evalDist_bind_congr' _ fun material => ?_
        rw [DeferredSampling.evalDist_bind_const_neverFails _ (by
          simp [sampleKeys])]
        refine evalDist_bind_congr' _ fun answers => ?_
        exact evalDist_bind_bind_swap _ _ _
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
        exact marked_hit_le (seedRun (internalize adversary) q material answers table rnd)
          (fun result => result.2) q (fun result hresult => costRun_cap_cost_le _ _ _ q result hresult)

end FORS.SeedGame
