import FORS.SeedGame.Statement
import FORS.Reduction.InternalizeGame
import FORS.GraphView.Signer

/-!
# Proof of seed: long inputs, and the fixed-function form

The argument of `Reduction/InternalizeGame` for the seed game: long adversarial hash inputs are
answered privately (`internalize`), which never lowers a budgeted win, and the internalized game
only makes short queries. Its experiment is then an average of fixed-function counted runs over
independent material, `SK.prf`, the seed, graph labels and a uniform table of short inputs.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame

variable [Params]

open Security Completeness SeedCoupling Short Internalize Det

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### The game in the form the proof uses -/

/-- The final test: key generation from the candidate gives the public key. -/
noncomputable def check (pk : PublicKey) (candidate : MasterSeed) : OracleComp OracleWorld Bool := do
  let keys ← liftM (Seeded.keygenFromSeed candidate :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey))
  return decide (keys.1 = pk)

/-- The game with the logging signing oracle of `Statement.lean`, as the SUF-CMA reduction runs it. -/
noncomputable def gameCore (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed)
  let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  check pk candidate

/-- Forgetting the log of the logging signing oracle gives the plain one. -/
theorem fst_run_logged (sk : Seeded.SecretKey) {α : Type} (M : OracleComp AdvSpec α) :
    Prod.fst <$> (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk) M).run =
      simulateQ (oracles sk) M := by
  induction M using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [simulateQ_bind, WriterT.run_bind, simulateQ_bind, simulateQ_spec_query,
        simulateQ_spec_query, map_bind]
      rcases input with input | message
      · change (liftM (liftM (OracleWorld.query input) : OracleComp OracleWorld _) :
            WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run >>= _ =
          (liftM (OracleWorld.query input) : OracleComp OracleWorld _) >>= _
        rw [WriterT.run_liftM]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine bind_congr fun answer => ?_
        rw [← ih answer, map_eq_bind_pure_comp]
        rfl
      · change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp OracleWorld)
            fun request => liftM (Seeded.sign sk request :
              OracleComp HashSpec (Option Signature))) message).run >>= _ =
          (liftM (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) :
            OracleComp OracleWorld _) >>= _
        rw [QueryImpl.run_withLogging_apply, bind_assoc]
        simp only [pure_bind]
        refine bind_congr fun answer => ?_
        rw [Functor.map_map, ← ih answer]

theorem game_eq (adversary : Adversary) : game adversary = gameCore adversary := by
  unfold game gameCore check
  refine bind_congr fun seed => bind_congr fun keys => ?_
  obtain ⟨pk, sk⟩ := keys
  dsimp only
  rw [← fst_run_logged, bind_map_left]

/-- The adversary with every long hash input answered privately. -/
noncomputable def internalize (adversary : Adversary) : Adversary :=
  ⟨fun publicKey => (simulateQ internalImpl (adversary.main publicKey)).run' ∅⟩

/-- The final test of a run: key generation from the candidate. -/
noncomputable def checkPart (publicKey : PublicKey) (output : MasterSeed × QueryLog SigningSpec) :
    OracleComp OracleWorld Bool :=
  check publicKey output.1

theorem OnlyW.check (publicKey : PublicKey) (candidate : MasterSeed) :
    OnlyW (check publicKey candidate) :=
  OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed candidate))
    (fun _ => OnlyW.pure' _)

theorem OnlyW.checkPart (publicKey : PublicKey) (output : MasterSeed × QueryLog SigningSpec) :
    OnlyW (checkPart publicKey output) :=
  OnlyW.check publicKey output.1

/-- The game after its master-seed sample. -/
noncomputable def gameAfterSeed (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← liftM (FORS.Seeded.keygenFromSeed seed)
  let ((candidate, _log) : MasterSeed × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  check pk candidate

theorem gameCore_eq_sampling (adversary : Adversary) :
    gameCore adversary = (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeed adversary := rfl

theorem gameAfterSeed_eq (adversary : Adversary) (seed : MasterSeed) :
    gameAfterSeed adversary seed = (liftM (FORS.Seeded.keygenFromSeed seed) :
      OracleComp OracleWorld _) >>= fun keys =>
        leftProgD keys.2 (adversary.main keys.1) >>= checkPart keys.1 := rfl

theorem rest_rel (adversary : Adversary) (keys : PublicKey × FORS.Seeded.SecretKey)
    (short : QueryCache HashSpec) :
    𝒟[(fun result => result.1) <$>
        leftRun (leftProgD keys.2 (adversary.main keys.1) >>= checkPart keys.1) (merge short ∅)] =
      𝒟[(fun result => result.1) <$>
        rightRun (leftProgD keys.2 ((internalize adversary).main keys.1) >>= checkPart keys.1)
          short] := by
  rw [show (internalize adversary).main keys.1 =
      (simulateQ internalImpl (adversary.main keys.1)).run' ∅ from rfl, leftProgD_internal,
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  simp only [rightRun_map, bind_map_left]
  refine evalDist_bind_rel _ _ leftView rightView (blockD_all keys.2 _ short ∅) _ _
    (fun first => (fun second => (second.1.1, first.2.1 + second.1.2)) <$>
      leftRun (checkPart keys.1 first.1) first.2.2) (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    change _ = 𝒟[_ <$> leftRun (checkPart keys.1 (first.1.1.1.1, first.1.1.2))
      (merge first.2 first.1.1.1.2)]
    rw [leftRun_short _ (OnlyW.checkPart _ _), Functor.map_map]
    rfl

theorem gameAfterSeed_rel (adversary : Adversary) (seed : MasterSeed)
    (short : QueryCache HashSpec) :
    𝒟[(fun result => result.1) <$> leftRun (gameAfterSeed adversary seed) (merge short ∅)] =
      𝒟[(fun result => result.1) <$>
        rightRun (gameAfterSeed (internalize adversary) seed) short] := by
  rw [gameAfterSeed_eq, gameAfterSeed_eq, leftRun_bind, rightRun_bind, map_bind, map_bind]
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)),
          Functor.map_map]
        rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= checkPart first.1.1.1)
        first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (rest_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (leftProgD first.1.1.2 ((internalize adversary).main first.1.1.1) >>=
        checkPart first.1.1.1) first.2)
      (leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= checkPart first.1.1.1)
        (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

theorem experiment_eq_rightRun (adversary : Adversary) :
    experiment adversary = (fun result => result.1) <$> rightRun (gameCore adversary) ∅ := by
  rw [experiment, game_eq, rightRun, ← simulateQ_countHashQueries]
  rfl

theorem evalDist_experiment_internalize (adversary : Adversary) :
    𝒟[experiment (internalize adversary)] =
      𝒟[(fun result => result.1) <$> leftRun (gameCore adversary) ∅] := by
  rw [experiment_eq_rightRun, gameCore_eq_sampling, gameCore_eq_sampling,
    show leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeed adversary) ∅ = leftRun ((liftM sampleMasterSeed :
        OracleComp OracleWorld MasterSeed) >>= gameAfterSeed adversary) (merge ∅ ∅) by
      rw [merge_empty],
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  symm
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftProb _), Functor.map_map]; rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (gameAfterSeed adversary first.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (gameAfterSeed_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (gameAfterSeed (internalize adversary) first.1.1) first.2)
      (leftRun (gameAfterSeed adversary first.1.1) (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

section Budgeted

attribute [local irreducible] experiment count2 leftRun rightRun sampleMasterSeed

/-- Internalizing long inputs never lowers the probability of a budgeted win. -/
theorem budgetedWin_le_internalize (adversary : Adversary) (q : Nat) :
    Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q | experiment adversary] ≤
      Pr[fun result : Bool × Nat => result.1 = true ∧ result.2 ≤ q |
        experiment (internalize adversary)] := by
  rw [probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_experiment_internalize adversary),
    experiment_eq_rightRun, leftRun_eq_split, rightRun_eq_split, probEvent_map, probEvent_map,
    probEvent_map, probEvent_map]
  refine probEvent_mono fun result _ hresult => ⟨hresult.1, ?_⟩
  exact le_trans (Nat.le_add_right _ _) hresult.2

end Budgeted

theorem OnlyW.gameAfterSeed_internalize (adversary : Adversary) (seed : MasterSeed) :
    OnlyW (gameAfterSeed (internalize adversary) seed) := by
  rw [gameAfterSeed_eq]
  refine OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)) (fun keys => ?_)
  refine OnlyW.bind ?_ (fun output => OnlyW.checkPart _ _)
  exact OnlyW.gameImplDet keys.2 _ (OnlyAdv.map _ (OnlyAdv.internal _ _))

open SeedModel Graph Assembly Eager in
noncomputable local instance seedLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

open SeedModel Graph Assembly Eager GraphView in
/-- The internalized experiment as an average of fixed-function counted games. -/
theorem evalDist_experiment_fixed (adversary : Adversary) :
    𝒟[experiment (internalize adversary)] = 𝒟[do
      let material ← sampleMaterial
      let prf ← ($ᵗ HashOutput : ProbComp HashOutput)
      let seed ← sampleMasterSeed
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache material seed prf answers) table))
        (countHashQueries (gameAfterSeed (internalize adversary) seed))] := by
  rw [experiment, game_eq, gameCore_eq_sampling, evalDist_seeded_prepared_counted]
  refine evalDist_bind_congr' _ (fun material => evalDist_bind_congr' _ (fun prf =>
    evalDist_bind_congr' _ (fun seed => ?_)))
  rw [← simulateQ_countHashQueries]
  change 𝒟[(simulateQ romImpl (countHashQueries (gameAfterSeed (internalize adversary) seed))).run'
    (programCache ∅ seed material prf)] = _
  rw [evalDist_graph_continuation (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) _ (PrunedGraph.active (parameter material))
    (PrunedGraph.initialLabels (parameter material) (GraphCorrectness.materialSurrogates material))
    _ (material_freshStructural (parameter material) seed material prf)]
  refine evalDist_bind_congr' _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _
    (OnlyW.counted _ _ (OnlyW.gameAfterSeed_internalize adversary seed)) _

end FORS.SeedGame
