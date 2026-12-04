import FORS.Reduction.InternalizeGame
import FORS.Reduction.SeedFreeGame
import FORS.SeedGame.Collision

/-!
# Proof of seed: from the graph view back to a uniform table

`Wald.probEvent_win_le` bounds a win by the probability that uniform secrets give the public root,
measured under `graphFn` (the honest graph programmed with uniform labels). This file shows that
probability is the probability that two independent keys share a root under a uniform table
(`probEvent_root_le`), which `Collision.probEvent_root_collision` bounds by `(h_top + 2^w + 1) / 2^D`:

* the public root is the root of the material's secrets under `graphFn` (`honest_root`);
* a computation that reads only tweakable inputs has the same law under the graph view and under the
  lazy random oracle (`Graph.evalDist_graph_continuation`), hence under a uniform table
  (`transfer`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (128, 160 or 192). -/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame.Transfer

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness Tree Resample Collision Short Internalize SeedCoupling

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### The root of given secrets as a computation -/

noncomputable def leafComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (secrets : Secrets) : OracleComp HashSpec Digest := do
  let ends ← sequenceFin fun chainIdx =>
    (chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))) : OracleComp HashSpec Digest)
  leafHash parameter lay tree leaf ends

noncomputable def nodeComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) : Nat → Nat → OracleComp HashSpec Digest
  | 0, nodeIdx => leafComp parameter lay tree (leafOfNat nodeIdx) secrets
  | level + 1, nodeIdx => do
      let left ← nodeComp parameter lay tree secrets level (2 * nodeIdx)
      let right ← nodeComp parameter lay tree secrets level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

noncomputable def spineComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) : Nat → OracleComp HashSpec Digest
  | 0 => nodeComp parameter lay tree secrets (keptHeight lay) (keptPosition parameter lay)
  | steps + 1 => do
      let below ← spineComp parameter lay tree secrets steps
      let sibling := surVal secrets (keptHeight lay + steps)
      let nodeIdx := keptPosition parameter lay / 2 ^ steps
      if nodeIdx.testBit 0 then
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload sibling below)
      else
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload below sibling)

noncomputable def rootComp (parameter : PublicParameter) (secrets : Secrets) :
    OracleComp HashSpec Digest :=
  spineComp parameter topLayer rootTree secrets (layerHeight topLayer - keptHeight topLayer)

theorem eval_chainWalk (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (start steps : Nat)
    (value : Digest) :
    evalWithAnswerFn g (chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest) = chainVal g parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => rw [chainWalk, chainVal, evalWithAnswerFn_pure]
  | succ steps ih =>
      rw [chainWalk, chainVal, evalWithAnswerFn_bind, ih]
      split
      · rw [eval_tweakableHash, th]
      · rw [evalWithAnswerFn_pure]

theorem eval_leafComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secrets : Secrets) :
    evalWithAnswerFn g (leafComp parameter lay tree leaf secrets) =
      leafVal g parameter lay tree leaf secrets := by
  rw [leafComp, evalWithAnswerFn_bind, eval_sequenceFin]
  simp only [leafHash, eval_tweakableHash, leafVal, th, eval_chainWalk]

theorem eval_nodeComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) (level nodeIdx : Nat) :
    evalWithAnswerFn g (nodeComp parameter lay tree secrets level nodeIdx) =
      nodeVal g parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact eval_leafComp g parameter lay tree _ secrets
  | succ level ih =>
      rw [nodeComp, nodeVal]
      simp only [evalWithAnswerFn_bind, ih, eval_tweakableHash, th]

theorem eval_spineComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) (steps : Nat) :
    evalWithAnswerFn g (spineComp parameter lay tree secrets steps) =
      spineVal g parameter lay tree secrets steps := by
  induction steps with
  | zero => exact eval_nodeComp g parameter lay tree secrets _ _
  | succ steps ih =>
      rw [spineComp, spineVal]
      simp only [evalWithAnswerFn_bind, ih]
      by_cases hbit : (keptPosition parameter lay / 2 ^ steps).testBit 0 <;> simp [hbit, th]

theorem eval_rootComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (secrets : Secrets) :
    evalWithAnswerFn g (rootComp parameter secrets) = rootVal g parameter secrets :=
  eval_spineComp g parameter topLayer rootTree secrets _

theorem only_leafComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (secrets : Secrets) : Only (leafComp parameter lay tree leaf secrets) :=
  Only.bind (Only.sequenceFin _ fun _ => Only.chainWalk _ _ _ _ _ _ _ _)
    (fun _ => Only.leafHash _ _ _ _ _)

theorem only_nodeComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) (level nodeIdx : Nat) : Only (nodeComp parameter lay tree secrets level nodeIdx) := by
  induction level generalizing nodeIdx with
  | zero => exact only_leafComp _ _ _ _ _
  | succ level ih =>
      rw [nodeComp]
      exact Only.bind (ih _) fun _ => Only.bind (ih _) fun _ =>
        Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

theorem only_spineComp (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (secrets : Secrets) (steps : Nat) : Only (spineComp parameter lay tree secrets steps) := by
  induction steps with
  | zero => exact only_nodeComp _ _ _ _ _ _
  | succ steps ih =>
      rw [spineComp]
      refine Only.bind ih fun _ => ?_
      exact Only.ite _ (Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega))
        (Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega))

theorem only_rootComp (parameter : PublicParameter) (secrets : Secrets) :
    Only (rootComp parameter secrets) :=
  only_spineComp _ _ _ _ _

/-! ### Fixed answers -/

theorem fixedRom_liftHash (g : QueryImpl HashSpec Id) {α : Type} (oa : OracleComp HashSpec α) :
    simulateQ (fixedRom g) (liftM oa : OracleComp OracleWorld α) =
      pure (evalWithAnswerFn g oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [liftM_bind]
      change simulateQ (fixedRom g) (liftM (OracleWorld.query (.inr input)) >>= fun answer =>
        (liftM (next answer) : OracleComp OracleWorld α)) = _
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [fixedRom, pure_bind, ih]
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn g (liftM (HashSpec.query input)) = g input
          from simulateQ_spec_query g input]

theorem fixedRom_liftProb (g : HashInput → HashOutput) {α : Type} (p : ProbComp α) :
    simulateQ (fixedRom g) (liftM p : OracleComp OracleWorld α) = p := by
  induction p using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [liftM_bind]
      change simulateQ (fixedRom g) (liftM (OracleWorld.query (.inl input)) >>= fun answer =>
        (liftM (next answer) : OracleComp OracleWorld α)) = _
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [fixedRom, ih]
      rfl

/-- One fresh table of secrets and a fixed one, both rooted, and whether the roots agree. -/
noncomputable def collComp (parameter : PublicParameter) (secrets : Secrets) :
    OracleComp OracleWorld Bool := do
  let v ← (liftM ($ᵗ Outputs : ProbComp Outputs) : OracleComp OracleWorld Outputs)
  let a ← (liftM (rootComp parameter (secretsOfOutputs v)) : OracleComp OracleWorld Digest)
  let b ← (liftM (rootComp parameter secrets) : OracleComp OracleWorld Digest)
  pure (decide (a = b))

theorem fixedRom_collComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) :
    simulateQ (fixedRom g) (collComp parameter secrets) =
      (fun v => decide (rootVal g parameter (secretsOfOutputs v) = rootVal g parameter secrets)) <$>
        ($ᵗ Outputs : ProbComp Outputs) := by
  simp only [collComp, simulateQ_bind, simulateQ_pure, fixedRom_liftHash, fixedRom_liftProb,
    pure_bind, eval_rootComp]
  rw [bind_pure_comp]

theorem onlyW_collComp (parameter : PublicParameter) (secrets : Secrets) :
    OnlyW (collComp parameter secrets) :=
  OnlyW.bind (OnlyW.liftProb _) fun _ => OnlyW.bind (OnlyW.liftHash (only_rootComp _ _))
    fun _ => OnlyW.bind (OnlyW.liftHash (only_rootComp _ _)) fun _ => OnlyW.pure' _

theorem fixedRom_collComp_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (secrets : Secrets) :
    simulateQ (fixedRom g) (collComp parameter secrets) =
      simulateQ (fixedRom g') (collComp parameter secrets) := by
  rw [fixedRom_collComp, fixedRom_collComp]
  simp only [rootVal_congr h]

/-! ### The public root, and the transfer -/

/-- The material's secrets: the answer of every seed derivation. -/
noncomputable def materialSecrets (material : Material) : Secrets :=
  secretsOfOutputs (fun domain => derivedOutput material.2 (derivationOf domain))

theorem tweak_not_seedHit (seed : MasterSeed) (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : ¬SeedGuess.SeedHit (tweakableHashInput parameter domain payload) seed := by
  rintro (⟨parameter', domain', heq⟩ | ⟨domain', heq⟩)
  · exact keygenInput_ne_hashInput _ _ _ _ _ _ heq
  · have := congrArg List.length heq
    rw [seedHashInput_length, tweakableHashInput_length'] at this
    have := hashBytes_ge
    omega

noncomputable local instance transferLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- The public root of the graph view is the root of the material's secrets. -/
theorem honest_root (material : Material) (answers : CanonicalGraphLabels) (table : Eager.Table)
    (seed : MasterSeed) (prf : HashOutput) (steps : Message → Randomness) :
    (publicData (labelsOf material answers) steps).root =
      rootVal (graphFn material answers table) (SeedModel.parameter material)
        (materialSecrets material) := by
  have hdata := GraphView.publicData_correct _ _ _ _ (sample_consistent material seed prf answers table)
    (sample_boundary material seed prf answers table) steps
  rw [hdata.root, eval_treeRoot]
  have hsecrets : secretsOf (sampleFn material seed prf answers table) (SeedModel.parameter material)
      seed = materialSecrets material := by
    funext domain
    have h := (sample_agreement material seed prf answers table).2 (derivationOf domain)
    simp only [derivationInput] at h
    rw [derivationDomain_derivationOf] at h
    simp only [secretsOf, materialSecrets, secretsOfOutputs]
    rw [h]
  rw [hsecrets]
  refine rootVal_congr (fun domain payload => ?_) _
  exact sampleFn_agree material seed prf answers table _ (tweak_not_seedHit _ _ _ _)

/-- The root collision under the graph view is the root collision under a uniform table. -/
theorem transfer (material : Material) (seed : MasterSeed) (prf : HashOutput) :
    𝒟[do
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      simulateQ (fixedRom (graphFn material answers table))
        (collComp (SeedModel.parameter material) (materialSecrets material))] =
      𝒟[do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (answersOf table))
          (collComp (SeedModel.parameter material) (materialSecrets material))] := by
  set comp := collComp (SeedModel.parameter material) (materialSecrets material)
  have hprepared : 𝒟[(simulateQ romImpl comp).run' (programCache ∅ seed material prf)] =
      𝒟[do
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (extend (preparedCache material seed prf answers) table)) comp] := by
    rw [evalDist_graph_continuation (SeedModel.parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) _
      (PrunedGraph.active (SeedModel.parameter material))
      (PrunedGraph.initialLabels (SeedModel.parameter material)
        (GraphCorrectness.materialSurrogates material))
      _ (material_freshStructural (SeedModel.parameter material) seed material prf)]
    refine evalDist_bind_congr' _ (fun answers => ?_)
    exact evalDist_romImpl_eq_table _ (onlyW_collComp _ _) _
  have hplain : 𝒟[(simulateQ romImpl comp).run' (programCache ∅ seed material prf)] =
      𝒟[do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        simulateQ (fixedRom (extend (programCache ∅ seed material prf) table)) comp] :=
    evalDist_romImpl_eq_table _ (onlyW_collComp _ _) _
  calc _ = 𝒟[do
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          simulateQ (fixedRom (extend (preparedCache material seed prf answers) table)) comp] := by
        refine evalDist_bind_congr' _ fun answers => evalDist_bind_congr' _ fun table => ?_
        rw [fixedRom_collComp_congr (g' := extend (preparedCache material seed prf answers) table)
          (fun domain payload => (sampleFn_agree material seed prf answers table _
            (tweak_not_seedHit _ _ _ _)).symm)]
    _ = _ := hprepared.symm.trans hplain
    _ = _ := by
        refine evalDist_bind_congr' _ fun table => ?_
        rw [fixedRom_collComp_congr (g' := answersOf table) (fun domain payload => ?_)]
        simp only [answersOf, extend]
        rw [programCache_verifier]

/-! ### The bound -/

theorem probEvent_collComp (g : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (secrets : Secrets) :
    Pr[= true | simulateQ (fixedRom g) (collComp parameter secrets)] =
      Pr[fun v : Outputs => rootVal g parameter (secretsOfOutputs v) = rootVal g parameter secrets |
        ($ᵗ Outputs : ProbComp Outputs)] := by
  rw [fixedRom_collComp, ← probEvent_eq_eq_probOutput, probEvent_map]
  exact probEvent_congr' (fun v _ => by simp) rfl

noncomputable local instance transferOutputsSampleable : SampleableType SecretOutputs :=
  secretOutputsSampleableType

noncomputable local instance transferDerivedSampleable : SampleableType DerivedOutputs :=
  derivedOutputsSampleableType

/-- Reindexing a uniform table of derivation answers by seed derivation keeps it uniform. -/
theorem evalDist_reindexDerived :
    𝒟[(fun table : DerivedOutputs => fun domain => table (derivationOf domain)) <$>
        ($ᵗ DerivedOutputs : ProbComp DerivedOutputs)] = 𝒟[($ᵗ Outputs : ProbComp Outputs)] := by
  refine evalDist_map_uniform_of_fiber _ 1 fun w => ?_
  rw [Finset.card_eq_one]
  refine ⟨fun derivation => w (derivationDomain derivation), ?_⟩
  ext table
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro rfl
    funext derivation
    show table derivation = table (derivationOf (derivationDomain derivation))
    rw [derivationOf_derivationDomain]
  · rintro rfl
    funext domain
    show w (derivationDomain (derivationOf domain)) = w domain
    rw [derivationDomain_derivationOf]

/-- The answers of the derivations of uniform material, by seed derivation, are uniform. -/
theorem evalDist_reindex :
    𝒟[(fun outputs : SecretOutputs => fun domain => derivedOutput outputs (derivationOf domain)) <$>
        ($ᵗ SecretOutputs : ProbComp SecretOutputs)] = 𝒟[($ᵗ Outputs : ProbComp Outputs)] := by
  rw [show (fun outputs : SecretOutputs => fun domain => derivedOutput outputs (derivationOf domain)) =
      (fun table : DerivedOutputs => fun domain => table (derivationOf domain)) ∘ derivedOutput from rfl,
    comp_map, evalDist_map, evalDist_derivedOutput_uniform, ← evalDist_map]
  exact evalDist_reindexDerived

/-- Averaging the collision with a fixed table of secrets over that table is the collision of
`Collision.sample`. -/
theorem tsum_sample (parameter : PublicParameter) :
    ∑' w, Pr[= w | ($ᵗ Outputs : ProbComp Outputs)] *
        Pr[fun x : Eager.Table × Outputs =>
          rootVal (answersOf x.1) parameter (secretsOfOutputs x.2) =
            rootVal (answersOf x.1) parameter (secretsOfOutputs w) | do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v)] =
      Pr[fun x : Eager.Table × Outputs × Outputs =>
        rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.1) =
          rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.2) | Collision.sample] := by
  have hswap : 𝒟[Collision.sample] = 𝒟[do
      let w ← ($ᵗ Outputs : ProbComp Outputs)
      let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
      let v ← ($ᵗ Outputs : ProbComp Outputs)
      pure (table, v, w)] := by
    unfold Collision.sample
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun w => ?_
    exact evalDist_bind_bind_swap _ _ _
  rw [probEvent_congr' (fun _ _ => Iff.rfl) hswap, probEvent_bind_eq_tsum]
  refine tsum_congr fun w => ?_
  congr 1
  have hmap : (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
        (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
      (fun x : Eager.Table × Outputs => (x.1, x.2, w)) <$>
        (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) := by
    simp [map_bind]
  rw [hmap, probEvent_map]
  rfl

theorem tsum_mul_le {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : ∑' x, Pr[= x | mx] * c ≤ c := by
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left bot_le tsum_probOutput_le_one

set_option maxHeartbeats 1000000 in
/-- **The root bound.** Averaged over the material, the labels and the table, uniform secrets give
the public root with probability at most `(h_top + 2^w + 1) / 2^D`. -/
theorem probEvent_root_le (steps : Message → Randomness) :
    Pr[fun x : Material × CanonicalGraphLabels × Eager.Table × Outputs =>
        rootVal (graphFn x.1 x.2.1 x.2.2.1) (SeedModel.parameter x.1) (secretsOfOutputs x.2.2.2) =
          (publicData (labelsOf x.1 x.2.1) steps).root | do
        let material ← sampleMaterial
        let answers ← $ᵗ CanonicalGraphLabels
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let v ← ($ᵗ Outputs : ProbComp Outputs)
        pure (material, answers, table, v)] ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  rw [probEvent_bind_eq_tsum]
  have hmaterial : ∀ material : Material,
      Pr[fun x : Material × CanonicalGraphLabels × Eager.Table × Outputs =>
          rootVal (graphFn x.1 x.2.1 x.2.2.1) (SeedModel.parameter x.1) (secretsOfOutputs x.2.2.2) =
            (publicData (labelsOf x.1 x.2.1) steps).root | do
          let answers ← $ᵗ CanonicalGraphLabels
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (material, answers, table, v)] =
        Pr[fun x : Eager.Table × Outputs =>
          rootVal (answersOf x.1) (SeedModel.parameter material) (secretsOfOutputs x.2) =
            rootVal (answersOf x.1) (SeedModel.parameter material) (materialSecrets material) | do
          let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
          let v ← ($ᵗ Outputs : ProbComp Outputs)
          pure (table, v)] := by
    intro material
    have h := transfer material 0 0
    rw [evalDist_ext_iff] at h
    have h' := h true
    simp only [probOutput_bind_eq_tsum, probEvent_collComp] at h'
    rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
    calc _ = ∑' answers, Pr[= answers | ($ᵗ CanonicalGraphLabels : ProbComp _)] *
          ∑' table, Pr[= table | ($ᵗ Eager.Table : ProbComp Eager.Table)] *
            Pr[fun v : Outputs => rootVal (graphFn material answers table)
                (SeedModel.parameter material) (secretsOfOutputs v) =
              rootVal (graphFn material answers table) (SeedModel.parameter material)
                (materialSecrets material) | ($ᵗ Outputs : ProbComp Outputs)] := by
          refine tsum_congr fun answers => ?_
          congr 1
          rw [probEvent_bind_eq_tsum]
          refine tsum_congr fun table => ?_
          congr 1
          rw [show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
              (pure (material, answers, table, v) :
                ProbComp (Material × CanonicalGraphLabels × Eager.Table × Outputs))) =
              (fun v => (material, answers, table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by
            rw [bind_pure_comp], probEvent_map]
          refine probEvent_congr' (fun v _ => ?_) rfl
          simp only [Function.comp_apply]
          rw [honest_root material answers table 0 0 steps]
      _ = _ := h'
      _ = _ := by
          refine tsum_congr fun table => ?_
          congr 1
          rw [show (($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
              (pure (table, v) : ProbComp (Eager.Table × Outputs))) =
              (fun v => (table, v)) <$> ($ᵗ Outputs : ProbComp Outputs) by
            rw [bind_pure_comp], probEvent_map]
          rfl
  simp only [hmaterial]
  unfold sampleMaterial
  rw [tsum_probOutput_bind_mul]
  calc _ ≤ ∑' parameterOutput, Pr[= parameterOutput | ($ᵗ HashOutput : ProbComp HashOutput)] *
        (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) := by
        refine ENNReal.tsum_le_tsum fun parameterOutput => mul_le_mul' le_rfl ?_
        rw [tsum_probOutput_bind_mul]
        simp only [tsum_probOutput_pure_mul]
        have hreindex := evalDist_reindex
        rw [evalDist_ext_iff] at hreindex
        calc _ = ∑' w, Pr[= w | (fun outputs : SecretOutputs => fun domain =>
                derivedOutput outputs (derivationOf domain))
              <$> ($ᵗ SecretOutputs : ProbComp SecretOutputs)] *
              Pr[fun x : Eager.Table × Outputs =>
                rootVal (answersOf x.1) (truncateHash parameterOutput) (secretsOfOutputs x.2) =
                  rootVal (answersOf x.1) (truncateHash parameterOutput) (secretsOfOutputs w) | do
                let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
                let v ← ($ᵗ Outputs : ProbComp Outputs)
                pure (table, v)] := by
              rw [tsum_probOutput_map_mul]
              refine tsum_congr fun outputs => ?_
              simp only [SeedModel.parameter, materialSecrets]
          _ = ∑' w, Pr[= w | ($ᵗ Outputs : ProbComp Outputs)] *
              Pr[fun x : Eager.Table × Outputs =>
                rootVal (answersOf x.1) (truncateHash parameterOutput) (secretsOfOutputs x.2) =
                  rootVal (answersOf x.1) (truncateHash parameterOutput) (secretsOfOutputs w) | do
                let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
                let v ← ($ᵗ Outputs : ProbComp Outputs)
                pure (table, v)] := tsum_congr fun w => by rw [hreindex w]
          _ = _ := tsum_sample (truncateHash parameterOutput)
          _ ≤ _ := probEvent_root_collision (truncateHash parameterOutput)
    _ ≤ _ := tsum_mul_le _ _

end FORS.SeedGame.Transfer
