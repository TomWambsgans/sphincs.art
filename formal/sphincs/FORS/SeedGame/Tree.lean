import FORS.Scheme.Recovery

/-!
# Proof of seed: the top layer as a function of its secrets

Key generation builds the root of the top layer from the seed's derivations (`Seeded.treeRoot`).
Under a fixed answer function `g`, this file writes that root as a plain function of `g` and of a
table of the 32-byte answers of the seed derivations (`rootVal`): a chain start is the half of its
parity of the answer of its pair of chains, a surrogate the first half of its answer. It proves:

* `eval_keygenFromSeed`: key generation from a seed reads `P` from `tag || S || 0`, then the root
  of the answers `g (P || ADRS || S)` under `P` (`secretsOf`);
* `rootVal_congr`: the root reads `g` only at tweakable inputs under `P`, never at a seed
  derivation, so two seeds with the same secrets under `g` get the same root.
-/

open OracleComp

namespace FORS.SeedGame.Tree

variable [Params]

open Concrete Completeness Seeded

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A table of secrets: the 32-byte answer of each seed derivation. -/
abbrev Secrets := KeygenDomain → HashOutput

/-- The secrets of a seed under `P`, read from `g`. -/
def secretsOf (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    Secrets :=
  fun domain => g (keygenHashInput parameter domain seed)

/-- One tweakable hash under `g`. -/
def th (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : Digest :=
  truncateHash (g (tweakableHashInput parameter domain payload))

/-- `steps` chain steps from position `start` (`chainWalk`). -/
def chainVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) : Nat → Nat → Digest → Digest
  | _, 0, value => value
  | start, steps + 1, value =>
      if hstep : start + steps < chainLength - 1 then
        th g parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE hashBytes (chainVal g parameter lay tree leaf chainIdx start steps value))
      else 0

/-- The one-time leaf of the secrets: the hash of the `v` chain ends. -/
def leafVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secrets : Secrets) : Digest :=
  th g parameter (.leaf lay tree leaf) (leafPayload fun chainIdx =>
    chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))))

/-- A node of the tree of the secrets (`Seeded.treeNode`). -/
def nodeVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) : Nat → Nat → Digest
  | 0, nodeIdx => leafVal g parameter lay tree (leafOfNat nodeIdx) secrets
  | level + 1, nodeIdx =>
      th g parameter (.node lay tree (level + 1) nodeIdx)
        (nodePayload (nodeVal g parameter lay tree secrets level (2 * nodeIdx))
          (nodeVal g parameter lay tree secrets level (2 * nodeIdx + 1)))

/-- A surrogate of the secrets (`Seeded.surrogate`). -/
def surVal (secrets : Secrets) (level : Nat) : Digest :=
  if hlevel : level < maxLayerHeight then truncateHash (secrets (.surrogate ⟨level, hlevel⟩)) else 0

/-- The spine of the secrets (`Seeded.spineNode`). -/
def spineVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (secrets : Secrets) : Nat → Digest
  | 0 => nodeVal g parameter lay tree secrets (keptHeight lay) (keptPosition parameter lay)
  | steps + 1 =>
      let below := spineVal g parameter lay tree secrets steps
      let sibling := surVal secrets (keptHeight lay + steps)
      let nodeIdx := keptPosition parameter lay / 2 ^ steps
      if nodeIdx.testBit 0 then
        th g parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload sibling below)
      else
        th g parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload below sibling)

/-- The root of the top layer of the secrets under `P`. -/
def rootVal (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (secrets : Secrets) : Digest :=
  spineVal g parameter topLayer rootTree secrets (layerHeight topLayer - keptHeight topLayer)

/-! ### Key generation is `rootVal` of the seed's secrets -/

theorem walk_eq (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (start steps : Nat)
    (value : Digest) :
    walk g parameter lay tree leaf chainIdx start steps value =
      chainVal g parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => simp [walk, chainWalk, chainVal]
  | succ steps ih =>
      simp only [walk] at ih ⊢
      rw [chainWalk, evalWithAnswerFn_bind, ih, chainVal]
      split
      · simp [th]
      · simp

theorem eval_leaf (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    evalWithAnswerFn g (do
        let endpoints ← oneTimePublicKey parameter lay tree leaf seed
        leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) =
      leafVal g parameter lay tree leaf (secretsOf g parameter seed) := by
  rw [evalWithAnswerFn_bind, eval_oneTimePublicKey]
  have hends : otsEndpoint g parameter lay tree leaf seed = fun chainIdx =>
      chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
        (hashHalf chainIdx.val (secretsOf g parameter seed (.ots lay tree leaf (chainPair chainIdx)))) := by
    funext chainIdx
    rw [otsEndpoint, walk_eq, otsSecret_eq]
    rfl
  simp only [leafHash, eval_tweakableHash, leafVal, th, hends]

theorem eval_treeNode (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    evalWithAnswerFn g (treeNode parameter lay tree seed level nodeIdx : OracleComp HashSpec Digest) =
      nodeVal g parameter lay tree (secretsOf g parameter seed) level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero =>
      rw [treeNode, nodeVal]
      exact eval_leaf g parameter lay tree _ seed
  | succ level ih =>
      rw [treeNode, nodeVal]
      simp only [evalWithAnswerFn_bind, ih, eval_tweakableHash, th]

theorem eval_surrogate (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (level : Nat) :
    evalWithAnswerFn g (surrogate parameter seed level : OracleComp HashSpec Digest) =
      surVal (secretsOf g parameter seed) level := by
  unfold surrogate surVal
  split
  · simp [secretsOf]
  · simp

theorem eval_spineNode (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) (steps : Nat) :
    evalWithAnswerFn g (spineNode parameter lay tree seed steps : OracleComp HashSpec Digest) =
      spineVal g parameter lay tree (secretsOf g parameter seed) steps := by
  induction steps with
  | zero =>
      rw [spineNode, spineVal]
      exact eval_treeNode g parameter lay tree seed _ _
  | succ steps ih =>
      rw [spineNode, spineVal]
      simp only [evalWithAnswerFn_bind, ih, eval_surrogate]
      by_cases hbit : (keptPosition parameter lay / 2 ^ steps).testBit 0 <;>
        simp [hbit, th]

theorem eval_treeRoot (g : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    evalWithAnswerFn g (treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest) =
      rootVal g parameter (secretsOf g parameter seed) :=
  eval_spineNode g parameter topLayer rootTree seed _

/-- Key generation from a seed: `P` from `tag || S || 0`, then the root of its secrets under `P`. -/
theorem eval_keygenFromSeed (g : QueryImpl HashSpec Id) (seed : MasterSeed) :
    (evalWithAnswerFn g (keygenFromSeed seed :
        OracleComp HashSpec (PublicKey × Seeded.SecretKey))).1 =
      ⟨rootVal g (truncateHash (g (seedHashInput seed 0)))
        (secretsOf g (truncateHash (g (seedHashInput seed 0))) seed),
        truncateHash (g (seedHashInput seed 0))⟩ := by
  simp only [keygenFromSeed, evalWithAnswerFn_bind, eval_deriveParameter, eval_derivePrf,
    eval_treeRoot, evalWithAnswerFn_pure]

/-! ### The root reads only tweakable inputs -/

/-- `g` and `g'` agree on every tweakable input under `P`. -/
def TweakAgree (g g' : QueryImpl HashSpec Id) (parameter : PublicParameter) : Prop :=
  ∀ domain payload, g (tweakableHashInput parameter domain payload) =
    g' (tweakableHashInput parameter domain payload)

theorem chainVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) :
    chainVal g parameter lay tree leaf chainIdx start steps value =
      chainVal g' parameter lay tree leaf chainIdx start steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      unfold TweakAgree at h
      rw [chainVal, chainVal, ih]
      simp only [th, h]

theorem leafVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (secrets : Secrets) :
    leafVal g parameter lay tree leaf secrets = leafVal g' parameter lay tree leaf secrets := by
  have hc : ∀ chainIdx, chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))) = chainVal g' parameter lay tree leaf chainIdx 0
        (chainLength - 1) (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))) :=
    fun chainIdx => chainVal_congr h _ _ _ _ _ _ _
  unfold TweakAgree at h
  rw [leafVal, leafVal, funext hc]
  simp only [th, h]

theorem nodeVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (level nodeIdx : Nat) :
    nodeVal g parameter lay tree secrets level nodeIdx =
      nodeVal g' parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact leafVal_congr h _ _ _ _
  | succ level ih =>
      unfold TweakAgree at h
      rw [nodeVal, nodeVal, ih, ih]
      simp only [th, h]

theorem spineVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (steps : Nat) :
    spineVal g parameter lay tree secrets steps = spineVal g' parameter lay tree secrets steps := by
  induction steps with
  | zero => exact nodeVal_congr h _ _ _ _ _
  | succ steps ih =>
      unfold TweakAgree at h
      rw [spineVal, spineVal, ih]
      simp only [th, h]

theorem rootVal_congr {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (h : TweakAgree g g' parameter) (secrets : Secrets) :
    rootVal g parameter secrets = rootVal g' parameter secrets :=
  spineVal_congr h _ _ _ _

end FORS.SeedGame.Tree
