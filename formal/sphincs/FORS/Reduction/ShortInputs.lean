import FORS.Classification.Verifier
import FORS.Scheme.Domains
import VCVio.OracleComp.QueryTracking.QueryBound

/-! Every hash input of the honest algorithms and of the verifier has at most `n + 32 + n v` bytes (a
WOTS+C leaf of `v` chains, 1072 bytes or 560 for the compact code at `n = 16`, and `T_k` of the largest
FORS, `v` trees; the inputs without an address are shorter: 44, `3 n + 36` and `n + 77` bytes). Longer adversarial inputs never meet honest work, which lets them be simulated
privately. -/

open OracleComp OracleSpec

namespace FORS.Security.Short

variable [Params]

open Concrete

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- The longest honest input: `n` parameter bytes, 32 address bytes and `n v` payload bytes, the `v`
chain ends of a WOTS+C leaf or the `k ≤ v` roots `T_k` hashes: 1072 bytes, or 560 for the compact
code. -/
def bound : Nat := hashBytes + 32 + hashBytes * numChains

theorem bound_ge : 560 ≤ bound := by
  have := Nat.mul_le_mul hashBytes_ge numChains_ge
  have := hashBytes_ge
  unfold bound
  omega

def IsShort (input : HashInput) : Prop := input.length ≤ bound

instance : DecidablePred IsShort := fun input => inferInstanceAs (Decidable (input.length ≤ bound))

/-- Every hash query of the computation is short. -/
def Only {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  oa.IsQueryBoundP (fun input => ¬IsShort input) 0

theorem Only.pure' {α : Type} (value : α) : Only (pure value : OracleComp HashSpec α) := trivial

theorem Only.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Only oa) (hnext : ∀ value, Only (next value)) : Only (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [Only] using this

theorem Only.ite {α : Type} (condition : Prop) [Decidable condition]
    {left right : OracleComp HashSpec α} (hleft : Only left) (hright : Only right) :
    Only (if condition then left else right) := by
  split
  · exact hleft
  · exact hright

theorem Only.query {input : HashInput} (h : IsShort input) :
    Only (oracleHash input : OracleComp HashSpec HashOutput) := by
  simp only [Only, oracleHash, HasQuery.query]
  rw [isQueryBoundP_query_iff]
  intro hlong
  exact absurd h hlong

theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = hashBytes + 32 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, bytesLE_length]

theorem keygenHashInput_length (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : (keygenHashInput parameter domain seed).length = hashBytes + 64 :=
  keygenHashInput_length' parameter domain seed

theorem Only.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≤ hashBytes * numChains) :
    Only (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  simp only [IsShort, bound, tweakableHashInput_length]
  omega

/-- A tweakable hash of a payload of at most `2 n + 4` bytes: a chain step (`n`), an encoding
(`n + 4`), a node (`2 n`). -/
theorem Only.tweakableHash32 (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≤ 2 * hashBytes + 4) :
    Only (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) :=
  Only.tweakableHash parameter domain payload (by
    have := Nat.mul_le_mul_left hashBytes numChains_ge
    have := hashBytes_ge
    omega)

theorem Only.deriveOutput (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    Only (FORS.deriveOutput parameter domain seed : OracleComp HashSpec HashOutput) := by
  unfold FORS.deriveOutput
  refine Only.query ?_
  have := bound_ge; have := hashBytes_le
  simp only [IsShort, keygenHashInput_length]
  omega

theorem Only.deriveKey (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    Only (FORS.deriveKey parameter domain seed : OracleComp HashSpec Digest) := by
  unfold FORS.deriveKey
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  have := bound_ge; have := hashBytes_le
  simp only [IsShort, keygenHashInput_length]
  omega

theorem Only.deriveParameter (seed : MasterSeed) :
    Only (FORS.deriveParameter seed : OracleComp HashSpec PublicParameter) := by
  unfold FORS.deriveParameter
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  have := bound_ge; have := hashBytes_le
  simp only [IsShort, seedHashInput_length]
  omega

theorem Only.derivePrf (seed : MasterSeed) :
    Only (FORS.derivePrf seed : OracleComp HashSpec HashOutput) := by
  unfold FORS.derivePrf
  refine Only.query ?_
  have := bound_ge; have := hashBytes_le
  simp only [IsShort, seedHashInput_length]
  omega

theorem Only.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Only (computation i)) : Only (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact Only.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact Only.bind (h 0) (fun _ => Only.bind (ih _ (fun i => h i.succ)) (fun _ => Only.pure' _))

theorem bytes16_length (value : Digest) : (bytesLE hashBytes value).length = hashBytes :=
  bytesLE_length _ _

theorem nodePayload_length (left right : Digest) :
    (nodePayload left right).length = 2 * hashBytes := by
  simp only [nodePayload, List.length_append, bytesLE_length]
  omega

theorem flatMap_bytes_length' {n : Nat} (values : Fin n → BitVec (8 * hashBytes)) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = hashBytes * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.flatMap_cons, List.length_append, bytesLE_length,
        ih (fun i => values i.succ)]
      ring

theorem flatMap_bytes_length {n : Nat} (values : Fin n → Digest) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = hashBytes * n :=
  flatMap_bytes_length' values

theorem leafPayload_length (endpoints : ChainIndex → Digest) :
    (leafPayload endpoints).length = hashBytes * numChains := by
  rw [leafPayload, flatMap_bytes_length]

theorem rootsPayload_length (roots : FTree → Digest) :
    (rootsPayload roots).length = hashBytes * forsTrees := by
  rw [rootsPayload, flatMap_bytes_length]

theorem Only.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Only (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine Only.bind (Only.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
      intro previous
      split
      · exact Only.tweakableHash32 _ _ _ (by rw [bytes16_length]; omega)
      · exact Only.pure' _

theorem Only.sequenceDep : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp HashSpec (Option (α i))}, (∀ i, Only (computation i)) →
      Only (sequenceDep computation)
  | 0, _, _, _ => Only.pure' _
  | _ + 1, α, computation, h => by
      unfold FORS.Concrete.sequenceDep
      refine Only.bind (h 0) (fun head => ?_)
      rcases head with _ | head
      · exact Only.pure' _
      · refine Only.bind (Only.sequenceDep (α := fun i => α i.succ) fun i => h i.succ) (fun tail => ?_)
        rcases tail with _ | tail <;> exact Only.pure' _

theorem Only.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Only (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  Only.tweakableHash _ _ _ (by rw [leafPayload_length])

/-- A layer's message is `n` bytes: the FORS key or a root. -/
def ShortMessage (message : HashInput) : Prop := message.length ≤ hashBytes

theorem shortMessage_root (root : Digest) : ShortMessage (rootPayload root) := by
  unfold ShortMessage rootPayload; rw [bytesLE_length]

theorem Only.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter) :
    Only (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  unfold ShortMessage at hmsg
  exact Only.bind (Only.tweakableHash32 _ _ _ (by simp [bytesBE_length]; omega))
    (fun _ => Only.pure' _)

theorem Only.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter)
    (values : ChainIndex → Digest) :
    Only (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Only.bind (Only.encode _ _ _ _ _ hmsg _) ?_
  intro encoding
  cases encoding with
  | none => exact Only.pure' _
  | some encoding =>
      exact Only.bind (Only.sequenceFin _ fun chainIdx => Only.chainWalk _ _ _ _ _ _ _ _)
        (fun _ => Only.bind (Only.leafHash _ _ _ _ _) (fun _ => Only.pure' _))

theorem Only.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels value, Only (Concrete.treeFold parameter lay tree leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine Only.bind (Only.treeFold parameter lay tree leaf path levels value) ?_
      intro current
      split <;> exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)

theorem Only.forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) :
    Only (Concrete.forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest) :=
  Only.tweakableHash32 _ _ _ (by rw [bytes16_length]; omega)

theorem Only.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Only (Concrete.forsFold parameter index κ leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine Only.bind (Only.forsFold parameter index κ leaf path levels value) ?_
      intro current
      dsimp only
      split_ifs
      · exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.pure' _

/-- `T_k` hashes `n k ≤ n v` bytes. -/
theorem Only.forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) :
    Only (Concrete.forsRootsHash parameter index roots : OracleComp HashSpec ForsKey) :=
  Only.tweakableHash _ _ _ (by rw [rootsPayload_length]; exact Nat.mul_le_mul_left _ Params.forsTrees_le)

theorem Only.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    Only (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover
  exact Only.bind (Only.sequenceFin _ fun κ => Only.bind (Only.forsLeafHash _ _ _ _ _) (fun _ =>
    Only.forsFold _ _ _ _ _ _ _)) (fun _ => Only.forsRootsHash _ _ _)

theorem Only.messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    Only (Concrete.messageDigestCall parameter root message randomness call :
      OracleComp HashSpec HashOutput) := by
  unfold Concrete.messageDigestCall
  apply Only.query
  have := bound_ge; have := hashBytes_le
  simp only [IsShort, messageDigestInput_length']
  omega

theorem Only.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Only (Concrete.messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest
  exact Only.bind (Only.sequenceFin _ fun _ => Only.messageDigestCall _ _ _ _ _) (fun _ => Only.pure' _)

attribute [local irreducible] Concrete.treeFold Concrete.chainWalk
  Concrete.otsLeaf Concrete.forsRecover Concrete.messageDigest

theorem Only.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput), ShortMessage message →
      Only (Concrete.verifyLayers parameter index signature n message :
        OracleComp HashSpec (Option Digest))
  | 0, _, _ => Only.pure' _
  | n + 1, message, hmsg => by
      rw [Concrete.verifyLayers]
      split
      · refine Only.bind (Only.otsLeaf _ _ _ _ _ hmsg _ _) ?_
        intro value
        cases value with
        | none => exact Only.pure' _
        | some value =>
            refine Only.bind (Only.treeFold _ _ _ _ _ _ value) (fun root => ?_)
            split
            · exact Only.pure' _
            · exact Only.verifyLayers parameter index signature n _ (shortMessage_root root)
      · exact Only.pure' _

theorem Only.verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    Only (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Only.bind (Only.messageDigest _ _ _ _) ?_
  intro digest
  refine Only.bind (Only.forsRecover _ _ _ _) ?_
  intro key
  refine Only.bind (Only.verifyLayers _ _ _ _ _ (shortMessage_root key)) ?_
  intro value
  cases value <;> exact Only.pure' _

namespace Seeded
open FORS.Seeded

theorem Only.otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.deriveOutput _ _ _)
    (fun _ => Short.Only.pure' _)

theorem Only.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
    Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)

theorem Only.otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) (hmsg : ShortMessage message) :
    ∀ attempts counter, Short.Only (otsSignFrom parameter lay tree leaf seed message attempts counter :
      OracleComp HashSpec (Option (Counter × (ChainIndex → Digest))))
  | 0, _ => Short.Only.pure' _
  | attempts + 1, counter => by
      rw [FORS.Seeded.otsSignFrom]
      refine Short.Only.bind (Short.Only.encode _ _ _ _ _ hmsg _) ?_
      intro encoding
      cases encoding with
      | none => exact Only.otsSignFrom parameter lay tree leaf seed message hmsg attempts (counter + 1)
      | some encoding =>
          exact Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
            Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)
              (fun _ => Short.Only.pure' _))

theorem Only.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Short.Only (treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest)
  | 0, nodeIdx => by
      rw [FORS.Seeded.treeNode]
      exact Short.Only.bind (Only.oneTimePublicKey _ _ _ _ _) (fun _ => Short.Only.leafHash _ _ _ _ _)
  | level + 1, nodeIdx => by
      rw [FORS.Seeded.treeNode]
      exact Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
        Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
          Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)))

theorem Only.forsSecret (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) :
    Short.Only (forsSecret parameter index κ leaf seed : OracleComp HashSpec Digest) :=
  Short.Only.bind (Short.Only.deriveOutput _ _ _) (fun _ => Short.Only.pure' _)

theorem Only.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    ∀ level node, Short.Only (forsNode parameter index κ seed level node : OracleComp HashSpec Digest)
  | 0, node => by
      rw [FORS.Seeded.forsNode]
      exact Short.Only.bind (Only.forsSecret _ _ _ _ _) (fun _ => Short.Only.forsLeafHash _ _ _ _ _)
  | 1, node => by
      rw [FORS.Seeded.forsNode]
      split
      · refine Short.Only.bind (Short.Only.deriveOutput _ _ _) (fun _ =>
          Short.Only.bind (Short.Only.forsLeafHash _ _ _ _ _) (fun _ =>
            Short.Only.bind (Short.Only.forsLeafHash _ _ _ _ _) (fun _ => ?_)))
        split
        · exact Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
        · exact Short.Only.pure' _
      · refine Short.Only.bind (Only.forsNode parameter index κ seed 0 _) (fun _ =>
          Short.Only.bind (Only.forsNode parameter index κ seed 0 _) (fun _ => ?_))
        split
        · exact Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
        · exact Short.Only.pure' _
  | level + 2, node => by
      rw [FORS.Seeded.forsNode]
      refine Short.Only.bind (Only.forsNode parameter index κ seed (level + 1) _) (fun _ =>
        Short.Only.bind (Only.forsNode parameter index κ seed (level + 1) _) (fun _ => ?_))
      split
      · exact Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega)
      · exact Short.Only.pure' _

theorem Only.forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    Short.Only (forsKey parameter index seed : OracleComp HashSpec ForsKey) := by
  unfold FORS.Seeded.forsKey
  exact Short.Only.bind (Short.Only.sequenceFin _ fun κ => Only.forsNode parameter index κ seed _ _)
    (fun _ => Short.Only.forsRootsHash _ _ _)

theorem Only.forsSibling (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) (output : HashOutput) :
    Short.Only (forsSibling parameter index κ leaf seed output : OracleComp HashSpec Digest) := by
  unfold FORS.Seeded.forsSibling
  split
  · exact Short.Only.forsLeafHash _ _ _ _ _
  · exact Only.forsNode _ _ _ _ _ _

theorem Only.forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) :
    Short.Only (forsOpen parameter index leaves seed : OracleComp HashSpec (FTree → TreeOpening)) := by
  unfold FORS.Seeded.forsOpen FORS.Seeded.treeOpen
  exact Short.Only.sequenceFin _ fun _ =>
    Short.Only.bind (Short.Only.deriveOutput _ _ _) (fun _ =>
      Short.Only.bind (Only.forsSibling _ _ _ _ _ _) (fun _ =>
        Short.Only.bind (Short.Only.sequenceFin _ fun _ => by
            split
            · exact Short.Only.pure' _
            · exact Only.forsNode _ _ _ _ _ _)
          (fun _ => Short.Only.pure' _)))

theorem Only.surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) :
    Short.Only (surrogate parameter seed level : OracleComp HashSpec Digest) := by
  unfold FORS.Seeded.surrogate
  split
  · exact Short.Only.deriveKey _ _ _
  · exact Short.Only.pure' _

theorem Only.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ steps, Short.Only (spineNode parameter lay tree seed steps :
      OracleComp HashSpec Digest)
  | 0 => by
      rw [FORS.Seeded.spineNode]
      exact Only.treeNode _ _ _ _ _ _
  | steps + 1 => by
      rw [FORS.Seeded.spineNode]
      refine Short.Only.bind (Only.spineNode parameter lay tree seed steps) (fun _ =>
        Short.Only.bind (Only.surrogate _ _ _) (fun _ => ?_))
      dsimp only
      exact Short.Only.ite _ (Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega))
        (Short.Only.tweakableHash32 _ _ _ (by rw [nodePayload_length]; omega))

theorem Only.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Short.Only (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) :=
  Only.spineNode _ _ _ _ _

theorem Only.treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    Short.Only (treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) :=
  Short.Only.sequenceFin _ fun level => by
    split
    · exact Only.treeNode _ _ _ _ _ _
    · exact Only.surrogate _ _ _

theorem Only.keygenFromSeed (seed : MasterSeed) :
    Short.Only (keygenFromSeed seed : OracleComp HashSpec (PublicKey × SecretKey)) := by
  unfold FORS.Seeded.keygenFromSeed
  exact Short.Only.bind (Short.Only.deriveParameter _) (fun _ =>
    Short.Only.bind (Short.Only.derivePrf _) (fun _ =>
      Short.Only.bind (Only.treeRoot _ _ _ _) (fun _ => Short.Only.pure' _)))

theorem Only.signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    Short.Only (signAttempt secretKey message randomness : OracleComp HashSpec (Option Index)) := by
  unfold FORS.Seeded.signAttempt
  exact Short.Only.bind (Short.Only.messageDigestCall _ _ _ _ _) (fun _ =>
    Short.Only.ite _ (Short.Only.pure' _) (Short.Only.pure' _))

attribute [local irreducible] FORS.Seeded.treeNode FORS.Seeded.forsNode
  FORS.Seeded.otsSignFrom FORS.Seeded.forsKey
  FORS.Seeded.treePath

theorem Only.signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) :
    Short.Only (signLayer secretKey index lay : OracleComp HashSpec (Option (LayerSignature lay))) := by
  unfold FORS.Seeded.signLayer FORS.Seeded.layerMessage FORS.Seeded.keyMessage
    FORS.Seeded.otsSign
  dsimp only
  generalize treeIndexAt index lay = tree
  generalize leafIndexAt index lay = leaf
  have hrest : ∀ message, ShortMessage message →
      Short.Only (do
        let some (counter, values) ← FORS.Seeded.otsSignFrom secretKey.parameter lay tree leaf
          secretKey.seed message encodingAttemptLimit 0 | return none
        let path ← FORS.Seeded.treePath secretKey.parameter lay tree secretKey.seed leaf
        return some (⟨counter, values, path⟩ : LayerSignature lay) :
        OracleComp HashSpec (Option (LayerSignature lay))) := by
    intro message hmsg
    refine Short.Only.bind (Only.otsSignFrom _ _ _ _ _ _ hmsg _ _) (fun result => ?_)
    rcases result with _ | ⟨counter, values⟩
    · exact Short.Only.pure' _
    · exact Short.Only.bind (Only.treePath _ _ _ _ _) (fun _ => Short.Only.pure' _)
  split
  · simp only [bind_assoc, pure_bind]
    exact Short.Only.bind (Only.treeRoot _ _ _ _) (fun root => hrest _ (shortMessage_root root))
  · simp only [bind_assoc, pure_bind]
    exact Short.Only.bind (Only.forsKey _ _ _) (fun key => hrest _ (shortMessage_root key))

end Seeded

attribute [local irreducible] FORS.Seeded.signLayer FORS.Seeded.forsOpen

theorem Only.finishSign (secretKey : FORS.Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    Only (Seeded.finishSign secretKey message randomness :
      OracleComp HashSpec (Option Signature)) := by
  unfold Seeded.finishSign
  refine Only.bind (Only.messageDigest _ _ _ _) (fun digest => ?_)
  dsimp only
  generalize digestIndex digest = index
  generalize digestLeaves digest = leaves
  refine Only.bind (Seeded.Only.forsOpen _ _ _ _) (fun _ => ?_)
  unfold sequenceLayers
  refine Only.bind (Only.sequenceDep fun lay => Seeded.Only.signLayer secretKey index lay) (fun layers => ?_)
  rcases layers with _ | layers <;> exact Only.pure' _

end FORS.Security.Short
