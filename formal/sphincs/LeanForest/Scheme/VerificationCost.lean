import LeanForest.Scheme.Layout
import LeanForest.Scheme.Code
import LeanForest.Scheme.Correctness

/-!
Compression counts of the actual verifier's logged hash inputs, for each of the three hashes. A
model input is `P || ADRS || payload` (`n` bytes, the 16-byte `P` and the 32-byte address first,
FIPS 205's layout). Every hash of the forest variant hashes the address in FIPS 205's compressed
form `ADRSc` (22 bytes: the layer on 1 byte, the low 8 bytes of the tree, the type on 1 byte, the
three words), 10 bytes shorter:

* Keccak-256 hashes `P || ADRSc || payload`: `(n - 10) / 136 + 1` Keccak-f permutations (the
  padding takes at least one byte). FIPS 205's SHAKE instance would hash the full `ADRS`, as the FORS
  variant does; with it a forest WOTS-key leaf (96 bytes of payload) would take 2 permutations, with
  `ADRSc` it takes 1;
* SHA-256 (FIPS 205's SHA2 instance, category 1) hashes `P || 0^48`, one 64-byte block compressed
  once per key and verification, then `ADRSc || payload` with its at least 9 padding bytes: the
  `n - 16 - 10` bytes after the cached block take
  `⌈(n - 26 + 9) / 64⌉` compressions per call, and one more per key;
* BLAKE2s (which has no FIPS instance) takes the SHA2 instance's layout, being a 64-byte-block
  compression too: the cached block of `P`, then `ADRSc || payload` in `⌈(n - 26) / 64⌉`
  compressions (the last block is zero-padded, no padding byte), and one more per key.

`ADRSc` is an injective re-encoding of the address (the layer, the tree and the type fit their
shortened fields), so the random-oracle model is the same for the three hashes. A value that changes
from one try to the next, the randomizer of the digest and the counter of the encoding, comes after
zero bytes up to the end of its block when it would straddle two blocks (the tail pad of
`crates/sphincs`): 10 before the randomizer with SHA-256 and BLAKE2s (`ADRSc || m || 0^10` is 64
bytes), 10 before the counter of a 7-coordinate forest key with SHA-256, none otherwise. The model
omits them, which is cost-neutral: the pad only completes a block the unpadded input already spills
out of (e.g. the 70 bytes `ADRSc || m || rho` after the cached block take 2 compressions, as the 80
bytes with the pad do, with or without SHA-256's 9 padding bytes).

These are the accountings of `crates/sphincs/src/hash.rs` and `scripts/scheme.py`. The oracle's
answers remain arbitrary; only the byte lengths are counted.
-/

open OracleComp OracleSpec Finset

namespace LeanForest.Cost

variable [Params]

open Concrete

/-- The hash of a configuration. -/
inductive HashFn where
  | keccak256
  | blake2s
  | sha256
deriving DecidableEq

/-- Compressions of a call on an `n`-byte model input (`n ≥ 48`): Keccak-256 hashes the `n - 10`
bytes of `P || ADRSc || payload`; SHA-256 and BLAKE2s hash the `n - 26` bytes of `ADRSc || payload`
after the cached block of `P`. -/
def HashFn.cost : HashFn → Nat → Nat
  | .keccak256, n => (n - 10) / 136 + 1
  | .blake2s, n => (n - 26 + 63) / 64
  | .sha256, n => (n - 26 + 9 + 63) / 64

/-- Compressions spent once per key and verification: the cached block `P || 0^48` of SHA-256 and
BLAKE2s. -/
def HashFn.keyBlocks : HashFn → Nat
  | .keccak256 => 0
  | _ => 1

variable (H : HashFn)

/-- Actual hash inputs on the execution selected by an arbitrary answer function. -/
def hashTrace {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    List HashInput := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- Compression count of the actual execution, with input lengths including parameter and address. -/
def compressions {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) : Nat :=
  ((hashTrace f oa).map (fun input => H.cost input.length)).sum

@[simp] theorem hashTrace_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    hashTrace f (pure x) = [] := rfl

@[simp] theorem hashTrace_query_bind {α : Type} (f : QueryImpl HashSpec Id)
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) :
    hashTrace f (liftM (HashSpec.query input) >>= next) =
      input :: hashTrace f (next (f input)) := rfl

theorem hashTrace_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashTrace f (oa >>= next) = hashTrace f oa ++
      hashTrace f (next (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind input rest ih =>
      rw [bind_assoc, hashTrace_query_bind, hashTrace_query_bind, ih,
        evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input, List.cons_append]

@[simp] theorem compressions_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    compressions H f (pure x) = 0 := rfl

theorem compressions_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    compressions H f (oa >>= next) = compressions H f oa +
      compressions H f (next (evalWithAnswerFn f oa)) := by
  simp [compressions, hashTrace_bind]

@[simp] theorem compressions_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    compressions H f (oracleHash input : OracleComp HashSpec HashOutput) = H.cost input.length := rfl

theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = 48 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, bytesLE_length]

@[simp] theorem compressions_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    compressions H f (Concrete.tweakableHash parameter domain payload) =
      H.cost (48 + payload.length) := by
  rw [Concrete.tweakableHash, compressions_bind, compressions_oracleHash,
    compressions_pure, Nat.add_zero, tweakableHashInput_length]

theorem compressions_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    compressions H f (sequenceFin computation) = ∑ i : Fin n, compressions H f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      rw [sequenceFin, compressions_bind]
      simp only [compressions_bind, compressions_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

/-- A chain step hashes 64 bytes, a node 80. -/
abbrev stepCost : Nat := H.cost 64
abbrev nodeCost : Nat := H.cost 80

theorem compressions_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    compressions H f (chainWalk parameter lay tree leaf chain start steps value) = steps * stepCost H := by
  induction steps with
  | zero => simp [chainWalk]
  | succ steps ih =>
      rw [chainWalk, compressions_bind, dif_pos (by omega), compressions_tweakableHash,
        bytesLE_length, ih (by omega), Nat.succ_mul]

@[simp] theorem compressions_recoverChain (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (digit : Digit) (value : Digest) :
    compressions H f (recoverChain parameter lay tree leaf chain digit value) =
      (chainLength - 1 - digit.val) * stepCost H := by
  apply compressions_chainWalk
  have := digit.isLt
  omega

/-- A one-time leaf hashes its 64 chain ends: 1,072 bytes. -/
@[simp] theorem compressions_leafHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    compressions H f (leafHash parameter lay tree leaf endpoints) = H.cost 1072 := by
  rw [leafHash, compressions_tweakableHash, leafPayload, digest_vector_length]
  rfl

theorem rootsPayload_length (tops : Coord → Digest × Digest) :
    (rootsPayload tops).length = 32 * forestCoords := by
  simp [rootsPayload, nodePayload, bytesLE_length, List.sum_ofFn]
  ring

theorem rootPayload_length (root : Digest) : (rootPayload root).length = 16 := by
  simp [rootPayload, bytesLE_length]

/-- The encoding hashes the message and the counter: `48 + |M| + 4` bytes. -/
@[simp] theorem compressions_encode (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) :
    compressions H f (encode parameter lay tree leaf message counter) =
      H.cost (48 + (message.length + 4)) := by
  simp only [encode, compressions_bind, compressions_tweakableHash, List.length_append,
    bytesBE_length, compressions_pure, Nat.add_zero]

theorem compressions_treeFold (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (path : Nat → Digest)
    (levels : Nat) (value : Digest) :
    compressions H f (treeFold parameter lay tree leaf path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [treeFold]
  | succ levels ih =>
      rw [treeFold, compressions_bind, ih, Nat.succ_mul]
      dsimp only
      split <;> simp [compressions_tweakableHash, nodePayload, bytesLE_length]

theorem lut_sum (t : LutIdx) : ∑ i, (lut t i).val = codewordSum := Completeness.lut_sum t

/-- One coordinate: per sub-tree 5 chain steps, the WOTS-key leaf (144 bytes) and 2 folds; the tree
leaf (112 bytes); 3 folds. -/
def coordCost : Nat :=
  2 * (codewordSum * stepCost H + H.cost 144 + 2 * nodeCost H) + H.cost 112 + 3 * nodeCost H

section Coord

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (c : Coord)

theorem compressions_forestWalk (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (i : FChain)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainTop) :
    compressions H f (forestWalk parameter index c s j a i start steps value) = steps * stepCost H := by
  induction steps with
  | zero => simp [forestWalk]
  | succ steps ih =>
      rw [forestWalk, compressions_bind, dif_pos (by omega), compressions_tweakableHash,
        bytesLE_length, ih (by omega), Nat.succ_mul]

@[simp] theorem compressions_forestRecoverChain (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (i : FChain)
    (deficit : FPos) (value : Digest) :
    compressions H f (forestRecoverChain parameter index c s j a i deficit value) =
      deficit.val * stepCost H := by
  apply compressions_forestWalk
  have := deficit.isLt
  simp only [chainTop] at this ⊢
  omega

@[simp] theorem compressions_childLeafHash (s : SuperIdx) (j : SubIdx) (a : ChildIdx)
    (ends : FChain → Digest) :
    compressions H f (childLeafHash parameter index c s j a ends) = H.cost 144 := by
  rw [childLeafHash, compressions_tweakableHash, childPayload, digest_vector_length]
  rfl

@[simp] theorem compressions_childRecover (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (t : LutIdx)
    (values : FChain → Digest) :
    compressions H f (childRecover parameter index c s j a (lut t) values) =
      codewordSum * stepCost H + H.cost 144 := by
  rw [childRecover, compressions_bind, compressions_sequenceFin, compressions_childLeafHash]
  simp only [compressions_forestRecoverChain, ← Finset.sum_mul, lut_sum]

theorem compressions_subFold (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (path : Fin subHeight → Digest)
    (levels : Nat) (hlevels : levels ≤ subHeight) (value : Digest) :
    compressions H f (subFold parameter index c s j a path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [subFold]
  | succ levels ih =>
      rw [subFold, compressions_bind, ih (by omega), dif_pos (by omega), Nat.succ_mul]
      dsimp only
      split <;> simp [compressions_tweakableHash, nodePayload, bytesLE_length]

theorem compressions_topFold (s : SuperIdx) (path : Fin topHeight → Digest)
    (levels : Nat) (hlevels : levels ≤ topHeight) (value : Digest) :
    compressions H f (topFold parameter index c s path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [topFold]
  | succ levels ih =>
      rw [topFold, compressions_bind, ih (by omega), dif_pos (by omega), Nat.succ_mul]
      dsimp only
      split <;> simp [compressions_tweakableHash, nodePayload, bytesLE_length]

theorem superPayload_length (tops : SubIdx → Digest × Digest) : (superPayload tops).length = 64 := by
  simp [superPayload, nodePayload, bytesLE_length]

@[simp] theorem compressions_coordRecover (mark : CoordMark) (opening : CoordOpening) :
    compressions H f (coordRecover parameter index c mark opening) = coordCost H := by
  rw [coordRecover, compressions_bind, compressions_sequenceFin, compressions_bind, superHash,
    compressions_tweakableHash, compressions_bind,
    compressions_topFold H f parameter index c _ _ _ (by decide : topHeight - 1 ≤ topHeight)]
  simp only [compressions_bind, compressions_childRecover,
    compressions_subFold H f parameter index c _ _ _ _ _ (by decide : subHeight - 1 ≤ subHeight),
    compressions_pure, superPayload_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, coordCost]
  simp only [subHeight, topHeight]
  ring

end Coord

/-- The forest recovery: `T` coordinates. The key is not hashed: the encoding absorbs it. -/
@[simp] theorem compressions_forestRecover (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (marks : Coord → CoordMark) (opening : Coord → CoordOpening) :
    compressions H f (forestRecover parameter index marks opening) = forestCoords * coordCost H := by
  rw [forestRecover, compressions_sequenceFin]
  simp only [compressions_coordRecover, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The digest call hashes 96 bytes. -/
@[simp] theorem compressions_messageDigest (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    compressions H f (messageDigest parameter root message randomness) = H.cost 96 := by
  simp only [messageDigest, compressions_bind, messageDigestCall, compressions_oracleHash,
    tweakableHashInput_length, messageDigestPayload, List.length_append, bytesLE_length,
    compressions_pure, Nat.add_zero]

theorem encode_valid (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (word : Encoding)
    (hword : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some word) : TargetSum.Valid word := by
  simp only [encode, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hword
  unfold TargetSum.decodeDigest at hword
  split at hword
  next hvalid =>
    cases Option.some.inj hword
    exact hvalid
  next => simp at hword

/-- Recovery after an admissible encoding: the encoding, the 64 chain steps that complete the 128
signed positions, the leaf. -/
def otsCost (messageLength : Nat) : Nat :=
  H.cost (48 + (messageLength + 4)) + 64 * stepCost H + H.cost 1072

/-- Recovery spends `otsCost` after an admissible encoding, or the encoding alone on rejection. -/
theorem compressions_otsLeaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (values : ChainIndex → Digest) :
    compressions H f (otsLeaf parameter lay tree leaf message counter values) =
      if (evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
        : OracleComp HashSpec (Option Digest))).isSome then otsCost H message.length
      else H.cost (48 + (message.length + 4)) := by
  cases henc : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) with
  | none =>
      simp only [otsLeaf, compressions_bind, compressions_encode, evalWithAnswerFn_bind,
        henc, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        compressions_pure, Nat.add_zero]
  | some word =>
      have hvalid := encode_valid f parameter lay tree leaf message counter word henc
      simp only [otsLeaf, compressions_bind, compressions_encode, evalWithAnswerFn_bind,
        henc, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte,
        compressions_sequenceFin, compressions_recoverChain, compressions_leafHash,
        compressions_pure, Nat.add_zero, ← Finset.sum_mul,
        Completeness.verification_chain_steps word hvalid, otsCost]
      ring

/-- One layer of the walk: the one-time recovery of its message and the fold of its path. -/
def layerCost (lay : Layer) (messageLength : Nat) : Nat :=
  otsCost H messageLength + layerHeight lay * nodeCost H

/-- The message length of the layer `k` steps above the bottom: the forest key, then a root. -/
def messageLength (k : Nat) : Nat := if k = 0 then 32 * forestCoords else 16

attribute [local irreducible] otsLeaf encode sequenceFin chainWalk recoverChain leafHash
  forestRecover treeFold messageDigest

/-- The walk from the layer `k` steps above the bottom costs the sum of its layers when it accepts,
and at most that sum otherwise. -/
theorem compressions_verifyLayers (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (signature : Signature) :
    ∀ n k (message : HashInput), k + n = numLayers → 0 < n → message.length = messageLength k →
      (compressions H f (verifyLayers parameter index signature n message) ≤
        ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j) (messageLength j)) ∧
      ((evalWithAnswerFn f (verifyLayers parameter index signature n message
          : OracleComp HashSpec (Option Digest))).isSome →
        compressions H f (verifyLayers parameter index signature n message) =
          ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j) (messageLength j)) := by
  intro n
  induction n with
  | zero => intro k _ _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
      intro k message hkn _ hlen
      have hn : n < numLayers := by omega
      have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
        apply Fin.ext; simp only [layerUp]; omega
      have hsplit : ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j) (messageLength j) =
          layerCost H (layerUp k) (messageLength k) +
            ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) (messageLength j) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [verifyLayers, dif_pos hn, hlay, compressions_bind, compressions_otsLeaf]
      simp only [evalWithAnswerFn_bind]
      cases hleaf : evalWithAnswerFn f (otsLeaf parameter (layerUp k) (treeIndexAt index (layerUp k))
          (leafIndexAt index (layerUp k)) message (signature.layers (layerUp k)).counter
          (signature.layers (layerUp k)).chainValues : OracleComp HashSpec (Option Digest)) with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure,
            compressions_pure, Nat.add_zero, IsEmpty.forall_iff, and_true]
          rw [hsplit, layerCost, otsCost, hlen]
          omega
      | some value =>
          simp only [Option.isSome_some, ↓reduceIte, compressions_bind, compressions_treeFold]
          by_cases hzero : n = 0
          · subst hzero
            have hk : k + 1 = numLayers := by omega
            simp only [↓reduceIte, compressions_pure, evalWithAnswerFn_pure, Option.isSome_some,
              Nat.add_zero, forall_const, evalWithAnswerFn_bind]
            have hrest : ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) (messageLength j) = 0 := by
              rw [hk, Finset.Ico_self, Finset.sum_empty]
            rw [hsplit, hrest, layerCost, hlen]
            exact ⟨le_of_eq (by ring), by ring⟩
          · simp only [hzero, ↓reduceIte]
            have hmsg : (rootPayload (evalWithAnswerFn f (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath signature (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest))).length = messageLength (k + 1) := by
              rw [rootPayload_length, messageLength, if_neg (Nat.succ_ne_zero k)]
            obtain ⟨hle, heq⟩ := ih (k + 1) _ (by omega) (Nat.pos_of_ne_zero hzero) hmsg
            rw [hsplit, layerCost, hlen]
            refine ⟨by omega, fun hsome => ?_⟩
            simp only [evalWithAnswerFn_bind] at hsome
            rw [heq hsome]
            ring

/-- The verifier's cost of an accepted signature: the cached block of `P` (SHA-256 and BLAKE2s), the
96-byte digest, the forest, the encoding of the forest key (`52 + 32 T` bytes) and of each root above
it (68 bytes), at every
layer the 64 chain steps and the one-time leaf, and one node per level of the hypertree. -/
def verifyCost : Nat :=
  H.keyBlocks + H.cost 96 + forestCoords * coordCost H + H.cost (48 + (32 * forestCoords + 4)) + (numLayers - 1) * H.cost 68 +
    numLayers * (64 * stepCost H + H.cost 1072) + totalHeight * nodeCost H

/-- The cost of every layer of the walk, in closed form. -/
theorem sum_layerCost :
    ∑ j ∈ Finset.Ico 0 numLayers, layerCost H (layerUp j) (messageLength j) =
      H.cost (48 + (32 * forestCoords + 4)) + (numLayers - 1) * H.cost 68 + numLayers * (64 * stepCost H + H.cost 1072) +
        totalHeight * nodeCost H := by
  have hpos := numLayers_pos
  have hheights : ∑ j ∈ Finset.Ico 0 numLayers, layerHeight (layerUp j) = totalHeight := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range (fun j => layerHeight (layerUp j))]
    rw [Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  have hmsg : ∑ j ∈ Finset.Ico 0 numLayers, H.cost (48 + (messageLength j + 4)) =
      H.cost (48 + (32 * forestCoords + 4)) + (numLayers - 1) * H.cost 68 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hpos]
    simp only [messageLength, if_true, Nat.zero_add]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [if_neg (by simp only [Finset.mem_Ico] at hj; omega)] : ∀ j ∈ Finset.Ico (0 + 1) numLayers,
        H.cost (48 + ((if j = 0 then 32 * forestCoords else 16) + 4)) = H.cost 68), Finset.sum_const, Nat.card_Ico,
      smul_eq_mul]
  simp only [layerCost, otsCost, Finset.sum_add_distrib, ← Finset.sum_mul, hheights, hmsg,
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
  ring

attribute [local semireducible] Concrete.verify

/-- The compressions of one verification, with the cached block of `P` (SHA-256 and BLAKE2s). -/
def verifyCompressions (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Nat :=
  H.keyBlocks + compressions H f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

theorem verify_compressions_split (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verifyCompressions H f pk message signature =
      H.keyBlocks + H.cost 96 + forestCoords * coordCost H +
        compressions H f (verifyLayers pk.parameter
          (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
            signature.randomness : OracleComp HashSpec MessageDigest))) signature numLayers
          (rootsPayload (evalWithAnswerFn f (forestRecover pk.parameter
            (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest)))
            (digestMarks (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest))) signature.forest
            : OracleComp HashSpec ForestKey)))) := by
  rw [verifyCompressions, Concrete.verify, compressions_bind, compressions_messageDigest,
    compressions_bind, compressions_forestRecover, compressions_bind]
  split <;> simp only [compressions_pure] <;> ring

/-- **Verification cost.** Every accepted signature costs exactly `verifyCost` compressions of the
hash. -/
theorem verification_compressions (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature)
    (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions H f pk message signature = verifyCost H := by
  rw [verify_compressions_split]
  set digest := evalWithAnswerFn f (messageDigest pk.parameter pk.root message
    signature.randomness : OracleComp HashSpec MessageDigest)
  set key := evalWithAnswerFn f (forestRecover pk.parameter (digestIndex digest) (digestMarks digest)
    signature.forest : OracleComp HashSpec ForestKey)
  have hwalk := compressions_verifyLayers H f pk.parameter (digestIndex digest) signature numLayers 0
    (rootsPayload key) (Nat.zero_add _) numLayers_pos (by rw [rootsPayload_length]; rfl)
  simp only [Concrete.verify, evalWithAnswerFn_bind] at haccept
  split at haccept
  next root hroot =>
    rw [hwalk.2 (by rw [hroot]; rfl), sum_layerCost, verifyCost]
    ring
  next => simp at haccept

/-- Malformed signatures cannot make verification exceed its accepted-signature cost. -/
theorem verification_compressions_le (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verifyCompressions H f pk message signature ≤ verifyCost H := by
  rw [verify_compressions_split]
  set digest := evalWithAnswerFn f (messageDigest pk.parameter pk.root message
    signature.randomness : OracleComp HashSpec MessageDigest)
  set key := evalWithAnswerFn f (forestRecover pk.parameter (digestIndex digest) (digestMarks digest)
    signature.forest : OracleComp HashSpec ForestKey)
  have hwalk := compressions_verifyLayers H f pk.parameter (digestIndex digest) signature numLayers 0
    (rootsPayload key) (Nat.zero_add _) numLayers_pos (by rw [rootsPayload_length]; rfl)
  have := hwalk.1
  rw [sum_layerCost] at this
  rw [verifyCost]
  omega

end LeanForest.Cost
