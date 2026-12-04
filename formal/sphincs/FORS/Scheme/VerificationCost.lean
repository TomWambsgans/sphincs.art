import FORS.Scheme.Layout
import FORS.Scheme.Code
import FORS.Scheme.Correctness

/-!
Compression counts of the actual verifier's logged hash inputs, for each of the three hashes. A
tweakable model input is `P || ADRS || payload` (`n` bytes, the 16-byte `P` and the 32-byte address
first). Each hash puts it on the wire in its own way (a re-encoding injective on the scheme's inputs,
argued in PROOF.md), so only the count differs:

* Keccak-256 (FIPS 205's SHAKE instance, Keccak-256 standing in for SHAKE256) hashes it as it is:
  `n / 136 + 1` Keccak-f permutations (the padding takes at least one byte);
* SHA-256 (FIPS 205's SHA2 instance, category 1) hashes `P || 0^48`, one 64-byte block compressed
  once per key and verification, then the compressed address `ADRSc` (22 bytes: the layer on 1 byte,
  the low 8 bytes of the tree, the type on 1 byte, the three words) and the payload, `n - 26` bytes,
  with its at least 9 padding bytes: `⌈(n - 26 + 9) / 64⌉` compressions per call and one per key;
* BLAKE2s takes the SHA2 instance's layout, being a 64-byte-block compression too: the cached block
  of `P`, then `ADRSc || M` with no padding byte, `⌈(n - 26) / 64⌉` compressions per call and one per
  key.

The digest calls have no address (`P || root || m || BE32(i) || R`, 84 bytes). Their first 64 bytes
`P || root || m` are the same for every call and every randomizer of a message: SHA-256 and BLAKE2s
compress that block once per message (`messageBlocks`), then each call's last 20 bytes, one
compression with SHA-256's at least 9 padding bytes and with BLAKE2s (`digestCallCost`); Keccak-256
hashes the 84 bytes as they are, 1 Keccak-f permutation per call. A digest of `c` calls thus costs
`c` Keccak-f permutations and `1 + c` SHA-256 or BLAKE2s compressions. No tweakable input has 84
bytes (`48 + payload`, the payload 16, 20, 32, `16 k` or `16 v` bytes), so the length tells a digest
call (`callCost`). The other address-less
inputs, the key derivations `tag || S || 0/1` (44 bytes) and the randomizer `SK.prf || P || M'`
(93 bytes), are the signer's and key generation's: the verifier never makes them. These are the
accountings of `scripts/scheme.py` (`Hash`). The oracle's answers remain arbitrary; only the byte lengths
are counted.
-/

open OracleComp OracleSpec Finset

namespace FORS.Cost

variable [Params]

open Concrete

/-- The hash of a configuration. -/
inductive HashFn where
  | keccak256
  | blake2s
  | sha256
deriving DecidableEq

/-- Compressions of a call on an `n`-byte model input. -/
def HashFn.cost : HashFn → Nat → Nat
  | .keccak256, n => n / 136 + 1
  | .blake2s, n => (n - 26 + 63) / 64
  | .sha256, n => (n - 26 + 9 + 63) / 64

/-- The length of a digest call's input. -/
def digestInputBytes : Nat := 84

/-- The bytes of a digest call's prefix `P || root || m`, the same for every call and randomizer of a
message: one 64-byte block of SHA-256 and BLAKE2s. -/
def digestPrefixBytes : Nat := 64

/-- Compressions of a digest call: Keccak-256 hashes its 84 bytes as they are; SHA-256 and BLAKE2s go
on from the message's compressed block `P || root || m` with the call's last 20 bytes. -/
def HashFn.digestCallCost : HashFn → Nat
  | .keccak256 => digestInputBytes / 136 + 1
  | .blake2s => (digestInputBytes - digestPrefixBytes + 63) / 64
  | .sha256 => (digestInputBytes - digestPrefixBytes + 9 + 63) / 64

/-- Compressions of a call of the verifier on an `n`-byte input: a digest call (`n = 84`) costs
`digestCallCost`, every other input is a tweakable model input. -/
def HashFn.callCost (H : HashFn) (n : Nat) : Nat := if n = digestInputBytes then H.digestCallCost else H.cost n

/-- Compressions spent once per key and verification: the block of `P` of SHA-256 and BLAKE2s. -/
def HashFn.keyBlocks : HashFn → Nat
  | .keccak256 => 0
  | _ => 1

/-- Compressions spent once per message: the block `P || root || m` of the digest calls, with
SHA-256 and BLAKE2s. -/
def HashFn.messageBlocks : HashFn → Nat
  | .keccak256 => 0
  | _ => 1

variable (H : HashFn)

/-- Actual hash inputs on the execution selected by an arbitrary answer function. -/
def hashTrace {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    List HashInput := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- Compression count of the actual execution, with input lengths including parameter and address. -/
def compressions {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) : Nat :=
  ((hashTrace f oa).map (fun input => H.callCost input.length)).sum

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
    compressions H f (oracleHash input : OracleComp HashSpec HashOutput) = H.callCost input.length := rfl

theorem callCost_of_ne (n : Nat) (h : n ≠ digestInputBytes) : H.callCost n = H.cost n := if_neg h

theorem tweakableHashInput_length (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = 48 + payload.length := by
  simp [tweakableHashInput, tweakBytes, fieldBytes_length, bytesLE_length]
  omega

/-- A tweakable hash with a payload of other than 36 bytes (every payload of the verifier). -/
theorem compressions_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hlen : payload.length ≠ 36) :
    compressions H f (Concrete.tweakableHash parameter domain payload) =
      H.cost (48 + payload.length) := by
  rw [Concrete.tweakableHash, compressions_bind, compressions_oracleHash,
    compressions_pure, Nat.add_zero, tweakableHashInput_length,
    callCost_of_ne H _ (by unfold digestInputBytes; omega)]

theorem compressions_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    compressions H f (sequenceFin computation) = ∑ i : Fin n, compressions H f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      rw [sequenceFin, compressions_bind]
      simp only [compressions_bind, compressions_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

/-- A chain step (and a FORS leaf) hashes 64 bytes, a node 80. -/
abbrev stepCost : Nat := H.cost 64
abbrev nodeCost : Nat := H.cost 80

theorem compressions_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    compressions H f (chainWalk parameter lay tree leaf chain start steps value) = steps * stepCost H := by
  induction steps with
  | zero => simp [chainWalk]
  | succ steps ih =>
      rw [chainWalk, compressions_bind, dif_pos (by omega),
        compressions_tweakableHash H f _ _ _ (by rw [bytesLE_length]; decide),
        bytesLE_length, ih (by omega), Nat.succ_mul]

@[simp] theorem compressions_recoverChain (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (digit : Digit) (value : Digest) :
    compressions H f (recoverChain parameter lay tree leaf chain digit value) =
      (chainLength - 1 - digit.val) * stepCost H := by
  apply compressions_chainWalk
  have := digit.isLt
  omega

/-- A one-time leaf hashes its `v` chain ends: `48 + 16 v` bytes, 1,072 or 560. -/
@[simp] theorem compressions_leafHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    compressions H f (leafHash parameter lay tree leaf endpoints) = H.cost (48 + 16 * numChains) := by
  rw [leafHash, compressions_tweakableHash H f _ _ _
    (by rw [leafPayload, digest_vector_length]; have := numChains_ge; omega), leafPayload,
    digest_vector_length, Nat.mul_comm]

theorem rootsPayload_length (roots : FTree → Digest) : (rootsPayload roots).length = 16 * forsTrees := by
  rw [rootsPayload, digest_vector_length, Nat.mul_comm]

theorem rootPayload_length (root : Digest) : (rootPayload root).length = 16 := by
  simp [rootPayload, bytesLE_length]

/-- The encoding hashes the 16-byte message and the counter: 68 bytes. -/
theorem compressions_encode (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (hlen : message.length = 16) :
    compressions H f (encode parameter lay tree leaf message counter) = H.cost 68 := by
  rw [encode, compressions_bind, compressions_tweakableHash H f _ _ _
    (by rw [List.length_append, bytesBE_length, hlen]; decide)]
  simp only [List.length_append, bytesBE_length, hlen, compressions_pure, Nat.add_zero]

theorem compressions_treeFold (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (path : Nat → Digest)
    (levels : Nat) (value : Digest) :
    compressions H f (treeFold parameter lay tree leaf path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [treeFold]
  | succ levels ih =>
      rw [treeFold, compressions_bind, ih, Nat.succ_mul]
      dsimp only
      split <;> rw [compressions_tweakableHash H f _ _ _ (by simp [nodePayload, bytesLE_length])] <;>
        simp [nodePayload, bytesLE_length]

/-- One FORS tree: the leaf (64 bytes) and `a` folds up to the root. -/
def treeCost : Nat := stepCost H + forsHeight * nodeCost H

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)

@[simp] theorem compressions_forsLeafHash (leaf : FLeaf) (secret : Digest) :
    compressions H f (forsLeafHash parameter index κ leaf secret) = stepCost H := by
  rw [forsLeafHash, compressions_tweakableHash H f _ _ _ (by rw [bytesLE_length]; decide),
    bytesLE_length]

theorem compressions_forsFold (leaf : FLeaf) (path : Fin forsHeight → Digest)
    (levels : Nat) (hlevels : levels ≤ forsHeight) (value : Digest) :
    compressions H f (forsFold parameter index κ leaf path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [forsFold]
  | succ levels ih =>
      rw [forsFold, compressions_bind, ih (by omega), dif_pos (by omega), Nat.succ_mul]
      dsimp only
      split <;> rw [compressions_tweakableHash H f _ _ _ (by simp [nodePayload, bytesLE_length])] <;>
        simp [nodePayload, bytesLE_length]

@[simp] theorem compressions_treeRecover (leaf : FLeaf) (opening : TreeOpening) :
    compressions H f (treeRecover parameter index κ leaf opening) = treeCost H := by
  rw [treeRecover, compressions_bind, compressions_forsLeafHash,
    compressions_forsFold H f parameter index κ _ _ _ le_rfl, treeCost]

end Tree

/-- The FORS recovery: `k` trees, then `T_k` over the `k` roots (`48 + 16 k` bytes). -/
@[simp] theorem compressions_forsRecover (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    compressions H f (forsRecover parameter index leaves opening) =
      forsTrees * treeCost H + H.cost (48 + 16 * forsTrees) := by
  rw [forsRecover, compressions_bind, compressions_sequenceFin, forsRootsHash,
    compressions_tweakableHash H f _ _ _ (by rw [rootsPayload_length]; omega), rootsPayload_length]
  simp only [compressions_treeRecover, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem messageDigestInput_length (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    (messageDigestInput parameter root message randomness call).length = digestInputBytes := by
  simp [messageDigestInput, bytesLE_length, bytesBE_length, digestInputBytes]

/-- Every digest call costs `digestCallCost`, past the message's block. -/
@[simp] theorem compressions_messageDigest (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    compressions H f (messageDigest parameter root message randomness) =
      digestCalls * H.digestCallCost := by
  simp only [messageDigest, compressions_bind, compressions_sequenceFin, messageDigestCall,
    compressions_oracleHash, messageDigestInput_length, HashFn.callCost, if_true,
    compressions_pure, Nat.add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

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

/-- Recovery after an admissible encoding: the encoding of a 16-byte message (68 bytes), the
`v (2^w - 1) - T` chain steps that complete the signed positions (64, or 179 for the compact code),
the leaf. -/
def otsCost : Nat :=
  H.cost 68 + Completeness.verifierChainSteps * stepCost H + H.cost (48 + 16 * numChains)

/-- Recovery of a 16-byte message spends `otsCost` after an admissible encoding, or the encoding
alone on rejection. -/
theorem compressions_otsLeaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (values : ChainIndex → Digest) (hlen : message.length = 16) :
    compressions H f (otsLeaf parameter lay tree leaf message counter values) =
      if (evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
        : OracleComp HashSpec (Option Digest))).isSome then otsCost H
      else H.cost 68 := by
  cases henc : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) with
  | none =>
      simp only [otsLeaf, compressions_bind, compressions_encode H f _ _ _ _ _ _ hlen,
        evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, compressions_pure, Nat.add_zero]
  | some word =>
      have hvalid := encode_valid f parameter lay tree leaf message counter word henc
      simp only [otsLeaf, compressions_bind, compressions_encode H f _ _ _ _ _ _ hlen,
        evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte,
        compressions_sequenceFin, compressions_recoverChain, compressions_leafHash,
        compressions_pure, Nat.add_zero, ← Finset.sum_mul,
        Completeness.verification_chain_steps word hvalid, otsCost]
      ring

/-- One layer of the walk: the one-time recovery of its 16-byte message and the fold of its path. -/
def layerCost (lay : Layer) : Nat :=
  otsCost H + layerHeight lay * nodeCost H

attribute [local irreducible] otsLeaf encode sequenceFin chainWalk recoverChain leafHash
  forsRecover treeFold messageDigest

/-- The walk from the layer `k` steps above the bottom costs the sum of its layers when it accepts,
and at most that sum otherwise. Every layer's message is 16 bytes: the FORS key, then a root. -/
theorem compressions_verifyLayers (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (signature : Signature) :
    ∀ n k (message : HashInput), k + n = numLayers → 0 < n → message.length = 16 →
      (compressions H f (verifyLayers parameter index signature n message) ≤
        ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j)) ∧
      ((evalWithAnswerFn f (verifyLayers parameter index signature n message
          : OracleComp HashSpec (Option Digest))).isSome →
        compressions H f (verifyLayers parameter index signature n message) =
          ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j)) := by
  intro n
  induction n with
  | zero => intro k _ _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
      intro k message hkn _ hlen
      have hn : n < numLayers := by omega
      have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
        apply Fin.ext; simp only [layerUp]; omega
      have hsplit : ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j) =
          layerCost H (layerUp k) + ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [verifyLayers, dif_pos hn, hlay, compressions_bind, compressions_otsLeaf H f _ _ _ _ _ _ _ hlen]
      simp only [evalWithAnswerFn_bind]
      cases hleaf : evalWithAnswerFn f (otsLeaf parameter (layerUp k) (treeIndexAt index (layerUp k))
          (leafIndexAt index (layerUp k)) message (signature.layers (layerUp k)).counter
          (signature.layers (layerUp k)).chainValues : OracleComp HashSpec (Option Digest)) with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure,
            compressions_pure, Nat.add_zero, IsEmpty.forall_iff, and_true]
          rw [hsplit, layerCost, otsCost]
          omega
      | some value =>
          simp only [Option.isSome_some, ↓reduceIte, compressions_bind, compressions_treeFold]
          by_cases hzero : n = 0
          · subst hzero
            have hk : k + 1 = numLayers := by omega
            simp only [↓reduceIte, compressions_pure, evalWithAnswerFn_pure, Option.isSome_some,
              Nat.add_zero, forall_const, evalWithAnswerFn_bind]
            have hrest : ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) = 0 := by
              rw [hk, Finset.Ico_self, Finset.sum_empty]
            rw [hsplit, hrest, layerCost]
            exact ⟨le_of_eq (by ring), by ring⟩
          · simp only [hzero, ↓reduceIte]
            obtain ⟨hle, heq⟩ := ih (k + 1) _ (by omega) (Nat.pos_of_ne_zero hzero)
              (rootPayload_length (evalWithAnswerFn f (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath signature (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest)))
            rw [hsplit, layerCost]
            refine ⟨by omega, fun hsome => ?_⟩
            simp only [evalWithAnswerFn_bind] at hsome
            rw [heq hsome]
            ring

/-- The verifier's cost of an accepted signature: the key's block of `P` and the message's block
`P || root || m` (SHA-256, BLAKE2s), the digest calls, FORS (per tree the 64-byte leaf and `a` 80-byte nodes, then
`T_k` over the `k` roots, `48 + 16 k` bytes), at every layer the 68-byte encoding of its 16-byte
message, the `v (2^w - 1) - T` chain steps and the one-time leaf of `48 + 16 v` bytes (64 steps and
1,072 bytes, or 179 steps and 560 bytes for the compact code), and one node per level of the
hypertree. -/
def verifyCost : Nat :=
  H.keyBlocks + H.messageBlocks + digestCalls * H.digestCallCost + forsTrees * treeCost H +
    H.cost (48 + 16 * forsTrees) +
    numLayers * H.cost 68 +
    numLayers * (Completeness.verifierChainSteps * stepCost H + H.cost (48 + 16 * numChains)) +
    totalHeight * nodeCost H

/-- The cost of every layer of the walk, in closed form. -/
theorem sum_layerCost :
    ∑ j ∈ Finset.Ico 0 numLayers, layerCost H (layerUp j) =
      numLayers * H.cost 68 +
        numLayers * (Completeness.verifierChainSteps * stepCost H + H.cost (48 + 16 * numChains)) +
        totalHeight * nodeCost H := by
  have hheights : ∑ j ∈ Finset.Ico 0 numLayers, layerHeight (layerUp j) = totalHeight := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range (fun j => layerHeight (layerUp j))]
    rw [Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  simp only [layerCost, otsCost, Finset.sum_add_distrib, ← Finset.sum_mul, hheights,
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
  ring

attribute [local semireducible] Concrete.verify

/-- The compressions of one verification, with the key's block of `P` and the message's block
`P || root || m`. -/
def verifyCompressions (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Nat :=
  H.keyBlocks + H.messageBlocks +
    compressions H f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

theorem verify_compressions_split (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verifyCompressions H f pk message signature =
      H.keyBlocks + H.messageBlocks + digestCalls * H.digestCallCost +
        (forsTrees * treeCost H + H.cost (48 + 16 * forsTrees)) +
        compressions H f (verifyLayers pk.parameter
          (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
            signature.randomness : OracleComp HashSpec MessageDigest))) signature numLayers
          (rootPayload (evalWithAnswerFn f (forsRecover pk.parameter
            (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest)))
            (digestLeaves (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest))) signature.fors
            : OracleComp HashSpec ForsKey)))) := by
  rw [verifyCompressions, Concrete.verify, compressions_bind, compressions_messageDigest,
    compressions_bind, compressions_forsRecover, compressions_bind]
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
  set key := evalWithAnswerFn f (forsRecover pk.parameter (digestIndex digest) (digestLeaves digest)
    signature.fors : OracleComp HashSpec ForsKey)
  have hwalk := compressions_verifyLayers H f pk.parameter (digestIndex digest) signature numLayers 0
    (rootPayload key) (Nat.zero_add _) numLayers_pos (rootPayload_length key)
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
  set key := evalWithAnswerFn f (forsRecover pk.parameter (digestIndex digest) (digestLeaves digest)
    signature.fors : OracleComp HashSpec ForsKey)
  have hwalk := compressions_verifyLayers H f pk.parameter (digestIndex digest) signature numLayers 0
    (rootPayload key) (Nat.zero_add _) numLayers_pos (rootPayload_length key)
  have := hwalk.1
  rw [sum_layerCost] at this
  rw [verifyCost]
  omega

end FORS.Cost
