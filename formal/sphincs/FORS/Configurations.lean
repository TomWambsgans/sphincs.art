import FORS.Scheme.VerificationCost

/-! **The FORS configurations: sizes and verification costs.** A configuration is a hash size, a
WOTS+C code, a height `h`, a shape (pruned: one tree of height `h`, of which key generation builds a
kept subtree; layered: a hypertree of three or four layers) and FORS of `k` trees of height `a`. The
hash is Keccak-256.

At 127 bits (hash values of 16 bytes, `hashBytes = 16`), 20 shapes:
* The signer-friendly set (64 chains of length 4, `winternitzBits = 2`), 10 shapes: heights 20, 22,
  24, 26, 28; a layered key has a top layer of 10 over two equal layers of 7, 8 or 9, at heights 24,
  26, 28; FORS is 24 trees of height 10, but 19 and 23 trees of height 9 for the layered keys of the
  lifetimes `2^24` and `2^26`, both at height 24.
* The compact set (32 chains of length 16, `winternitzBits = 4`), 10 shapes, in the second part of
  the file: pruned keys of heights 22, 24, 26, 28 with 13 trees of height 13 (also 16 at height 28);
  layered keys 10 + 8 + 8 (height 26) and 12 + 8 + 8 (height 28) with 13 to 21 trees of height 11.

At 159 bits (20 bytes) and at 191 bits (24 bytes), 20 shapes each, in the third part of the file,
which `scripts/configurations_levels.py` writes: per parameter set, the pruned key and the layered key
of each lifetime.

The size of a signature and the Keccak-f permutations of an accepted verification depend only on the
hash size, the code, the height, the number of layers and FORS (`Layout.signature_size`,
`Cost.verification_compressions`): the theorems below hold for every `Params` of the configuration,
whatever its kept subtree and signature limit. One cost also depends on the height of the bottom
layer, through the bytes of the digest (`keccak256_l159_h28_layered_k22`). The figures are those of
`scripts/scheme.py`. -/

open OracleComp

namespace FORS.Configurations

variable [Params]

open Concrete Cost

/-- The bottom layer is a layer: at least 6 and at most `h` high. -/
theorem bottomHeight_bounds : 6 ≤ bottomHeight ∧ bottomHeight ≤ totalHeight := by
  refine ⟨?_, bottomHeight_le⟩
  have := Params.lowerHeight_ge
  have := lowerHeight_le_max
  unfold bottomHeight layerHeight
  split <;> omega

/-- At 16 bytes, two-bit digits name the code of 64 chains. -/
theorem numChains_of_two (hn : hashBytes = 16) (hw : winternitzBits = 2) : numChains = 64 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 64 chains of length 4 walks 64 chain steps per key. -/
theorem verifierChainSteps_of_two (hn : hashBytes = 16) (hw : winternitzBits = 2) :
    Completeness.verifierChainSteps = 64 := by
  have hD : digestBits = 128 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

/-- At 16 bytes, four-bit digits name the code of 32 chains. -/
theorem numChains_of_four (hn : hashBytes = 16) (hw : winternitzBits = 4) : numChains = 32 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 32 chains of length 16 walks 179 chain steps per key. -/
theorem verifierChainSteps_of_four (hn : hashBytes = 16) (hw : winternitzBits = 4) :
    Completeness.verifierChainSteps = 179 := by
  have hD : digestBits = 128 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

/-- The digest calls of a configuration: its `DIGEST_BYTES` fixes them whatever the height of the
bottom layer. -/
theorem digestCalls_of {h k a : Nat} (c : Nat) (hH : totalHeight = h) (hk : forsTrees = k)
    (ha : forsHeight = a)
    (hc : ∀ B, 6 ≤ B → B ≤ h → ((h - B + 7) / 8 + (B + 7) / 8 + (k * a + 7) / 8 + 31) / 32 = c) :
    digestCalls = c := by
  obtain ⟨h6, hle⟩ := bottomHeight_bounds
  unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
  rw [hk, ha, hH] at *
  exact hc _ h6 hle

/-- A one-layer key: its bottom layer is its tree. -/
theorem bottomHeight_of_pruned (hd : numLayers = 1) : bottomHeight = totalHeight := by
  have h : bottomHeight = if numLayers - 1 = 0 then maxLayerHeight else lowerHeight := rfl
  rw [h]
  simp [maxLayerHeight, hd]

/-- A layered key: its bottom layer is `lowerHeight` high. -/
theorem bottomHeight_of_layered (hd : 2 ≤ numLayers) : bottomHeight = lowerHeight := by
  have h : bottomHeight = if numLayers - 1 = 0 then maxLayerHeight else lowerHeight := rfl
  rw [h, if_neg (by omega)]

/-- The digest calls of a configuration whose bottom layer is `B` high: for a digest of exactly 32
bytes, where another bottom layer would take one byte and one call more. -/
theorem digestCalls_of_bottom {h k a B : Nat} (c : Nat) (hH : totalHeight = h) (hk : forsTrees = k)
    (ha : forsHeight = a) (hB : bottomHeight = B)
    (hc : ((h - B + 7) / 8 + (B + 7) / 8 + (k * a + 7) / 8 + 31) / 32 = c) :
    digestCalls = c := by
  unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
  rw [hk, ha, hH, hB]
  exact hc

section h20_pruned_k24

variable (hH : totalHeight = 20) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 20, one tree, `k = 24`: 5,588 bytes. -/
theorem size_h20_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5588 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 20, one tree, `k = 24`: an accepted signature costs 363 Keccak-f permutations. -/
theorem keccak256_h20_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 363 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h20_pruned_k24

section h22_pruned_k24

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 22, one tree, `k = 24`: 5,620 bytes. -/
theorem size_h22_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5620 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 22, one tree, `k = 24`: an accepted signature costs 365 Keccak-f permutations. -/
theorem keccak256_h22_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 365 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h22_pruned_k24

section h24_pruned_k24

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 24, one tree, `k = 24`: 5,652 bytes. -/
theorem size_h24_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5652 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 24, one tree, `k = 24`: an accepted signature costs 367 Keccak-f permutations. -/
theorem keccak256_h24_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 367 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h24_pruned_k24

section h24_layered_k19

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 19) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: 6,524 bytes. -/
theorem size_h24_layered_k19 (signature : Signature) : (serializeSignature signature).length = 6524 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: an accepted signature costs 437 Keccak-f permutations. -/
theorem keccak256_h24_layered_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 437 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h24_layered_k19

section h24_layered_k23

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 23) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: 7,164 bytes. -/
theorem size_h24_layered_k23 (signature : Signature) : (serializeSignature signature).length = 7164 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: an accepted signature costs 478 Keccak-f permutations. -/
theorem keccak256_h24_layered_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 478 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h24_layered_k23

section h24_layered_k24

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 24`: 7,708 bytes. -/
theorem size_h24_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7708 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 24, layers 10 + 7 + 7, `k = 24`: an accepted signature costs 513 Keccak-f permutations. -/
theorem keccak256_h24_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 513 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h24_layered_k24

section h26_pruned_k24

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 26, one tree, `k = 24`: 5,684 bytes. -/
theorem size_h26_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5684 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 26, one tree, `k = 24`: an accepted signature costs 369 Keccak-f permutations. -/
theorem keccak256_h26_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 369 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h26_pruned_k24

section h26_layered_k24

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 26, layers 10 + 8 + 8, `k = 24`: 7,740 bytes. -/
theorem size_h26_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7740 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 26, layers 10 + 8 + 8, `k = 24`: an accepted signature costs 515 Keccak-f permutations. -/
theorem keccak256_h26_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 515 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h26_layered_k24

section h28_pruned_k24

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 28, one tree, `k = 24`: 5,716 bytes. -/
theorem size_h28_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5716 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 28, one tree, `k = 24`: an accepted signature costs 371 Keccak-f permutations. -/
theorem keccak256_h28_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 371 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h28_pruned_k24

section h28_layered_k24

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, height 28, layers 10 + 9 + 9, `k = 24`: 7,772 bytes. -/
theorem size_h28_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7772 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hn hw, hn]

/-- Verification cost, height 28, layers 10 + 9 + 9, `k = 24`: an accepted signature costs 517 Keccak-f permutations. -/
theorem keccak256_h28_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 517 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hn hw, numChains_of_two hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end h28_layered_k24

/-! ## The compact parameter set

WOTS+C of 32 chains of length 16 (`winternitzBits = 4`): the 10 shapes of
`scripts/scheme.py`, a pruned key of each height and FORS shape and a layered key of each FORS shape. -/

section compact_h22_pruned_k13

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 13) (ha : forsHeight = 13)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 22, one tree, `k = 13`, `a = 13`: 3,796 bytes. -/
theorem size_compact_h22_pruned_k13 (signature : Signature) : (serializeSignature signature).length = 3796 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 22, one tree, `k = 13`, `a = 13`: an accepted signature costs 392 Keccak-f permutations. -/
theorem keccak256_compact_h22_pruned_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 392 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h22_pruned_k13

section compact_h24_pruned_k13

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 13) (ha : forsHeight = 13)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 24, one tree, `k = 13`, `a = 13`: 3,828 bytes. -/
theorem size_compact_h24_pruned_k13 (signature : Signature) : (serializeSignature signature).length = 3828 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 24, one tree, `k = 13`, `a = 13`: an accepted signature costs 394 Keccak-f permutations. -/
theorem keccak256_compact_h24_pruned_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 394 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h24_pruned_k13

section compact_h26_pruned_k13

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 13) (ha : forsHeight = 13)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 26, one tree, `k = 13`, `a = 13`: 3,860 bytes. -/
theorem size_compact_h26_pruned_k13 (signature : Signature) : (serializeSignature signature).length = 3860 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 26, one tree, `k = 13`, `a = 13`: an accepted signature costs 396 Keccak-f permutations. -/
theorem keccak256_compact_h26_pruned_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 396 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h26_pruned_k13

section compact_h26_layered_k13

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 13) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 26, layers 10 + 8 + 8, `k = 13`, `a = 11`: 4,476 bytes. -/
theorem size_compact_h26_layered_k13 (signature : Signature) : (serializeSignature signature).length = 4476 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 26, layers 10 + 8 + 8, `k = 13`, `a = 11`: an accepted signature costs 740 Keccak-f permutations. -/
theorem keccak256_compact_h26_layered_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 740 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h26_layered_k13

section compact_h28_pruned_k13

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 13) (ha : forsHeight = 13)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, one tree, `k = 13`, `a = 13`: 3,892 bytes. -/
theorem size_compact_h28_pruned_k13 (signature : Signature) : (serializeSignature signature).length = 3892 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, one tree, `k = 13`, `a = 13`: an accepted signature costs 398 Keccak-f permutations. -/
theorem keccak256_compact_h28_pruned_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 398 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_pruned_k13

section compact_h28_pruned_k16

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 16) (ha : forsHeight = 13)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, one tree, `k = 16`, `a = 13`: 4,564 bytes. -/
theorem size_compact_h28_pruned_k16 (signature : Signature) : (serializeSignature signature).length = 4564 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, one tree, `k = 16`, `a = 13`: an accepted signature costs 441 Keccak-f permutations. -/
theorem keccak256_compact_h28_pruned_k16 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 441 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_pruned_k16

section compact_h28_layered_k13

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 13) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, layers 12 + 8 + 8, `k = 13`, `a = 11`: 4,508 bytes. -/
theorem size_compact_h28_layered_k13 (signature : Signature) : (serializeSignature signature).length = 4508 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, layers 12 + 8 + 8, `k = 13`, `a = 11`: an accepted signature costs 742 Keccak-f permutations. -/
theorem keccak256_compact_h28_layered_k13 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 742 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_layered_k13

section compact_h28_layered_k15

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 15) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, layers 12 + 8 + 8, `k = 15`, `a = 11`: 4,892 bytes. -/
theorem size_compact_h28_layered_k15 (signature : Signature) : (serializeSignature signature).length = 4892 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, layers 12 + 8 + 8, `k = 15`, `a = 11`: an accepted signature costs 767 Keccak-f permutations. -/
theorem keccak256_compact_h28_layered_k15 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 767 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_layered_k15

section compact_h28_layered_k17

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 17) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, layers 12 + 8 + 8, `k = 17`, `a = 11`: 5,276 bytes. -/
theorem size_compact_h28_layered_k17 (signature : Signature) : (serializeSignature signature).length = 5276 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, layers 12 + 8 + 8, `k = 17`, `a = 11`: an accepted signature costs 791 Keccak-f permutations. -/
theorem keccak256_compact_h28_layered_k17 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 791 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_layered_k17

section compact_h28_layered_k21

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 21) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 16)
include hH hd hk ha hw hn

/-- Signature size, compact, height 28, layers 12 + 8 + 8, `k = 21`, `a = 11`: 6,044 bytes. -/
theorem size_compact_h28_layered_k21 (signature : Signature) : (serializeSignature signature).length = 6044 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four hn hw, hn]

/-- Verification cost, compact, height 28, layers 12 + 8 + 8, `k = 21`, `a = 11`: an accepted signature costs 840 Keccak-f permutations. -/
theorem keccak256_compact_h28_layered_k21 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 840 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four hn hw, numChains_of_four hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end compact_h28_layered_k21

/-! # The levels of 159 and 191 bits

Hash values of 20 bytes (159 bits) and of 24 bytes (191 bits): `hashBytes = 20` or `24` names the level, and with
`winternitzBits` the code (80 or 96 chains of length 4, 40 or 48 chains of length 16). Per level and parameter
set, 10 shapes: the pruned key and the uniform (layered) key of each lifetime `2^24`, …, `2^32`; 40 shapes, 40
size theorems and 40 cost theorems, with the figures of `scripts/scheme.py` (`site/data.json`). This part of
the file is written by `scripts/configurations_levels.py`, which recomputes every figure from the two formulas
(`signature_size`, `Cost.verifyCost`) before it writes it. -/

/-! ## 159 bits, the signer-friendly parameter set

Hash values of 20 bytes, WOTS+C of 80 chains of length 4 and target sum 156 (`winternitzBits = 2`): the
verifier walks 84 chain steps per key and hashes a one-time leaf of 1,652 bytes. Pruned keys of heights 20,
22, 24, 26, 28 with FORS 32×10 (trees × height); layered keys 10 + 7 + 7 (FORS 26×9, 30×9), 10 + 6 + 6 + 6
(FORS 21×11, 22×10), 12 + 8 + 8 (FORS 32×10). -/

/-- At 20 bytes, two-bit digits name the code of 80 chains. -/
theorem numChains_of_two20 (hn : hashBytes = 20) (hw : winternitzBits = 2) : numChains = 80 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 80 chains of length 4 walks 84 chain steps per key. -/
theorem verifierChainSteps_of_two20 (hn : hashBytes = 20) (hw : winternitzBits = 2) :
    Completeness.verifierChainSteps = 84 := by
  have hD : digestBits = 160 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

section l159_h20_pruned_k32

variable (hH : totalHeight = 20) (hd : numLayers = 1) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 20, one tree, `k = 32`, `a = 10`: 9,064 bytes. -/
theorem size_l159_h20_pruned_k32 (signature : Signature) : (serializeSignature signature).length = 9064 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 20, one tree, `k = 32`, `a = 10`: an accepted signature costs 478 Keccak-f permutations. -/
theorem keccak256_l159_h20_pruned_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 478 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h20_pruned_k32

section l159_h22_pruned_k32

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 22, one tree, `k = 32`, `a = 10`: 9,104 bytes. -/
theorem size_l159_h22_pruned_k32 (signature : Signature) : (serializeSignature signature).length = 9104 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 22, one tree, `k = 32`, `a = 10`: an accepted signature costs 480 Keccak-f permutations. -/
theorem keccak256_l159_h22_pruned_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 480 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h22_pruned_k32

section l159_h24_pruned_k32

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 24, one tree, `k = 32`, `a = 10`: 9,144 bytes. -/
theorem size_l159_h24_pruned_k32 (signature : Signature) : (serializeSignature signature).length = 9144 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 24, one tree, `k = 32`, `a = 10`: an accepted signature costs 482 Keccak-f permutations. -/
theorem keccak256_l159_h24_pruned_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 482 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h24_pruned_k32

section l159_h24_layered_k26

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 26) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 24, layers 10 + 7 + 7, `k = 26`, `a = 9`: 10,512 bytes. -/
theorem size_l159_h24_layered_k26 (signature : Signature) : (serializeSignature signature).length = 10512 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 24, layers 10 + 7 + 7, `k = 26`, `a = 9`: an accepted signature costs 585 Keccak-f permutations. -/
theorem keccak256_l159_h24_layered_k26 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 585 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h24_layered_k26

section l159_h24_layered_k30

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 30) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 24, layers 10 + 7 + 7, `k = 30`, `a = 9`: 11,312 bytes. -/
theorem size_l159_h24_layered_k30 (signature : Signature) : (serializeSignature signature).length = 11312 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 24, layers 10 + 7 + 7, `k = 30`, `a = 9`: an accepted signature costs 625 Keccak-f permutations. -/
theorem keccak256_l159_h24_layered_k30 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 625 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h24_layered_k30

section l159_h26_pruned_k32

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 26, one tree, `k = 32`, `a = 10`: 9,184 bytes. -/
theorem size_l159_h26_pruned_k32 (signature : Signature) : (serializeSignature signature).length = 9184 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 26, one tree, `k = 32`, `a = 10`: an accepted signature costs 484 Keccak-f permutations. -/
theorem keccak256_l159_h26_pruned_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 484 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h26_pruned_k32

section l159_h28_pruned_k32

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 28, one tree, `k = 32`, `a = 10`: 9,224 bytes. -/
theorem size_l159_h28_pruned_k32 (signature : Signature) : (serializeSignature signature).length = 9224 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 28, one tree, `k = 32`, `a = 10`: an accepted signature costs 486 Keccak-f permutations. -/
theorem keccak256_l159_h28_pruned_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 486 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h28_pruned_k32

section l159_h28_layered_k21

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 21) (ha : forsHeight = 11)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 28, layers 10 + 6 + 6 + 6, `k = 21`, `a = 11`: 12,036 bytes. -/
theorem size_l159_h28_layered_k21 (signature : Signature) : (serializeSignature signature).length = 12036 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 28, layers 10 + 6 + 6 + 6, `k = 21`, `a = 11`: an accepted signature costs 678 Keccak-f permutations. -/
theorem keccak256_l159_h28_layered_k21 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 678 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h28_layered_k21

section l159_h28_layered_k22

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 22) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 28, layers 10 + 6 + 6 + 6, `k = 22`, `a = 10`: 11,836 bytes. -/
theorem size_l159_h28_layered_k22 (signature : Signature) : (serializeSignature signature).length = 11836 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 28, layers 10 + 6 + 6 + 6, `k = 22`, `a = 10`: an accepted signature costs 667 Keccak-f permutations.
The digest is 32 bytes, one call: 4 of index, the bottom layer being 6 high, and 28 of FORS leaves;
with a bottom layer of 9 or more it would be 33 bytes, two calls, hence `hℓ`. -/
theorem keccak256_l159_h28_layered_k22 (hℓ : lowerHeight = 6) (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 667 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of_bottom 1 hH hk ha ((bottomHeight_of_layered (by omega)).trans hℓ) (by decide), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h28_layered_k22

section l159_h28_layered_k32

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 32) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, height 28, layers 12 + 8 + 8, `k = 32`, `a = 10`: 12,432 bytes. -/
theorem size_l159_h28_layered_k32 (signature : Signature) : (serializeSignature signature).length = 12432 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two20 hn hw, hn]

/-- Verification cost, 159 bits, height 28, layers 12 + 8 + 8, `k = 32`, `a = 10`: an accepted signature costs 682 Keccak-f permutations. -/
theorem keccak256_l159_h28_layered_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 682 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two20 hn hw, numChains_of_two20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_h28_layered_k32

/-! ## 159 bits, the compact parameter set

Hash values of 20 bytes, WOTS+C of 40 chains of length 16 and target sum 367 (`winternitzBits = 4`): the
verifier walks 233 chain steps per key and hashes a one-time leaf of 852 bytes. Pruned keys of heights 22, 24,
26, 28 with FORS 19×12 and of height 28 with FORS 22×12 (trees × height); layered keys 12 + 7 + 7 (FORS 17×11,
19×11, 21×11, 26×11), 10 + 6 + 6 + 6 (FORS 26×11). -/

/-- At 20 bytes, four-bit digits name the code of 40 chains. -/
theorem numChains_of_four20 (hn : hashBytes = 20) (hw : winternitzBits = 4) : numChains = 40 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 40 chains of length 16 walks 233 chain steps per key. -/
theorem verifierChainSteps_of_four20 (hn : hashBytes = 20) (hw : winternitzBits = 4) :
    Completeness.verifierChainSteps = 233 := by
  have hD : digestBits = 160 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

section l159_compact_h22_pruned_k19

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 19) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 22, one tree, `k = 19`, `a = 12`: 6,204 bytes. -/
theorem size_l159_compact_h22_pruned_k19 (signature : Signature) : (serializeSignature signature).length = 6204 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 22, one tree, `k = 19`, `a = 12`: an accepted signature costs 515 Keccak-f permutations.
The digest is 32 bytes, one call: 3 of index, for one tree, and 29 of FORS leaves (`numLayers = 1`). -/
theorem keccak256_l159_compact_h22_pruned_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 515 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of_bottom 1 hH hk ha ((bottomHeight_of_pruned hd).trans hH) (by decide), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h22_pruned_k19

section l159_compact_h24_pruned_k19

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 19) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 24, one tree, `k = 19`, `a = 12`: 6,244 bytes. -/
theorem size_l159_compact_h24_pruned_k19 (signature : Signature) : (serializeSignature signature).length = 6244 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 24, one tree, `k = 19`, `a = 12`: an accepted signature costs 517 Keccak-f permutations.
The digest is 32 bytes, one call: 3 of index, for one tree, and 29 of FORS leaves (`numLayers = 1`). -/
theorem keccak256_l159_compact_h24_pruned_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 517 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of_bottom 1 hH hk ha ((bottomHeight_of_pruned hd).trans hH) (by decide), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h24_pruned_k19

section l159_compact_h26_pruned_k19

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 19) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 26, one tree, `k = 19`, `a = 12`: 6,284 bytes. -/
theorem size_l159_compact_h26_pruned_k19 (signature : Signature) : (serializeSignature signature).length = 6284 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 26, one tree, `k = 19`, `a = 12`: an accepted signature costs 520 Keccak-f permutations. -/
theorem keccak256_l159_compact_h26_pruned_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 520 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h26_pruned_k19

section l159_compact_h26_layered_k17

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 17) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 17`, `a = 11`: 7,032 bytes. -/
theorem size_l159_compact_h26_layered_k17 (signature : Signature) : (serializeSignature signature).length = 7032 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 17`, `a = 11`: an accepted signature costs 957 Keccak-f permutations. -/
theorem keccak256_l159_compact_h26_layered_k17 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 957 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h26_layered_k17

section l159_compact_h26_layered_k19

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 19) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 19`, `a = 11`: 7,512 bytes. -/
theorem size_l159_compact_h26_layered_k19 (signature : Signature) : (serializeSignature signature).length = 7512 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 19`, `a = 11`: an accepted signature costs 982 Keccak-f permutations. -/
theorem keccak256_l159_compact_h26_layered_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 982 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h26_layered_k19

section l159_compact_h26_layered_k21

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 21) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 21`, `a = 11`: 7,992 bytes. -/
theorem size_l159_compact_h26_layered_k21 (signature : Signature) : (serializeSignature signature).length = 7992 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 21`, `a = 11`: an accepted signature costs 1,007 Keccak-f permutations. -/
theorem keccak256_l159_compact_h26_layered_k21 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1007 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h26_layered_k21

section l159_compact_h26_layered_k26

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 26) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 26`, `a = 11`: 9,192 bytes. -/
theorem size_l159_compact_h26_layered_k26 (signature : Signature) : (serializeSignature signature).length = 9192 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 26, layers 12 + 7 + 7, `k = 26`, `a = 11`: an accepted signature costs 1,068 Keccak-f permutations. -/
theorem keccak256_l159_compact_h26_layered_k26 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1068 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h26_layered_k26

section l159_compact_h28_pruned_k19

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 19) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 28, one tree, `k = 19`, `a = 12`: 6,324 bytes. -/
theorem size_l159_compact_h28_pruned_k19 (signature : Signature) : (serializeSignature signature).length = 6324 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 28, one tree, `k = 19`, `a = 12`: an accepted signature costs 522 Keccak-f permutations. -/
theorem keccak256_l159_compact_h28_pruned_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 522 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h28_pruned_k19

section l159_compact_h28_pruned_k22

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 22) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 28, one tree, `k = 22`, `a = 12`: 7,104 bytes. -/
theorem size_l159_compact_h28_pruned_k22 (signature : Signature) : (serializeSignature signature).length = 7104 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 28, one tree, `k = 22`, `a = 12`: an accepted signature costs 561 Keccak-f permutations. -/
theorem keccak256_l159_compact_h28_pruned_k22 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 561 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h28_pruned_k22

section l159_compact_h28_layered_k26

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 26) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 20)
include hH hd hk ha hw hn

/-- Signature size, 159 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 26`, `a = 11`: 10,036 bytes. -/
theorem size_l159_compact_h28_layered_k26 (signature : Signature) : (serializeSignature signature).length = 10036 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four20 hn hw, hn]

/-- Verification cost, 159 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 26`, `a = 11`: an accepted signature costs 1,311 Keccak-f permutations. -/
theorem keccak256_l159_compact_h28_layered_k26 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1311 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four20 hn hw, numChains_of_four20 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l159_compact_h28_layered_k26

/-! ## 191 bits, the signer-friendly parameter set

Hash values of 24 bytes, WOTS+C of 96 chains of length 4 and target sum 183 (`winternitzBits = 2`): the
verifier walks 105 chain steps per key and hashes a one-time leaf of 2,360 bytes. Pruned keys of heights 20,
22, 24, 26, 28 with FORS 39×10 (trees × height); layered keys 10 + 7 + 7 (FORS 32×9, 37×9), 10 + 6 + 6 + 6
(FORS 27×10), 12 + 8 + 8 (FORS 31×10, 39×10). -/

/-- At 24 bytes, two-bit digits name the code of 96 chains. -/
theorem numChains_of_two24 (hn : hashBytes = 24) (hw : winternitzBits = 2) : numChains = 96 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 96 chains of length 4 walks 105 chain steps per key. -/
theorem verifierChainSteps_of_two24 (hn : hashBytes = 24) (hw : winternitzBits = 2) :
    Completeness.verifierChainSteps = 105 := by
  have hD : digestBits = 192 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

section l191_h20_pruned_k39

variable (hH : totalHeight = 20) (hd : numLayers = 1) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 20, one tree, `k = 39`, `a = 10`: 13,108 bytes. -/
theorem size_l191_h20_pruned_k39 (signature : Signature) : (serializeSignature signature).length = 13108 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 20, one tree, `k = 39`, `a = 10`: an accepted signature costs 583 Keccak-f permutations. -/
theorem keccak256_l191_h20_pruned_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 583 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h20_pruned_k39

section l191_h22_pruned_k39

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 22, one tree, `k = 39`, `a = 10`: 13,156 bytes. -/
theorem size_l191_h22_pruned_k39 (signature : Signature) : (serializeSignature signature).length = 13156 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 22, one tree, `k = 39`, `a = 10`: an accepted signature costs 585 Keccak-f permutations. -/
theorem keccak256_l191_h22_pruned_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 585 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h22_pruned_k39

section l191_h24_pruned_k39

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 24, one tree, `k = 39`, `a = 10`: 13,204 bytes. -/
theorem size_l191_h24_pruned_k39 (signature : Signature) : (serializeSignature signature).length = 13204 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 24, one tree, `k = 39`, `a = 10`: an accepted signature costs 587 Keccak-f permutations. -/
theorem keccak256_l191_h24_pruned_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 587 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h24_pruned_k39

section l191_h24_layered_k32

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 32) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 24, layers 10 + 7 + 7, `k = 32`, `a = 9`: 15,204 bytes. -/
theorem size_l191_h24_layered_k32 (signature : Signature) : (serializeSignature signature).length = 15204 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 24, layers 10 + 7 + 7, `k = 32`, `a = 9`: an accepted signature costs 725 Keccak-f permutations. -/
theorem keccak256_l191_h24_layered_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 725 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h24_layered_k32

section l191_h24_layered_k37

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 37) (ha : forsHeight = 9)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 24, layers 10 + 7 + 7, `k = 37`, `a = 9`: 16,404 bytes. -/
theorem size_l191_h24_layered_k37 (signature : Signature) : (serializeSignature signature).length = 16404 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 24, layers 10 + 7 + 7, `k = 37`, `a = 9`: an accepted signature costs 775 Keccak-f permutations. -/
theorem keccak256_l191_h24_layered_k37 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 775 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h24_layered_k37

section l191_h26_pruned_k39

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 26, one tree, `k = 39`, `a = 10`: 13,252 bytes. -/
theorem size_l191_h26_pruned_k39 (signature : Signature) : (serializeSignature signature).length = 13252 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 26, one tree, `k = 39`, `a = 10`: an accepted signature costs 589 Keccak-f permutations. -/
theorem keccak256_l191_h26_pruned_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 589 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h26_pruned_k39

section l191_h28_pruned_k39

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 28, one tree, `k = 39`, `a = 10`: 13,300 bytes. -/
theorem size_l191_h28_pruned_k39 (signature : Signature) : (serializeSignature signature).length = 13300 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 28, one tree, `k = 39`, `a = 10`: an accepted signature costs 591 Keccak-f permutations. -/
theorem keccak256_l191_h28_pruned_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 591 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h28_pruned_k39

section l191_h28_layered_k27

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 27) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 28, layers 10 + 6 + 6 + 6, `k = 27`, `a = 10`: 17,056 bytes. -/
theorem size_l191_h28_layered_k27 (signature : Signature) : (serializeSignature signature).length = 17056 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 28, layers 10 + 6 + 6 + 6, `k = 27`, `a = 10`: an accepted signature costs 829 Keccak-f permutations. -/
theorem keccak256_l191_h28_layered_k27 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 829 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h28_layered_k27

section l191_h28_layered_k31

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 31) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 28, layers 12 + 8 + 8, `k = 31`, `a = 10`: 15,804 bytes. -/
theorem size_l191_h28_layered_k31 (signature : Signature) : (serializeSignature signature).length = 15804 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 28, layers 12 + 8 + 8, `k = 31`, `a = 10`: an accepted signature costs 749 Keccak-f permutations. -/
theorem keccak256_l191_h28_layered_k31 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 749 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h28_layered_k31

section l191_h28_layered_k39

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 39) (ha : forsHeight = 10)
  (hw : winternitzBits = 2) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, height 28, layers 12 + 8 + 8, `k = 39`, `a = 10`: 17,916 bytes. -/
theorem size_l191_h28_layered_k39 (signature : Signature) : (serializeSignature signature).length = 17916 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two24 hn hw, hn]

/-- Verification cost, 191 bits, height 28, layers 12 + 8 + 8, `k = 39`, `a = 10`: an accepted signature costs 839 Keccak-f permutations. -/
theorem keccak256_l191_h28_layered_k39 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 839 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two24 hn hw, numChains_of_two24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_h28_layered_k39

/-! ## 191 bits, the compact parameter set

Hash values of 24 bytes, WOTS+C of 48 chains of length 16 and target sum 432 (`winternitzBits = 4`): the
verifier walks 288 chain steps per key and hashes a one-time leaf of 1,208 bytes. Pruned keys of heights 22,
24, 26, 28 with FORS 23×12 and of height 28 with FORS 27×12 (trees × height); layered keys 12 + 7 + 7 (FORS
21×11, 23×11, 26×11), 10 + 6 + 6 + 6 (FORS 26×11, 32×11). -/

/-- At 24 bytes, four-bit digits name the code of 48 chains. -/
theorem numChains_of_four24 (hn : hashBytes = 24) (hw : winternitzBits = 4) : numChains = 48 := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of 48 chains of length 16 walks 288 chain steps per key. -/
theorem verifierChainSteps_of_four24 (hn : hashBytes = 24) (hw : winternitzBits = 4) :
    Completeness.verifierChainSteps = 288 := by
  have hD : digestBits = 192 := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])

section l191_compact_h22_pruned_k23

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 23) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 22, one tree, `k = 23`, `a = 12`: 8,884 bytes. -/
theorem size_l191_compact_h22_pruned_k23 (signature : Signature) : (serializeSignature signature).length = 8884 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 22, one tree, `k = 23`, `a = 12`: an accepted signature costs 626 Keccak-f permutations. -/
theorem keccak256_l191_compact_h22_pruned_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 626 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h22_pruned_k23

section l191_compact_h24_pruned_k23

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 23) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 24, one tree, `k = 23`, `a = 12`: 8,932 bytes. -/
theorem size_l191_compact_h24_pruned_k23 (signature : Signature) : (serializeSignature signature).length = 8932 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 24, one tree, `k = 23`, `a = 12`: an accepted signature costs 628 Keccak-f permutations. -/
theorem keccak256_l191_compact_h24_pruned_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 628 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h24_pruned_k23

section l191_compact_h26_pruned_k23

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 23) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 26, one tree, `k = 23`, `a = 12`: 8,980 bytes. -/
theorem size_l191_compact_h26_pruned_k23 (signature : Signature) : (serializeSignature signature).length = 8980 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 26, one tree, `k = 23`, `a = 12`: an accepted signature costs 630 Keccak-f permutations. -/
theorem keccak256_l191_compact_h26_pruned_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 630 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h26_pruned_k23

section l191_compact_h26_layered_k21

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 21) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 21`, `a = 11`: 10,164 bytes. -/
theorem size_l191_compact_h26_layered_k21 (signature : Signature) : (serializeSignature signature).length = 10164 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 21`, `a = 11`: an accepted signature costs 1,179 Keccak-f permutations. -/
theorem keccak256_l191_compact_h26_layered_k21 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1179 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h26_layered_k21

section l191_compact_h26_layered_k23

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 23) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 23`, `a = 11`: 10,740 bytes. -/
theorem size_l191_compact_h26_layered_k23 (signature : Signature) : (serializeSignature signature).length = 10740 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 23`, `a = 11`: an accepted signature costs 1,203 Keccak-f permutations. -/
theorem keccak256_l191_compact_h26_layered_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1203 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h26_layered_k23

section l191_compact_h26_layered_k26

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 26) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 26`, `a = 11`: 11,604 bytes. -/
theorem size_l191_compact_h26_layered_k26 (signature : Signature) : (serializeSignature signature).length = 11604 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 26, layers 12 + 7 + 7, `k = 26`, `a = 11`: an accepted signature costs 1,240 Keccak-f permutations. -/
theorem keccak256_l191_compact_h26_layered_k26 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1240 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h26_layered_k26

section l191_compact_h28_pruned_k23

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 23) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 28, one tree, `k = 23`, `a = 12`: 9,028 bytes. -/
theorem size_l191_compact_h28_pruned_k23 (signature : Signature) : (serializeSignature signature).length = 9028 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 28, one tree, `k = 23`, `a = 12`: an accepted signature costs 632 Keccak-f permutations. -/
theorem keccak256_l191_compact_h28_pruned_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 632 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h28_pruned_k23

section l191_compact_h28_pruned_k27

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 27) (ha : forsHeight = 12)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 28, one tree, `k = 27`, `a = 12`: 10,276 bytes. -/
theorem size_l191_compact_h28_pruned_k27 (signature : Signature) : (serializeSignature signature).length = 10276 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 28, one tree, `k = 27`, `a = 12`: an accepted signature costs 685 Keccak-f permutations. -/
theorem keccak256_l191_compact_h28_pruned_k27 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 685 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h28_pruned_k27

section l191_compact_h28_layered_k26

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 26) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 26`, `a = 11`: 12,808 bytes. -/
theorem size_l191_compact_h28_layered_k26 (signature : Signature) : (serializeSignature signature).length = 12808 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 26`, `a = 11`: an accepted signature costs 1,540 Keccak-f permutations. -/
theorem keccak256_l191_compact_h28_layered_k26 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1540 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h28_layered_k26

section l191_compact_h28_layered_k32

variable (hH : totalHeight = 28) (hd : numLayers = 4) (hk : forsTrees = 32) (ha : forsHeight = 11)
  (hw : winternitzBits = 4) (hn : hashBytes = 24)
include hH hd hk ha hw hn

/-- Signature size, 191 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 32`, `a = 11`: 14,536 bytes. -/
theorem size_l191_compact_h28_layered_k32 (signature : Signature) : (serializeSignature signature).length = 14536 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_four24 hn hw, hn]

/-- Verification cost, 191 bits, compact, height 28, layers 10 + 6 + 6 + 6, `k = 32`, `a = 11`: an accepted signature costs 1,613 Keccak-f permutations. -/
theorem keccak256_l191_compact_h28_layered_k32 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = 1613 := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_four24 hn hw, numChains_of_four24 hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end l191_compact_h28_layered_k32

end FORS.Configurations
