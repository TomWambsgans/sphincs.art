import FORS.Scheme.VerificationCost

/-! **The FORS configurations: sizes and verification costs.** A configuration is a height `h`
(20, 22, 24, 26, 28), a shape (pruned: one tree of height `h`, of which key generation builds a kept
subtree; layered: a hypertree of three layers, a top layer of 10
over two equal layers of 7 to 9, at heights 24 to 28), FORS of `k` trees of height `a` (24 trees of height 10, but 19 and
23 trees of height 9 for the layered keys of the lifetimes `2^24` and `2^26`, both at height 24) and a hash
(Keccak-256, BLAKE2s, SHA-256). The size of a signature and the compressions of an accepted
verification depend only on the height, the number of layers and FORS (`Layout.signature_size`,
`Cost.verification_compressions`) and on the WOTS+C code, here the one of 64 chains of length 4
(`winternitzBits = 2`): the theorems below hold for every `Params` of the configuration, whatever its
kept subtree and signature limit. The figures are those of `scripts/scheme.py`. -/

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

/-- Two-bit digits name the code of 64 chains. -/
theorem numChains_of_two (hw : winternitzBits = 2) : numChains = 64 := by
  rcases Params.code with ⟨-, hv, -⟩ | ⟨hw', -, -⟩
  · exact hv
  · omega

/-- The verifier of the code of 64 chains of length 4 walks 64 chain steps per key. -/
theorem verifierChainSteps_of_two (hw : winternitzBits = 2) : Completeness.verifierChainSteps = 64 := by
  rcases Params.code_cases with ⟨-, hc, hv, hT⟩ | ⟨hw', -, -, -⟩
  · rw [Completeness.verifierChainSteps, hc, hv, hT]
  · omega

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

section h20_pruned_k24

variable (hH : totalHeight = 20) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 20, one tree, `k = 24`: 5,588 bytes. -/
theorem size_h20_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5588 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 20, one tree, `k = 24`: an accepted signature costs 363 Keccak-f permutations. -/
theorem keccak256_h20_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 363 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 20, one tree, `k = 24`: an accepted signature costs 377 compressions. -/
theorem blake2s_h20_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 377 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 20, one tree, `k = 24`: an accepted signature costs 377 compressions. -/
theorem sha256_h20_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 377 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h20_pruned_k24

section h22_pruned_k24

variable (hH : totalHeight = 22) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 22, one tree, `k = 24`: 5,620 bytes. -/
theorem size_h22_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5620 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 22, one tree, `k = 24`: an accepted signature costs 365 Keccak-f permutations. -/
theorem keccak256_h22_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 365 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 22, one tree, `k = 24`: an accepted signature costs 379 compressions. -/
theorem blake2s_h22_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 379 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 22, one tree, `k = 24`: an accepted signature costs 379 compressions. -/
theorem sha256_h22_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 379 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h22_pruned_k24

section h24_pruned_k24

variable (hH : totalHeight = 24) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 24, one tree, `k = 24`: 5,652 bytes. -/
theorem size_h24_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5652 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 24, one tree, `k = 24`: an accepted signature costs 367 Keccak-f permutations. -/
theorem keccak256_h24_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 367 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 24, one tree, `k = 24`: an accepted signature costs 381 compressions. -/
theorem blake2s_h24_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 381 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 24, one tree, `k = 24`: an accepted signature costs 381 compressions. -/
theorem sha256_h24_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 381 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h24_pruned_k24

section h24_layered_k19

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 19) (ha : forsHeight = 9)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: 6,524 bytes. -/
theorem size_h24_layered_k19 (signature : Signature) : (serializeSignature signature).length = 6524 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: an accepted signature costs 437 Keccak-f permutations. -/
theorem keccak256_h24_layered_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 437 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: an accepted signature costs 469 compressions. -/
theorem blake2s_h24_layered_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 469 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 24, layers 10 + 7 + 7, `k = 19`, `a = 9`: an accepted signature costs 469 compressions. -/
theorem sha256_h24_layered_k19 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 469 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h24_layered_k19

section h24_layered_k23

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 23) (ha : forsHeight = 9)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: 7,164 bytes. -/
theorem size_h24_layered_k23 (signature : Signature) : (serializeSignature signature).length = 7164 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: an accepted signature costs 478 Keccak-f permutations. -/
theorem keccak256_h24_layered_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 478 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: an accepted signature costs 510 compressions. -/
theorem blake2s_h24_layered_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 510 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 24, layers 10 + 7 + 7, `k = 23`, `a = 9`: an accepted signature costs 510 compressions. -/
theorem sha256_h24_layered_k23 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 510 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h24_layered_k23

section h24_layered_k24

variable (hH : totalHeight = 24) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 24, layers 10 + 7 + 7, `k = 24`: 7,708 bytes. -/
theorem size_h24_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7708 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 24, layers 10 + 7 + 7, `k = 24`: an accepted signature costs 513 Keccak-f permutations. -/
theorem keccak256_h24_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 513 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 24, layers 10 + 7 + 7, `k = 24`: an accepted signature costs 545 compressions. -/
theorem blake2s_h24_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 545 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 24, layers 10 + 7 + 7, `k = 24`: an accepted signature costs 545 compressions. -/
theorem sha256_h24_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 545 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h24_layered_k24

section h26_pruned_k24

variable (hH : totalHeight = 26) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 26, one tree, `k = 24`: 5,684 bytes. -/
theorem size_h26_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5684 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 26, one tree, `k = 24`: an accepted signature costs 369 Keccak-f permutations. -/
theorem keccak256_h26_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 369 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 26, one tree, `k = 24`: an accepted signature costs 383 compressions. -/
theorem blake2s_h26_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 383 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 26, one tree, `k = 24`: an accepted signature costs 383 compressions. -/
theorem sha256_h26_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 383 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h26_pruned_k24

section h26_layered_k24

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 26, layers 10 + 8 + 8, `k = 24`: 7,740 bytes. -/
theorem size_h26_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7740 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 26, layers 10 + 8 + 8, `k = 24`: an accepted signature costs 515 Keccak-f permutations. -/
theorem keccak256_h26_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 515 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 26, layers 10 + 8 + 8, `k = 24`: an accepted signature costs 547 compressions. -/
theorem blake2s_h26_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 547 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 26, layers 10 + 8 + 8, `k = 24`: an accepted signature costs 547 compressions. -/
theorem sha256_h26_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 547 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h26_layered_k24

section h28_pruned_k24

variable (hH : totalHeight = 28) (hd : numLayers = 1) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 28, one tree, `k = 24`: 5,716 bytes. -/
theorem size_h28_pruned_k24 (signature : Signature) : (serializeSignature signature).length = 5716 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 28, one tree, `k = 24`: an accepted signature costs 371 Keccak-f permutations. -/
theorem keccak256_h28_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 371 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 28, one tree, `k = 24`: an accepted signature costs 385 compressions. -/
theorem blake2s_h28_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 385 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 28, one tree, `k = 24`: an accepted signature costs 385 compressions. -/
theorem sha256_h28_pruned_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 385 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h28_pruned_k24

section h28_layered_k24

variable (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 24) (ha : forsHeight = 10)
  (hw : winternitzBits = 2)
include hH hd hk ha hw

/-- Signature size, height 28, layers 10 + 9 + 9, `k = 24`: 7,772 bytes. -/
theorem size_h28_layered_k24 (signature : Signature) : (serializeSignature signature).length = 7772 := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_two hw]

/-- Keccak-256, height 28, layers 10 + 9 + 9, `k = 24`: an accepted signature costs 517 Keccak-f permutations. -/
theorem keccak256_h28_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 517 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- BLAKE2s, height 28, layers 10 + 9 + 9, `k = 24`: an accepted signature costs 549 compressions. -/
theorem blake2s_h28_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .blake2s f pk message signature = 549 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

/-- SHA-256, height 28, layers 10 + 9 + 9, `k = 24`: an accepted signature costs 549 compressions. -/
theorem sha256_h28_layered_k24 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .sha256 f pk message signature = 549 := by
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost,
    digestCalls_of 2 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    verifierChainSteps_of_two hw, numChains_of_two hw]
  rfl

end h28_layered_k24

end FORS.Configurations
