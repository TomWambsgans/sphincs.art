import FORS.Scheme.Bytes
import FORS.Scheme.Lemmas

/-! The signature's byte layout: the randomizer, then per FORS tree the secret and the `a` auth
nodes, then per layer from the bottom up the WOTS+C counter (big-endian), chain values and
authentication path: leanVM's `LeanSphincsSignature::to_bytes`. -/

namespace FORS

variable [Params]

/-- One tree's opening: the secret, then the path. -/
def serializeTree (opening : TreeOpening) : List UInt8 :=
  bytesLE hashBytes opening.secret ++ (List.ofFn opening.path).flatMap (bytesLE hashBytes)

/-- One layer: the counter (big-endian), the `v` chain values, the path. -/
def serializeLayer {lay : Layer} (part : LayerSignature lay) : List UInt8 :=
  bytesBE 4 part.counter ++ (List.ofFn part.chainValues).flatMap (bytesLE hashBytes) ++
    (List.ofFn part.path).flatMap (bytesLE hashBytes)

def serializeSignature (signature : Signature) : List UInt8 :=
  bytesLE hashBytes signature.randomness ++
  (List.ofFn fun κ : FTree => serializeTree (signature.fors κ)).flatten ++
  (List.ofFn fun k : Fin numLayers => serializeLayer (signature.layers (layerUp k.val))).flatten

theorem digest_vector_length {n : Nat} (values : Fin n → Digest) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = n * hashBytes := by
  simp [List.length_flatMap, bytesLE_length]
  exact Or.inl List.length_ofFn

theorem serializeTree_length (opening : TreeOpening) :
    (serializeTree opening).length = hashBytes * (forsHeight + 1) := by
  simp only [serializeTree, List.length_append, bytesLE_length, digest_vector_length]
  ring

theorem serializeLayer_length {lay : Layer} (part : LayerSignature lay) :
    (serializeLayer part).length = 4 + hashBytes * numChains + hashBytes * layerHeight lay := by
  simp only [serializeLayer, List.length_append, bytesBE_length, digest_vector_length]
  ring

/-- The layer heights add up to the height. -/
theorem sum_layerHeight : ∑ lay : Layer, layerHeight lay = totalHeight := by
  have h1 := Params.lower_le
  have h2 := Params.numLayers_pos
  have hmax : lowerHeight ≤ maxLayerHeight := by
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hsplit : ∀ lay : Layer, layerHeight lay =
      lowerHeight + (if lay = topLayer then maxLayerHeight - lowerHeight else 0) := by
    intro lay
    unfold layerHeight
    by_cases h : lay.val = 0
    · have hl : lay = topLayer := Fin.ext h
      rw [if_pos h, if_pos hl]
      omega
    · have hl : lay ≠ topLayer := fun e => h (congrArg Fin.val e)
      rw [if_neg h, if_neg hl, Nat.add_zero]
  rw [Finset.sum_congr rfl fun lay _ => hsplit lay, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  unfold maxLayerHeight at hmax ⊢
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [Nat.mul_comm numLayers lowerHeight]
  omega

/-- The layers listed from the bottom up are every layer once. -/
theorem layerUp_bijective : Function.Bijective fun k : Fin numLayers => layerUp k.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, rfl⟩
  have h := congrArg Fin.val h
  simp only [layerUp] at h
  have := a.isLt; have := b.isLt
  exact Fin.ext (by omega)

/-- **Serialized size.** Every signature, malformed or not, serializes to
`n + n k (a + 1) + (4 + n v) d + n h` bytes, `n = hashBytes`: at 16 bytes, `1028 d` for the layers
of 64 chains, `516 d` for the compact code. -/
theorem signature_size (signature : Signature) :
    (serializeSignature signature).length =
      hashBytes + hashBytes * forsTrees * (forsHeight + 1) + (4 + hashBytes * numChains) * numLayers +
        hashBytes * totalHeight := by
  simp only [serializeSignature, List.length_append, bytesLE_length, List.length_flatten,
    List.map_ofFn, Function.comp_def, serializeTree_length, serializeLayer_length, List.sum_ofFn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum,
    Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  ring

end FORS
