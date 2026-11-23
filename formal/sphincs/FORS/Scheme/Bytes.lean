import FORS.Scheme.Lemmas

/-! Byte encoding and domain separation; adapted from leanVM b7a107256. -/
namespace FORS

variable [Params]
theorem bytesLE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesLE n x = bytesLE n y) :
    x = y := by
  have hfun := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < n := by omega
  have hbyte := congrFun hfun ⟨i / 8, hj⟩
  have hbits : (x.extractLsb' (8 * (i / 8)) 8) = (y.extractLsb' (8 * (i / 8)) 8) := by
    simpa using congrArg UInt8.toBitVec hbyte
  have hlsb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbits
  simp only [BitVec.getLsbD_extractLsb'] at hlsb
  have hmod : i % 8 < 8 := by omega
  have hsum : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hmod, hsum] using hlsb

theorem bytesLE_length (n : Nat) (x : BitVec (8 * n)) : (bytesLE n x).length = n := by
  simp [bytesLE]

/-- A bit vector determines the natural it encodes, below the wrap. -/
theorem ofNat_inj_of_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have htoNat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htoNat

theorem bytesBE_injective {n : Nat} {x y : BitVec (8 * n)} (h : bytesBE n x = bytesBE n y) :
    x = y :=
  bytesLE_injective (List.reverse_injective h)

theorem bytesBE_length (n : Nat) (x : BitVec (8 * n)) : (bytesBE n x).length = n := by
  simp [bytesBE, bytesLE_length]

/-- The 32 address bytes determine the layer, the tree, the type and the three words. -/
theorem fieldBytes_injective {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) : t1 = t2 := by
  obtain ⟨layer1, tree1, type1, keypair1, word21, word31⟩ := t1
  obtain ⟨layer2, tree2, type2, keypair2, word22, word32⟩ := t2
  simp only [fieldBytes] at h
  obtain ⟨h, hword3⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hword2⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hkeypair⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, htype⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨hlayer, htree⟩ := List.append_inj' h (by simp [bytesBE_length])
  simp only [bytesBE_injective hlayer, bytesBE_injective htree, bytesBE_injective htype,
    bytesBE_injective hkeypair, bytesBE_injective hword2, bytesBE_injective hword3]

theorem fieldBytes_length (fields : TweakFields) : (fieldBytes fields).length = 32 := by
  simp [fieldBytes, bytesBE_length]

end FORS
