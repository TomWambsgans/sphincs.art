import LeanForest.Scheme.Bytes
import LeanForest.Scheme.Encoding
import LeanForest.Scheme.RandomOracle

/-! Injectivity and separation of the candidate's exact byte inputs. These facts keep the
derivation and verification addresses distinct in later random-oracle reductions. -/

namespace LeanForest.Completeness

variable [Params]

/-- Domain separation is independent of the public parameter and payload: the type word is at
bytes 32 to 35 of every input (bytes 16 to 19 of the address). -/
theorem fieldInput_ne_of_tag_ne_across (parameter parameter' : PublicParameter)
    {fields1 fields2 : TweakFields} (htag : fields1.type ≠ fields2.type)
    (payload1 payload2 : HashInput) :
    bytesLE 16 parameter ++ fieldBytes fields1 ++ payload1 ≠
      bytesLE 16 parameter' ++ fieldBytes fields2 ++ payload2 := by
  intro h
  apply htag
  obtain ⟨hprefix, _⟩ := List.append_inj h (by simp [fieldBytes_length, bytesLE_length])
  obtain ⟨_, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  rw [LeanForest.fieldBytes_injective hfields]

end LeanForest.Completeness

namespace LeanForest.Security

variable [Params]

/-- The fixed-width prefix `P || A` determines its fields and parameter, with no restriction on
payload. -/
theorem fieldInput_injective {fields fields' : TweakFields}
    {parameter parameter' : PublicParameter} {payload payload' : HashInput}
    (h : bytesLE 16 parameter ++ fieldBytes fields ++ payload =
      bytesLE 16 parameter' ++ fieldBytes fields' ++ payload') :
    fields = fields' ∧ parameter = parameter' ∧ payload = payload' := by
  obtain ⟨hprefix, hpayload⟩ := List.append_inj h (by simp [fieldBytes_length, bytesLE_length])
  obtain ⟨hparameter, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  exact ⟨fieldBytes_injective hfields, bytesLE_injective hparameter, hpayload⟩

/-- An address in the hypertree determines its layer, its tree and its three words. -/
theorem treeFields_inj {type type' : Nat} {lay lay' : Layer} {tree tree' : TreeIndex}
    {keypair keypair' word2 word2' word3 word3' : Nat}
    (h : treeFields type lay tree keypair word2 word3 = treeFields type' lay' tree' keypair' word2' word3') :
    lay = lay' ∧ tree = tree' ∧ BitVec.ofNat 32 keypair = BitVec.ofNat 32 keypair' ∧
      BitVec.ofNat 32 word2 = BitVec.ofNat 32 word2' ∧ BitVec.ofNat 32 word3 = BitVec.ofNat 32 word3' :=
  ⟨layerAddress_ofNat_injective (congrArg TweakFields.layer h), tree_ofNat_injective (congrArg TweakFields.tree h),
    congrArg TweakFields.keypair h, congrArg TweakFields.word2 h, congrArg TweakFields.word3 h⟩

/-- A forest address determines its instance (`instance_injective`) and its two words. -/
theorem instanceFields_inj {type type' : Nat} {index index' : Index} {word2 word2' word3 word3' : Nat}
    (h : instanceFields type index word2 word3 = instanceFields type' index' word2' word3') :
    index = index' ∧ BitVec.ofNat 32 word2 = BitVec.ofNat 32 word2' ∧
      BitVec.ofNat 32 word3 = BitVec.ofNat 32 word3' :=
  have ⟨_, htree, hkeypair, h2, h3⟩ := treeFields_inj h
  ⟨instance_injective htree (leaf_ofNat_injective hkeypair), h2, h3⟩

theorem tweakableInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} {payload payload' : HashInput}
    (h : tweakableHashInput parameter domain payload =
      tweakableHashInput parameter' domain' payload') :
    hashDomainFields domain = hashDomainFields domain' ∧
      parameter = parameter' ∧ payload = payload' :=
  fieldInput_injective h

/-! ### Forest addresses -/

theorem subSlot_lt (c : Coord) (s : SuperIdx) (j : SubIdx) : subSlot c s j < 256 := by
  have := c.isLt; have := s.isLt; have := j.isLt
  have := Params.forestCoords_le
  simp only [subSlot, topHeight] at *
  omega

theorem childSlot_lt (c : Coord) (s : SuperIdx) (j : SubIdx) (a : ChildIdx) : childSlot c s j a < 2048 := by
  have := subSlot_lt c s j; have := a.isLt
  simp only [childSlot, subHeight] at *
  omega

theorem chainSlot_lt (c : Coord) (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (i : FChain) :
    chainSlot c s j a i < 12288 := by
  have := childSlot_lt c s j a; have := i.isLt
  simp only [chainSlot, childChains] at *
  omega

theorem subSlot_inj {c c' : Coord} {s s' : SuperIdx} {j j' : SubIdx}
    (h : subSlot c s j = subSlot c' s' j') : c = c' ∧ s = s' ∧ j = j' := by
  have := c.isLt; have := s.isLt; have := j.isLt; have := c'.isLt; have := s'.isLt; have := j'.isLt
  have := Params.forestCoords_le
  simp only [subSlot, topHeight] at *
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

theorem childSlot_inj {c c' : Coord} {s s' : SuperIdx} {j j' : SubIdx} {a a' : ChildIdx}
    (h : childSlot c s j a = childSlot c' s' j' a') : subSlot c s j = subSlot c' s' j' ∧ a = a' := by
  have := a.isLt; have := a'.isLt
  have := subSlot_lt c s j; have := subSlot_lt c' s' j'
  simp only [childSlot, subHeight] at *
  refine ⟨?_, Fin.ext ?_⟩ <;> omega

theorem chainSlot_inj {c c' : Coord} {s s' : SuperIdx} {j j' : SubIdx} {a a' : ChildIdx} {i i' : FChain}
    (h : chainSlot c s j a i = chainSlot c' s' j' a' i') : childSlot c s j a = childSlot c' s' j' a' ∧ i = i' := by
  have := i.isLt; have := i'.isLt
  have := childSlot_lt c s j a; have := childSlot_lt c' s' j' a'
  simp only [chainSlot, childChains] at *
  refine ⟨?_, Fin.ext ?_⟩ <;> omega

/-- A chain slot determines the coordinate, super-child, sub-tree, child and chain. -/
theorem chainSlot_injective {c c' : Coord} {s s' : SuperIdx} {j j' : SubIdx} {a a' : ChildIdx}
    {i i' : FChain} (h : chainSlot c s j a i = chainSlot c' s' j' a' i') :
    c = c' ∧ s = s' ∧ j = j' ∧ a = a' ∧ i = i' := by
  obtain ⟨hchild, hi⟩ := chainSlot_inj h
  obtain ⟨hsub, ha⟩ := childSlot_inj hchild
  obtain ⟨hc, hs, hj⟩ := subSlot_inj hsub
  exact ⟨hc, hs, hj, ha, hi⟩

theorem pairSlot_lt (c : Coord) (s : SuperIdx) (j : SubIdx) (a : ChildIdx) (pair : FPair) :
    pairSlot c s j a pair < 12288 := by
  have := childSlot_lt c s j a; have := pair.isLt
  simp only [pairSlot] at *
  omega

/-- A pair slot determines the coordinate, super-child, sub-tree, child and pair of chains. -/
theorem pairSlot_injective {c c' : Coord} {s s' : SuperIdx} {j j' : SubIdx} {a a' : ChildIdx}
    {pair pair' : FPair} (h : pairSlot c s j a pair = pairSlot c' s' j' a' pair') :
    c = c' ∧ s = s' ∧ j = j' ∧ a = a' ∧ pair = pair' := by
  have hsplit : childSlot c s j a = childSlot c' s' j' a' ∧ pair = pair' := by
    have := childSlot_lt c s j a; have := childSlot_lt c' s' j' a'
    simp only [pairSlot] at h
    refine ⟨?_, Fin.ext ?_⟩ <;> omega
  obtain ⟨hsub, ha⟩ := childSlot_inj hsplit.1
  obtain ⟨hc, hs, hj⟩ := subSlot_inj hsub
  exact ⟨hc, hs, hj, ha, hsplit.2⟩

theorem deriveFields_injective : Function.Injective keygenDomainFields := by
  intro left right h
  cases left <;> cases right <;> simp only [keygenDomainFields] at h
  all_goals try { have htype := congrArg TweakFields.type h
                  simp [globalFields, instanceFields, treeFields] at htype; done }
  · rfl
  · rename_i pair _ _ _ pair'
    obtain ⟨rfl, rfl, hleaf, hpair, _⟩ := treeFields_inj h
    have := pair.isLt; have := pair'.isLt
    have := ofNat_inj_of_lt (w := 32) (by omega) (by omega) hpair
    rw [leaf_ofNat_injective hleaf, Fin.ext (show pair.val = pair'.val by omega)]
  · rename_i c s j a pair _ c' s' j' a' pair'
    obtain ⟨rfl, hslot, _⟩ := instanceFields_inj h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pairSlot_injective (ofNat_inj_of_lt
      ((pairSlot_lt c s j a pair).trans_le (by decide)) ((pairSlot_lt c' s' j' a' pair').trans_le (by decide)) hslot)
    rfl
  · rename_i level level'
    have := totalHeight_le_28; have := maxLayerHeight_le; have := level.isLt; have := level'.isLt
    rw [Fin.ext (ofNat_inj_of_lt (by omega) (by omega) (congrArg TweakFields.word2 h))]

/-- No two seed-derivation queries have the same input unless their full arguments agree. -/
theorem keygenInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : KeygenDomain} {seed seed' : MasterSeed}
    (h : keygenHashInput parameter domain seed = keygenHashInput parameter' domain' seed') :
    parameter = parameter' ∧ domain = domain' ∧ seed = seed' := by
  obtain ⟨hfields, hp, hs⟩ := fieldInput_injective h
  exact ⟨hp, deriveFields_injective hfields, bytesLE_injective hs⟩

/-- Every verification-domain type is distinct from every seed-derivation type. -/
theorem derive_tag_ne_hash_tag (derive : KeygenDomain) (hash : HashDomain) :
    (keygenDomainFields derive).type ≠ (hashDomainFields hash).type := by
  cases derive <;> cases hash <;>
    simp [keygenDomainFields, hashDomainFields, globalFields, instanceFields, treeFields]

/-- Seed derivation cannot be confused with any verifier hash input, even across parameters. -/
theorem keygenInput_ne_hashInput (parameter parameter' : PublicParameter)
    (derive : KeygenDomain) (hash : HashDomain) (seed : MasterSeed) (payload : HashInput) :
    keygenHashInput parameter derive seed ≠ tweakableHashInput parameter' hash payload :=
  Completeness.fieldInput_ne_of_tag_ne_across parameter parameter'
    (derive_tag_ne_hash_tag derive hash) _ _

end LeanForest.Security
