import FORS.Scheme.Bytes
import FORS.Scheme.Lemmas

/-! Injectivity and separation of the candidate's exact byte inputs. These facts keep the
derivation and verification addresses distinct in later random-oracle reductions. -/

namespace FORS.Completeness

variable [Params]

/-- Domain separation is independent of the public parameter and payload: the type is bytes 32 to 35
of every input. -/
theorem fieldInput_ne_of_tag_ne_across (parameter parameter' : PublicParameter)
    {fields1 fields2 : TweakFields} (htag : fields1.type ≠ fields2.type)
    (payload1 payload2 : HashInput) :
    bytesLE hashBytes parameter ++ fieldBytes fields1 ++ payload1 ≠
      bytesLE hashBytes parameter' ++ fieldBytes fields2 ++ payload2 := by
  intro h
  apply htag
  obtain ⟨hprefix, _⟩ := List.append_inj h (by simp [fieldBytes_length, bytesLE_length])
  obtain ⟨_, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  rw [FORS.fieldBytes_injective hfields]

end FORS.Completeness

namespace FORS.Security

variable [Params]

/-- The fixed-width prefix `P || ADRS` determines its fields and parameter, with no restriction on
payload. -/
theorem fieldInput_injective {fields fields' : TweakFields}
    {parameter parameter' : PublicParameter} {payload payload' : HashInput}
    (h : bytesLE hashBytes parameter ++ fieldBytes fields ++ payload =
      bytesLE hashBytes parameter' ++ fieldBytes fields' ++ payload') :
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

/-- A FORS address determines its instance (`instance_injective`) and its two words. -/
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

/-! ### FORS addresses -/

theorem child_index_bound {height level index : Nat} (hlevel : level + 1 ≤ height)
    (hindex : index < 2 ^ (height - (level + 1))) :
    2 * index + 1 < 2 ^ (height - level) := by
  have hsub : height - level = height - (level + 1) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

/-- The `word3` of a `FORS_TREE` or `FORS_PRF` address, the tree index `κ 2^(a - z) + j` of a node in
the range of its height `z`, names the tree and the node. -/
theorem forsTreeIndex_ofNat_injective {κ κ' : FTree} {height node node' : Nat}
    (hnode : node < 2 ^ (forsHeight - height)) (hnode' : node' < 2 ^ (forsHeight - height))
    (h : BitVec.ofNat 32 (forsTreeIndex κ height node) = BitVec.ofNat 32 (forsTreeIndex κ' height node')) :
    κ = κ' ∧ node = node' := by
  have hM : 2 ^ (forsHeight - height) ≤ 2 ^ 13 :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Params.forsHeight_le)
  have hlt (κ : FTree) (node : Nat) (hnode : node < 2 ^ (forsHeight - height)) :
      forsTreeIndex κ height node < 2 ^ 32 := by
    have := Nat.mul_le_mul (κ.isLt.trans_le forsTrees_le_96) hM
    rw [Nat.succ_mul] at this
    unfold forsTreeIndex
    omega
  have h := ofNat_inj_of_lt (hlt κ node hnode) (hlt κ' node' hnode') h
  unfold forsTreeIndex at h
  have hpos := Nat.two_pow_pos (forsHeight - height)
  generalize 2 ^ (forsHeight - height) = M at hnode hnode' h hpos
  have hdiv : (κ.val * M + node) / M = (κ'.val * M + node') / M := by rw [h]
  have hmod : (κ.val * M + node) % M = (κ'.val * M + node') % M := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hnode, Nat.zero_add,
    Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hnode', Nat.zero_add] at hdiv
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnode,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnode'] at hmod
  exact ⟨Fin.ext hdiv, hmod⟩

/-- A FORS leaf's address is no FORS node's: their heights, `word2`, differ. -/
theorem forsLeaf_ne_forsNode (index index' : Index) (κ κ' : FTree) (leaf node : FLeaf) (level : FLevel) :
    hashDomainFields (.forsLeaf index κ leaf) ≠ hashDomainFields (.forsNode index' κ' level node) := by
  intro h
  have := level.isLt; have := Params.forsHeight_le
  have := ofNat_inj_of_lt (w := 32) (a := 0) (b := level.val + 1) (by decide) (by omega)
    (congrArg TweakFields.word2 h)
  omega

theorem deriveFields_injective : Function.Injective keygenDomainFields := by
  intro left right h
  cases left <;> cases right <;> simp only [keygenDomainFields] at h
  all_goals try
    have htype := congrArg TweakFields.type h
    simp [globalFields, instanceFields, treeFields] at htype
    done
  · rename_i lay tree leaf pair lay' tree' leaf' pair'
    obtain ⟨rfl, rfl, hleaf, hpair, -⟩ := treeFields_inj h
    have := pair.isLt; have := pair'.isLt; have := numChains_le
    have hs := secretsPerHash_pos
    have hdiv : numChains / secretsPerHash ≤ numChains := Nat.div_le_self _ _
    have hlt : ∀ t, t < numChains / secretsPerHash → secretsPerHash * t < 2 ^ 32 := fun t ht => by
      have := Nat.mul_le_mul (secretsPerHash_le) (Nat.le_of_lt ht)
      omega
    have := ofNat_inj_of_lt (w := 32) (hlt _ pair.isLt) (hlt _ pair'.isLt) hpair
    cases leaf_ofNat_injective hleaf
    cases Fin.ext (Nat.eq_of_mul_eq_mul_left hs this); rfl
  · rename_i index κ pair index' κ' pair'
    obtain ⟨rfl, -, hword3⟩ := instanceFields_inj h
    have hs := secretsPerHash_pos
    have hlt : ∀ t, t < 2 ^ forsHeight / secretsPerHash → secretsPerHash * t < 2 ^ forsHeight :=
      fun t ht => by
        have := Nat.mul_lt_mul_of_pos_left ht hs
        rwa [← forsLeaves_groups] at this
    obtain ⟨rfl, hpair⟩ := forsTreeIndex_ofNat_injective (height := 0)
      (by simp only [Nat.sub_zero]; exact hlt _ pair.isLt)
      (by simp only [Nat.sub_zero]; exact hlt _ pair'.isLt) hword3
    cases Fin.ext (Nat.eq_of_mul_eq_mul_left hs hpair); rfl
  · rename_i level level'
    have hlevel := congrArg TweakFields.word2 h
    have := totalHeight_le_28; have := maxLayerHeight_le
    cases Fin.ext (ofNat_inj_of_lt (level.isLt.trans_le (by omega)) (level'.isLt.trans_le (by omega)) hlevel)
    rfl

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

/-! ### The inputs without an address, told apart by their length -/

theorem tweakableHashInput_length' (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : (tweakableHashInput parameter domain payload).length = hashBytes + 32 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, bytesLE_length]

theorem keygenHashInput_length' (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : (keygenHashInput parameter domain seed).length = hashBytes + 64 := by
  simp only [keygenHashInput, List.length_append, fieldBytes_length, bytesLE_length]

theorem seedHashInput_length (seed : MasterSeed) (domain : UInt8) :
    (seedHashInput seed domain).length = 44 := by
  simp [seedHashInput, seedTag, bytesLE_length]

theorem randomizerHashInput_length (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    (randomizerHashInput prf parameter message).length = hashBytes + 77 := by
  simp only [randomizerHashInput, framedMessage, seedTag, List.length_append, bytesLE_length,
    List.length_cons, List.length_nil]
  omega

theorem messageDigestInput_length' (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    (messageDigestInput parameter root message randomness call).length = 3 * hashBytes + 36 := by
  simp only [messageDigestInput, List.length_append, bytesLE_length, bytesBE_length]
  omega

/-- The two key derivations name their seed and their domain byte. -/
theorem seedHashInput_injective {seed seed' : MasterSeed} {domain domain' : UInt8}
    (h : seedHashInput seed domain = seedHashInput seed' domain') : seed = seed' ∧ domain = domain' := by
  unfold seedHashInput at h
  obtain ⟨h, hd⟩ := List.append_inj' h rfl
  obtain ⟨-, hs⟩ := List.append_inj' h (by simp [bytesLE_length])
  exact ⟨bytesLE_injective hs, by simpa using hd⟩

/-- A randomizer input names `SK.prf`, the parameter and the message. -/
theorem randomizerHashInput_injective {prf prf' : HashOutput} {parameter parameter' : PublicParameter}
    {message message' : Message}
    (h : randomizerHashInput prf parameter message = randomizerHashInput prf' parameter' message') :
    prf = prf' ∧ parameter = parameter' ∧ message = message' := by
  unfold randomizerHashInput at h
  obtain ⟨h, hf⟩ := List.append_inj h (by simp [bytesLE_length])
  obtain ⟨hk, hp⟩ := List.append_inj h (by simp [bytesLE_length])
  unfold framedMessage at hf
  obtain ⟨-, hm⟩ := List.append_inj' hf (by simp [bytesLE_length])
  exact ⟨bytesLE_injective hk, bytesLE_injective hp, bytesLE_injective hm⟩

/-- A digest call's input names the key, the message, the call and the randomizer. -/
theorem messageDigestInput_injective {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} {randomness randomness' : Randomness} {call call' : DigestCall}
    (h : messageDigestInput parameter root message randomness call =
      messageDigestInput parameter' root' message' randomness' call') :
    parameter = parameter' ∧ root = root' ∧ message = message' ∧ randomness = randomness' ∧
      call = call' := by
  unfold messageDigestInput at h
  obtain ⟨h, hr⟩ := List.append_inj' h (by simp [bytesLE_length])
  obtain ⟨h, hc⟩ := List.append_inj' h (by simp [bytesBE_length])
  obtain ⟨h, hm⟩ := List.append_inj' h (by simp [bytesLE_length])
  obtain ⟨hp, hroot⟩ := List.append_inj' h (by simp [bytesLE_length])
  refine ⟨bytesLE_injective hp, bytesLE_injective hroot, bytesLE_injective hm, bytesLE_injective hr, ?_⟩
  have hcall := bytesBE_injective hc
  have hlt : ∀ c : DigestCall, c.val < 2 ^ 32 := fun c => by
    have := c.isLt
    have : digestCalls ≤ 6 := by
      have := forsTrees_le_96; have := Params.forsHeight_le; have := totalHeight_le_28
      have := Concrete.bottomHeight_le
      unfold digestCalls digestBytes forsMessageBytes treeIndexBytes leafIndexBytes
      have : forsTrees * forsHeight ≤ 96 * 13 := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  exact Fin.ext (ofNat_inj_of_lt (hlt call) (hlt call') hcall)

/-- A digest call (`3 n + 36` bytes) is no tweakable input whose payload is not `2 n + 4` bytes (the
verifier's payloads are `n`, `n + 4`, `2 n`, `n k` and `n v` bytes: 36 is none of them at 16 bytes,
nor 44 at 20 bytes, nor 52 at 24 bytes). -/
theorem messageDigestInput_ne_tweakable (parameter parameter' : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (call : DigestCall) (domain : HashDomain)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 4) :
    messageDigestInput parameter root message randomness call ≠
      tweakableHashInput parameter' domain payload := by
  intro h
  have := congrArg List.length h
  rw [messageDigestInput_length', tweakableHashInput_length'] at this
  omega

/-- A whole number of `n`-byte values is never the `2 n + 4` bytes after the prefix of a digest call
(`n` does not divide 4). -/
theorem hashBytes_mul_ne (count : Nat) : hashBytes * count ≠ 2 * hashBytes + 4 := by
  rcases Params.hashBytes_cases with h | h | h <;> rw [h] <;> omega

/-- A payload of one or two values is no longer than the `v ≥ 32` chain ends of a one-time leaf. -/
theorem two_hashBytes_le : 2 * hashBytes ≤ hashBytes * numChains := by
  have := Nat.mul_le_mul_left hashBytes numChains_ge
  omega

theorem hashBytes_le_mul : hashBytes ≤ hashBytes * numChains := by
  have := two_hashBytes_le
  omega

theorem messageDigestInput_ne_keygen (parameter parameter' : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (call : DigestCall) (domain : KeygenDomain)
    (seed : MasterSeed) :
    messageDigestInput parameter root message randomness call ≠ keygenHashInput parameter' domain seed := by
  intro h
  have := congrArg List.length h
  rw [messageDigestInput_length', keygenHashInput_length'] at this
  rcases Params.hashBytes_cases with h | h | h <;> omega

end FORS.Security
