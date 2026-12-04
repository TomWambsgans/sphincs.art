import FORS.SeedGame.Tree
import FORS.SeedGame.Resample
import FORS.Reduction.EagerOracle

/-!
# Proof of seed: two independent keys rarely share a root

Under a uniform table `T` of short inputs and one public parameter `P`, two independent uniform
tables of secrets `v` and `w` give the same root of the top layer with probability at most
`(h_top + 2^w + 1) / 2^D` (`probEvent_root_collision`), `2^w` the length of a chain.

The argument follows one path of the tree. Two equal values at a node either come from two
different inputs at that node's address, which collide in their first `n` bytes (`2^-D`: the two inputs are
read from the table off that address, `Resample.probEvent_fresh_pair`), or from equal inputs, hence
equal children. A pruned key stops at the root, whose sibling is a surrogate (one secret each); a
full or layered key goes down to a leaf, then down one chain to its two starts.

In the comments of this file `n` is `hashBytes`, the bytes of a hash value (16, 20 or 24), and `D = 8 n` is
`digestBits`, its bits. -/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame.Collision

variable [Params]

open Concrete Completeness Tree Resample Security Eager Short

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-! ### The derivations as a finite type -/

/-- The seed derivations and the material's derivations are in bijection. -/
def domainEquiv : KeygenDomain ≃ SeedModel.Derivation where
  toFun := SeedModel.derivationOf
  invFun := SeedModel.derivationDomain
  left_inv := SeedModel.derivationDomain_derivationOf
  right_inv := SeedModel.derivationOf_derivationDomain

noncomputable instance : Fintype KeygenDomain := Fintype.ofEquiv _ domainEquiv.symm

/-- Full hash outputs, one per seed derivation: a chain start is the half of its parity of the output
of its pair of chains, a surrogate the first half of its output. -/
abbrev Outputs := KeygenDomain → HashOutput

noncomputable instance : SampleableType Outputs := SampleableType.ofFintype _

/-- The secrets of a table of outputs: the outputs themselves. -/
def secretsOfOutputs (outputs : Outputs) : Secrets := outputs

/-- The answers of a uniform table of short inputs. -/
noncomputable def answersOf (table : Eager.Table) : QueryImpl HashSpec Id := extend ∅ table

theorem answersOf_short (table : Eager.Table) {input : HashInput} (h : IsShort input) :
    answersOf table input = table ⟨input, h⟩ := by
  simp [answersOf, extend, h]

theorem answersOf_long (table : Eager.Table) {input : HashInput} (h : ¬IsShort input) :
    answersOf table input = 0 := by
  simp [answersOf, extend, h]
  rfl

/-- The sample: two independent tables of outputs, then the table of short inputs. -/
noncomputable def sample : ProbComp (Eager.Table × Outputs × Outputs) := do
  let v ← ($ᵗ Outputs : ProbComp Outputs)
  let w ← ($ᵗ Outputs : ProbComp Outputs)
  let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
  pure (table, v, w)

/-! ### Reading the table off one address -/

/-- A short input at the address of `domain` under `P`. -/
def AtDomain (parameter : PublicParameter) (domain : HashDomain) (input : ShortIn) : Prop :=
  ∃ payload, input.val = tweakableHashInput parameter domain payload

/-- `g` and `g'` agree on every tweakable input under `P` at an address other than `fields`. -/
def AgreeOff (parameter : PublicParameter) (fields : TweakFields) (g g' : QueryImpl HashSpec Id) :
    Prop :=
  ∀ domain payload, hashDomainFields domain ≠ fields →
    g (tweakableHashInput parameter domain payload) = g' (tweakableHashInput parameter domain payload)

theorem agreeOff_of_tables (parameter : PublicParameter) (domain : HashDomain)
    (table table' : Eager.Table)
    (h : ∀ input, ¬AtDomain parameter domain input → table input = table' input) :
    AgreeOff parameter (hashDomainFields domain) (answersOf table) (answersOf table') := by
  intro domain' payload hne
  by_cases hshort : IsShort (tweakableHashInput parameter domain' payload)
  · rw [answersOf_short _ hshort, answersOf_short _ hshort]
    apply h
    rintro ⟨payload', heq⟩
    exact hne (tweakableInput_injective heq).1
  · rw [answersOf_long _ hshort, answersOf_long _ hshort]

theorem th_eq_split {g : QueryImpl HashSpec Id} {parameter : PublicParameter} {domain : HashDomain}
    {payload payload' : HashInput}
    (h : th g parameter domain payload = th g parameter domain payload') :
    (tweakableHashInput parameter domain payload ≠ tweakableHashInput parameter domain payload' ∧
      truncateHash (g (tweakableHashInput parameter domain payload)) =
        truncateHash (g (tweakableHashInput parameter domain payload'))) ∨ payload = payload' := by
  by_cases heq : tweakableHashInput parameter domain payload =
      tweakableHashInput parameter domain payload'
  · exact Or.inr (tweakableInput_injective heq).2.2
  · exact Or.inl ⟨heq, h⟩

/-- Two inputs at the address of `domain`, each built from the table off that address and from
the two tables of outputs, collide in their first `n` bytes, while different, with probability at most
`2^-D`. -/
theorem probEvent_fresh (parameter : PublicParameter) (domain : HashDomain)
    (left right : Eager.Table → Outputs → Outputs → HashInput)
    (hleft : ∀ table v w, (left table v w).length ≤ hashBytes * numChains)
    (hright : ∀ table v w, (right table v w).length ≤ hashBytes * numChains)
    (hleftDep : ∀ v w table table', (∀ input, ¬AtDomain parameter domain input →
      table input = table' input) → left table v w = left table' v w)
    (hrightDep : ∀ v w table table', (∀ input, ¬AtDomain parameter domain input →
      table input = table' input) → right table v w = right table' v w) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        tweakableHashInput parameter domain (left x.1 x.2.1 x.2.2) ≠
          tweakableHashInput parameter domain (right x.1 x.2.1 x.2.2) ∧
        truncateHash (answersOf x.1 (tweakableHashInput parameter domain (left x.1 x.2.1 x.2.2))) =
          truncateHash (answersOf x.1
            (tweakableHashInput parameter domain (right x.1 x.2.1 x.2.2))) | sample] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have hshort : ∀ payload : HashInput, payload.length ≤ hashBytes * numChains →
      IsShort (tweakableHashInput parameter domain payload) := by
    intro payload hlen
    simp only [IsShort, bound, tweakableHashInput_length]
    omega
  unfold sample
  refine probEvent_bind_le _ _ _ _ fun v => probEvent_bind_le _ _ _ _ fun w => ?_
  rw [show (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
      (fun table => (table, v, w)) <$> ($ᵗ Eager.Table : ProbComp Eager.Table) by
    rw [bind_pure_comp], probEvent_map]
  let X : Eager.Table → ShortIn := fun table =>
    ⟨tweakableHashInput parameter domain (left table v w), hshort _ (hleft table v w)⟩
  let Y : Eager.Table → ShortIn := fun table =>
    ⟨tweakableHashInput parameter domain (right table v w), hshort _ (hright table v w)⟩
  refine le_trans (probEvent_mono fun table _ hevent => ?_)
    (probEvent_fresh_pair (D := ShortIn) (AtDomain parameter domain) X Y
      (fun table => ⟨_, rfl⟩) (fun table => ⟨_, rfl⟩)
      (fun table table' h => Subtype.ext (by
        simp only [X]
        rw [hleftDep v w table table' h]))
      (fun table table' h => Subtype.ext (by
        simp only [Y]
        rw [hrightDep v w table table' h])))
  simp only [Function.comp_apply] at hevent
  refine ⟨fun heq => hevent.1 (congrArg Subtype.val heq), ?_⟩
  have h := hevent.2
  rw [answersOf_short _ (hshort _ (hleft table v w)),
    answersOf_short _ (hshort _ (hright table v w))] at h
  exact h

/-- Two independent outputs agree in a part `half` that a uniform output hits with probability
`2^-D` with probability `2^-D`. -/
theorem probEvent_baseWith (half : HashOutput → Digest)
    (hhalf : ∀ c, Pr[fun u : HashOutput => half u = c | ($ᵗ HashOutput : ProbComp HashOutput)] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹) (domain : KeygenDomain) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        half (x.2.1 domain) = half (x.2.2 domain) | sample] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  unfold sample
  refine probEvent_bind_le _ _ _ _ fun v => ?_
  rw [probEvent_bind_eq_tsum]
  have hinner : ∀ w : Outputs,
      Pr[fun x : Eager.Table × Outputs × Outputs =>
          half (x.2.1 domain) = half (x.2.2 domain) |
        ($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          (pure (table, v, w) : ProbComp _)] =
        if half (v domain) = half (w domain) then 1 else 0 := by
    intro w
    rw [show (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
        (pure (table, v, w) : ProbComp (Eager.Table × Outputs × Outputs))) =
        (fun table => (table, v, w)) <$> ($ᵗ Eager.Table : ProbComp Eager.Table) by
      rw [bind_pure_comp], probEvent_map]
    split
    · rename_i h
      rw [probEvent_eq_one_iff]
      exact ⟨by simp, fun _ _ => h⟩
    · rename_i h
      rw [probEvent_eq_zero_iff]
      exact fun _ _ => h
  simp only [hinner]
  have hpoint := probEvent_point (D := KeygenDomain) (R := HashOutput) domain
    (fun u => half u = half (v domain))
  rw [hhalf] at hpoint
  rw [← hpoint, probEvent_eq_tsum_ite]
  refine le_of_eq (tsum_congr fun w => ?_)
  by_cases h : half (v domain) = half (w domain)
  · simp [h]
  · have h' : ¬half (w domain) = half (v domain) := fun h'' => h h''.symm
    simp [h, h']

/-- Two independent outputs agree in their first `n` bytes with probability `2^-D`. -/
theorem probEvent_base (domain : KeygenDomain) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        truncateHash (x.2.1 domain) = truncateHash (x.2.2 domain) | sample] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ :=
  probEvent_baseWith truncateHash probEvent_truncate_eq domain

/-- Two independent outputs agree in the half that starts chain `n` with probability `2^-D`. -/
theorem probEvent_baseHalf (n : Nat) (domain : KeygenDomain) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        hashHalf n (x.2.1 domain) = hashHalf n (x.2.2 domain) | sample] ≤
      (2 ^ digestBits : ℝ≥0∞)⁻¹ :=
  probEvent_baseWith (hashHalf n) (probEvent_hashHalf_eq n) domain

theorem nodePayload_inj {a b a' b' : Digest} (h : nodePayload a b = nodePayload a' b') :
    a = a' ∧ b = b' := by
  unfold nodePayload at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [bytesLE_length])
  exact ⟨bytesLE_injective h1, bytesLE_injective h2⟩

theorem leafPayload_head {e e' : ChainIndex → Digest} (h : leafPayload e = leafPayload e') :
    e ⟨0, numChains_pos⟩ = e' ⟨0, numChains_pos⟩ :=
  congrFun (flatMap_ofFn_injective (bytesLE hashBytes) hashBytes (bytesLE_length hashBytes)
    (fun _ _ => bytesLE_injective) h) _

/-! ### What a value reads -/

theorem fields_type (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).type = BitVec.ofNat 32 type := rfl

theorem fields_word2 (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).word2 = BitVec.ofNat 32 word2 := rfl

theorem fields_word3 (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) :
    (treeFields type lay tree keypair word2 word3).word3 = BitVec.ofNat 32 word3 := rfl

theorem chain_ne_leaf (lay lay' : Layer) (tree tree' : TreeIndex) (leaf leaf' : LeafIndex)
    (chainIdx : ChainIndex) (step : ChainStep) :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠ hashDomainFields (.leaf lay' tree' leaf') := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem chain_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (step : ChainStep) (level nodeIdx : Nat) :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠
      hashDomainFields (.node lay' tree' level nodeIdx) := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem leaf_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (leaf : LeafIndex)
    (level nodeIdx : Nat) :
    hashDomainFields (.leaf lay tree leaf) ≠ hashDomainFields (.node lay' tree' level nodeIdx) := by
  intro h
  have := congrArg TweakFields.type h
  simp only [hashDomainFields, fields_type] at this
  exact absurd this (by decide)

theorem chain_ne_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (step step' : ChainStep) (h : step ≠ step') :
    hashDomainFields (.chain lay tree leaf chainIdx step) ≠
      hashDomainFields (.chain lay tree leaf chainIdx step') := by
  intro heq
  have := congrArg TweakFields.word3 heq
  simp only [hashDomainFields, fields_word3] at this
  have hs : step.val < chainLength - 1 := step.isLt
  have hs' : step'.val < chainLength - 1 := step'.isLt
  have hlen : chainLength - 1 < 2 ^ 32 := by have := chainLength_le; omega
  exact h (Fin.ext (ofNat_inj_of_lt' (by omega) (by omega) this))

theorem node_ne_node (lay lay' : Layer) (tree tree' : TreeIndex) (level level' nodeIdx nodeIdx' : Nat)
    (hlevel : level ≠ level') (hl : level < 2 ^ 32) (hl' : level' < 2 ^ 32) :
    hashDomainFields (.node lay tree level nodeIdx) ≠
      hashDomainFields (.node lay' tree' level' nodeIdx') := by
  intro heq
  have := congrArg TweakFields.word2 heq
  simp only [hashDomainFields, fields_word2] at this
  exact hlevel (ofNat_inj_of_lt' hl hl' this)

/-- The first `steps` steps of a chain read only its steps below `steps`. -/
theorem chainVal_congr_below {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (steps : Nat)
    (h : ∀ step : ChainStep, step.val < steps → ∀ payload,
      g (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload) =
        g' (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload))
    (value : Digest) :
    chainVal g parameter lay tree leaf chainIdx 0 steps value =
      chainVal g' parameter lay tree leaf chainIdx 0 steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [chainVal, chainVal, ih (fun step hstep => h step (by omega))]
      split
      · rename_i hs
        simp only [th]
        rw [h ⟨0 + steps, hs⟩ (by simp)]
      · rfl

/-- Agreement at every chain step, every leaf and every node of level at most `L`. -/
def AgreeLevel (parameter : PublicParameter) (L : Nat) (g g' : QueryImpl HashSpec Id) : Prop :=
  (∀ lay tree leaf chainIdx step payload,
    g (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload) =
      g' (tweakableHashInput parameter (.chain lay tree leaf chainIdx step) payload)) ∧
  (∀ lay tree leaf payload,
    g (tweakableHashInput parameter (.leaf lay tree leaf) payload) =
      g' (tweakableHashInput parameter (.leaf lay tree leaf) payload)) ∧
  (∀ lay tree level nodeIdx payload, level ≤ L →
    g (tweakableHashInput parameter (.node lay tree level nodeIdx) payload) =
      g' (tweakableHashInput parameter (.node lay tree level nodeIdx) payload))

theorem leafVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter} {L : Nat}
    (h : AgreeLevel parameter L g g') (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (secrets : Secrets) :
    leafVal g parameter lay tree leaf secrets = leafVal g' parameter lay tree leaf secrets := by
  have hc : ∀ chainIdx, chainVal g parameter lay tree leaf chainIdx 0 (chainLength - 1)
      (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))) = chainVal g' parameter lay tree leaf chainIdx 0
        (chainLength - 1) (hashHalf chainIdx.val (secrets (.ots lay tree leaf (chainPair chainIdx)))) :=
    fun chainIdx => chainVal_congr_below lay tree leaf chainIdx _
      (fun step _ payload => h.1 lay tree leaf chainIdx step payload) _
  rw [leafVal, leafVal, funext hc]
  simp only [th, h.2.1]

theorem nodeVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter} {L : Nat}
    (h : AgreeLevel parameter L g g') (lay : Layer) (tree : TreeIndex) (secrets : Secrets)
    (level nodeIdx : Nat) (hlevel : level ≤ L) :
    nodeVal g parameter lay tree secrets level nodeIdx =
      nodeVal g' parameter lay tree secrets level nodeIdx := by
  induction level generalizing nodeIdx with
  | zero => exact leafVal_congr_level h _ _ _ _
  | succ level ih =>
      rw [nodeVal, nodeVal, ih _ (by omega), ih _ (by omega)]
      simp only [th]
      rw [h.2.2 lay tree (level + 1) nodeIdx _ hlevel]

theorem spineVal_congr_level {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    (lay : Layer) (tree : TreeIndex) (secrets : Secrets) (steps : Nat)
    (h : AgreeLevel parameter (keptHeight lay + steps) g g') :
    spineVal g parameter lay tree secrets steps = spineVal g' parameter lay tree secrets steps := by
  induction steps with
  | zero => exact nodeVal_congr_level h _ _ _ _ _ (by omega)
  | succ steps ih =>
      have h' : AgreeLevel parameter (keptHeight lay + steps) g g' :=
        ⟨h.1, h.2.1, fun lay tree level nodeIdx payload hl => h.2.2 lay tree level nodeIdx payload
          (by omega)⟩
      rw [spineVal, spineVal, ih h']
      simp only [th]
      rw [h.2.2 lay tree _ _ _ (by omega), h.2.2 lay tree _ _ _ (by omega)]

theorem agreeLevel_of_off {g g' : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {lay : Layer} {tree : TreeIndex} {L nodeIdx : Nat} (hL : L + 1 < 2 ^ 32)
    (h : AgreeOff parameter (hashDomainFields (.node lay tree (L + 1) nodeIdx)) g g') :
    AgreeLevel parameter L g g' :=
  ⟨fun lay' tree' leaf chainIdx step payload => h _ payload (chain_ne_node _ _ _ _ _ _ _ _ _),
    fun lay' tree' leaf payload => h _ payload (leaf_ne_node _ _ _ _ _ _ _),
    fun lay' tree' level idx payload hl => h _ payload
      (node_ne_node _ _ _ _ _ _ _ _ (by omega) (by omega) hL)⟩

/-! ### The path -/

/-- `ε = 2^-D`. -/
noncomputable abbrev eps : ℝ≥0∞ := (2 ^ digestBits : ℝ≥0∞)⁻¹

theorem union_le (event left right : Eager.Table × Outputs × Outputs → Prop)
    (h : ∀ x, event x → left x ∨ right x) :
    Pr[event | sample] ≤ Pr[left | sample] + Pr[right | sample] :=
  le_trans (probEvent_mono fun x _ hx => h x hx) (probEvent_or_le _ _ _)

theorem probEvent_chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (parameter : PublicParameter) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (hashHalf chainIdx.val (secretsOfOutputs x.2.1 (.ots lay tree leaf (chainPair chainIdx)))) =
          chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (hashHalf chainIdx.val (secretsOfOutputs x.2.2 (.ots lay tree leaf (chainPair chainIdx)))) | sample] ≤
      ((steps + 1 : ℕ) : ℝ≥0∞) * eps := by
  induction steps with
  | zero =>
      simpa [chainVal, secretsOfOutputs] using
        probEvent_baseHalf chainIdx.val (.ots lay tree leaf (chainPair chainIdx))
  | succ steps ih =>
      have hs : steps < chainLength - 1 := by omega
      let step : ChainStep := ⟨steps, hs⟩
      let value : Eager.Table → Outputs → HashInput := fun table v =>
        bytesLE hashBytes (chainVal (answersOf table) parameter lay tree leaf chainIdx 0 steps
          (hashHalf chainIdx.val (secretsOfOutputs v (.ots lay tree leaf (chainPair chainIdx)))))
      have hdep : ∀ (v : Outputs) table table', (∀ input,
          ¬AtDomain parameter (.chain lay tree leaf chainIdx step) input →
            table input = table' input) → value table v = value table' v := by
        intro v table table' h
        have hoff := agreeOff_of_tables parameter _ table table' h
        simp only [value]
        rw [chainVal_congr_below lay tree leaf chainIdx steps (fun step' hstep' payload =>
          hoff _ payload (chain_ne_chain _ _ _ _ _ _ (fun heq => by
            rw [heq] at hstep'; exact absurd hstep' (lt_irrefl _))))]
      refine le_trans (union_le _
        (fun x => tweakableHashInput parameter (.chain lay tree leaf chainIdx step)
            (value x.1 x.2.1) ≠ tweakableHashInput parameter (.chain lay tree leaf chainIdx step)
              (value x.1 x.2.2) ∧
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.chain lay tree leaf chainIdx step) (value x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.chain lay tree leaf chainIdx step) (value x.1 x.2.2))))
        (fun x => chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (hashHalf chainIdx.val (secretsOfOutputs x.2.1 (.ots lay tree leaf (chainPair chainIdx)))) =
          chainVal (answersOf x.1) parameter lay tree leaf chainIdx 0 steps
            (hashHalf chainIdx.val (secretsOfOutputs x.2.2 (.ots lay tree leaf (chainPair chainIdx)))))
        (fun x hx => ?_)) ?_
      · rw [chainVal, chainVal, Nat.zero_add, dif_pos hs, dif_pos hs] at hx
        rcases th_eq_split hx with hfresh | hpayload
        · exact Or.inl hfresh
        · exact Or.inr (bytesLE_injective hpayload)
      · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => value table v)
          (fun table _ w => value table w)
          (fun _ _ _ => by simp only [value, bytesLE_length]; exact hashBytes_le_mul)
          (fun _ _ _ => by simp only [value, bytesLE_length]; exact hashBytes_le_mul)
          (fun v _ table table' h => hdep v table table' h)
          (fun _ w table table' h => hdep w table table' h)) (ih (by omega))) (le_of_eq ?_)
        push_cast
        ring

theorem probEvent_leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (parameter : PublicParameter) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        leafVal (answersOf x.1) parameter lay tree leaf (secretsOfOutputs x.2.1) =
          leafVal (answersOf x.1) parameter lay tree leaf (secretsOfOutputs x.2.2) | sample] ≤
      ((chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  let chainIdx : ChainIndex := ⟨0, numChains_pos⟩
  let ends : Eager.Table → Outputs → ChainIndex → Digest := fun table v c =>
    chainVal (answersOf table) parameter lay tree leaf c 0 (chainLength - 1)
      (hashHalf c.val (secretsOfOutputs v (.ots lay tree leaf (chainPair c))))
  have hdep : ∀ (v : Outputs) table table', (∀ input,
      ¬AtDomain parameter (.leaf lay tree leaf) input → table input = table' input) →
      leafPayload (ends table v) = leafPayload (ends table' v) := by
    intro v table table' h
    have hoff := agreeOff_of_tables parameter _ table table' h
    exact congrArg leafPayload (funext fun c => chainVal_congr_below lay tree leaf c _
      (fun step _ payload => hoff _ payload (chain_ne_leaf _ _ _ _ _ _ _ _)) _)
  refine le_trans (union_le _
    (fun x => tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload (ends x.1 x.2.1)) ≠
        tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload (ends x.1 x.2.2)) ∧
      truncateHash (answersOf x.1 (tweakableHashInput parameter (.leaf lay tree leaf)
        (leafPayload (ends x.1 x.2.1)))) =
      truncateHash (answersOf x.1 (tweakableHashInput parameter (.leaf lay tree leaf)
        (leafPayload (ends x.1 x.2.2)))))
    (fun x => ends x.1 x.2.1 chainIdx = ends x.1 x.2.2 chainIdx) (fun x hx => ?_)) ?_
  · rw [leafVal, leafVal] at hx
    rcases th_eq_split hx with hfresh | hpayload
    · exact Or.inl hfresh
    · exact Or.inr (leafPayload_head hpayload)
  · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => leafPayload (ends table v))
      (fun table _ w => leafPayload (ends table w)) (fun _ _ _ => by rw [leafPayload_length])
      (fun _ _ _ => by rw [leafPayload_length])
      (fun v _ table table' h => hdep v table table' h)
      (fun _ w table table' h => hdep w table table' h))
      (probEvent_chain lay tree leaf chainIdx parameter (chainLength - 1) le_rfl)) (le_of_eq ?_)
    have hlength : chainLength - 1 + 1 = chainLength := by have := two_le_chainLength; omega
    rw [hlength]
    push_cast
    ring

theorem probEvent_node (lay : Layer) (tree : TreeIndex) (parameter : PublicParameter)
    (level : Nat) (hlevel : level < 2 ^ 32) (nodeIdx : Nat) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        nodeVal (answersOf x.1) parameter lay tree (secretsOfOutputs x.2.1) level nodeIdx =
          nodeVal (answersOf x.1) parameter lay tree (secretsOfOutputs x.2.2) level nodeIdx |
        sample] ≤ ((level + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  induction level generalizing nodeIdx with
  | zero => simpa [nodeVal] using probEvent_leaf lay tree (leafOfNat nodeIdx) parameter
  | succ level ih =>
      let child : Eager.Table → Outputs → Nat → Digest := fun table v j =>
        nodeVal (answersOf table) parameter lay tree (secretsOfOutputs v) level j
      let payload : Eager.Table → Outputs → HashInput := fun table v =>
        nodePayload (child table v (2 * nodeIdx)) (child table v (2 * nodeIdx + 1))
      have hdep : ∀ (v : Outputs) table table', (∀ input,
          ¬AtDomain parameter (.node lay tree (level + 1) nodeIdx) input →
            table input = table' input) → payload table v = payload table' v := by
        intro v table table' h
        have hlev := agreeLevel_of_off (L := level) hlevel
          (agreeOff_of_tables parameter _ table table' h)
        simp only [payload, child]
        rw [nodeVal_congr_level hlev _ _ _ _ _ le_rfl, nodeVal_congr_level hlev _ _ _ _ _ le_rfl]
      refine le_trans (union_le _
        (fun x => tweakableHashInput parameter (.node lay tree (level + 1) nodeIdx)
            (payload x.1 x.2.1) ≠ tweakableHashInput parameter (.node lay tree (level + 1) nodeIdx)
              (payload x.1 x.2.2) ∧
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.node lay tree (level + 1) nodeIdx) (payload x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter
            (.node lay tree (level + 1) nodeIdx) (payload x.1 x.2.2))))
        (fun x => child x.1 x.2.1 (2 * nodeIdx) = child x.1 x.2.2 (2 * nodeIdx))
        (fun x hx => ?_)) ?_
      · rw [nodeVal, nodeVal] at hx
        rcases th_eq_split hx with hfresh | hpayload
        · exact Or.inl hfresh
        · exact Or.inr (nodePayload_inj hpayload).1
      · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => payload table v)
          (fun table _ w => payload table w)
          (fun _ _ _ => by simp only [payload, nodePayload_length]; exact two_hashBytes_le)
          (fun _ _ _ => by simp only [payload, nodePayload_length]; exact two_hashBytes_le)
          (fun v _ table table' h => hdep v table table' h)
          (fun _ w table table' h => hdep w table table' h))
          (ih (by omega) (2 * nodeIdx))) (le_of_eq ?_)
        push_cast
        ring

theorem layerHeight_top : layerHeight topLayer = maxLayerHeight := by
  simp [layerHeight, topLayer]

theorem keptHeight_top_le : keptHeight topLayer ≤ maxLayerHeight := by
  have h1 := Params.subtreeHeight_le
  have h2 := Params.below_le
  simp only [keptHeight, topLayer, heightBelow, maxLayerHeight, if_pos, Nat.sub_zero]
  omega

theorem maxLayerHeight_lt : maxLayerHeight < 2 ^ 31 := by
  have := maxLayerHeight_le
  have := totalHeight_le_28
  omega

/-- **Two independent keys rarely share a root.** -/
theorem probEvent_root_collision (parameter : PublicParameter) :
    Pr[fun x : Eager.Table × Outputs × Outputs =>
        rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.1) =
          rootVal (answersOf x.1) parameter (secretsOfOutputs x.2.2) | sample] ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps := by
  have hkept := keptHeight_top_le
  have hmax := maxLayerHeight_lt
  unfold rootVal
  rw [layerHeight_top]
  rcases hsteps : maxLayerHeight - keptHeight topLayer with _ | steps
  · -- a full or a layered key: the root is the node of the kept height
    refine le_trans (probEvent_mono fun x _ hx => ?_)
      (le_trans (probEvent_node topLayer rootTree parameter (keptHeight topLayer) (by omega)
        (keptPosition parameter topLayer)) ?_)
    · simpa [spineVal] using hx
    · exact mul_le_mul' (by exact_mod_cast (by omega)) le_rfl
  · -- a pruned key: the root's sibling is a surrogate
    have hlevel : keptHeight topLayer + steps < maxLayerHeight := by omega
    let below : Eager.Table → Outputs → Digest := fun table v =>
      spineVal (answersOf table) parameter topLayer rootTree (secretsOfOutputs v) steps
    let nodeIdx := keptPosition parameter topLayer / 2 ^ steps
    let domain : HashDomain := .node topLayer rootTree (keptHeight topLayer + steps + 1) (nodeIdx / 2)
    let payload : Eager.Table → Outputs → HashInput := fun table v =>
      if nodeIdx.testBit 0 then
        nodePayload (surVal (secretsOfOutputs v) (keptHeight topLayer + steps)) (below table v)
      else nodePayload (below table v) (surVal (secretsOfOutputs v) (keptHeight topLayer + steps))
    have hdep : ∀ (v : Outputs) table table', (∀ input,
        ¬AtDomain parameter domain input → table input = table' input) →
        payload table v = payload table' v := by
      intro v table table' h
      have hlev := agreeLevel_of_off (L := keptHeight topLayer + steps) (by omega)
        (agreeOff_of_tables parameter _ table table' h)
      simp only [payload, below]
      rw [spineVal_congr_level _ _ _ _ hlev]
    have hsurrogate : ∀ v : Outputs, surVal (secretsOfOutputs v) (keptHeight topLayer + steps) =
        truncateHash (v (.surrogate ⟨_, hlevel⟩)) := by
      intro v
      simp [surVal, hlevel, secretsOfOutputs]
    refine le_trans (union_le _
      (fun x => tweakableHashInput parameter domain (payload x.1 x.2.1) ≠
          tweakableHashInput parameter domain (payload x.1 x.2.2) ∧
        truncateHash (answersOf x.1 (tweakableHashInput parameter domain (payload x.1 x.2.1))) =
          truncateHash (answersOf x.1 (tweakableHashInput parameter domain (payload x.1 x.2.2))))
      (fun x => truncateHash (x.2.1 (.surrogate ⟨_, hlevel⟩)) =
        truncateHash (x.2.2 (.surrogate ⟨_, hlevel⟩)))
      (fun x hx => ?_)) ?_
    · have hx' : th (answersOf x.1) parameter domain (payload x.1 x.2.1) =
          th (answersOf x.1) parameter domain (payload x.1 x.2.2) := by
        simp only [spineVal] at hx
        simp only [payload, domain, below, nodeIdx]
        split <;> simpa [th, *] using hx
      rcases th_eq_split hx' with hfresh | hpayload
      · exact Or.inl hfresh
      · refine Or.inr ?_
        rw [← hsurrogate, ← hsurrogate]
        simp only [payload] at hpayload
        split at hpayload
        · exact (nodePayload_inj hpayload).1
        · exact (nodePayload_inj hpayload).2
    · refine le_trans (add_le_add (probEvent_fresh parameter _ (fun table v _ => payload table v)
        (fun table _ w => payload table w)
        (fun _ _ _ => by
          simp only [payload]; split <;> rw [nodePayload_length] <;> exact two_hashBytes_le)
        (fun _ _ _ => by
          simp only [payload]; split <;> rw [nodePayload_length] <;> exact two_hashBytes_le)
        (fun v _ table table' h => hdep v table table' h)
        (fun _ w table table' h => hdep w table table' h)) (probEvent_base _)) ?_
      rw [← two_mul]
      exact mul_le_mul' (by exact_mod_cast (by omega)) le_rfl

end FORS.SeedGame.Collision
