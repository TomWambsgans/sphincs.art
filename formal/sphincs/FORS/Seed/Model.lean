import FORS.Seed.Guess
import FORS.Scheme.Recovery

/-!
Seed-independent prepared key material and its exact full-output oracle programming interface.

A *secret* is the start of one WOTS+C chain, the secret of one FORS leaf or a surrogate. Each is one
derivation, one hash of the seed (FIPS 205's `PRF`), whose first 16 bytes it is.

The material holds the 256-bit answer of the parameter derivation `tag || S || 0` (the public
parameter is its first 16 bytes) and one 256-bit answer per secret, at the derivation input of that
secret under the parameter. `SK.prf`, the answer of `tag || S || 1`, is programmed beside it, as a
separate value (`programCache`): the seed-free game never reads it. Uniform material gives
independent uniform answers (`SeedCoupling.evalDist_prepareTable`). This module defines and verifies
the programming operation. It does not assume that an existing honest-game cache is independent of
the master seed or already has the prepared distribution.
-/

open OracleComp OracleSpec

namespace FORS.Security.SeedModel

variable [Params]

abbrev OtsPosition := Layer × TreeIndex × LeafIndex × ChainIndex
abbrev ForsPosition := Index × FTree × FLeaf
abbrev SecretPosition := OtsPosition ⊕ (ForsPosition ⊕ Fin maxLayerHeight)
abbrev SecretOutputs := SecretPosition → HashOutput

instance forsPositionDecEq : DecidableEq ForsPosition := inferInstance
instance otsPositionDecEq : DecidableEq OtsPosition := inferInstance
instance secretPositionDecEq : DecidableEq SecretPosition :=
  @instDecidableEqSum _ _ otsPositionDecEq (@instDecidableEqSum _ _ forsPositionDecEq inferInstance)
instance secretPositionFintype : Fintype SecretPosition := inferInstance
noncomputable instance secretOutputsFintype : Fintype SecretOutputs := Pi.instFintype

attribute [local instance] Classical.propDecidable

/-- Full 256-bit responses are retained, including the high 128 bits that honest derivation
discards: the parameter derivation's and every secret's. -/
abbrev Material := HashOutput × SecretOutputs

def parameter (material : Material) : PublicParameter := truncateHash material.1

noncomputable opaque secretOutputsSampleableType : SampleableType SecretOutputs :=
  SampleableType.ofFintype SecretOutputs

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- This sampling procedure has no master seed as an input. -/
noncomputable def sampleMaterial : ProbComp Material := do
  let parameterOutput ← $ᵗ HashOutput
  let outputs ← $ᵗ SecretOutputs
  return (parameterOutput, outputs)

/-! ### The derivation of each secret -/

/-- The hash domain of the derivation that gives a secret. -/
def secretDomain : SecretPosition → KeygenDomain
  | .inl (lay, tree, leaf, chain) => .ots lay tree leaf chain
  | .inr (.inl (index, κ, leaf)) => .fors index κ leaf
  | .inr (.inr level) => .surrogate level

theorem secretDomain_injective : Function.Injective secretDomain := by
  intro left right h
  rcases left with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    rcases right with ⟨lay', tree', leaf', chain'⟩ | ⟨index', κ', leaf'⟩ | level' <;>
    simp only [secretDomain, reduceCtorEq, KeygenDomain.ots.injEq, KeygenDomain.fors.injEq,
      KeygenDomain.surrogate.injEq] at h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · subst h; rfl

/-! ### Programming the cache -/

/-- `tag || S || 0`, the derivation of the public parameter. -/
def parameterInput (seed : MasterSeed) : HashInput := seedHashInput seed 0

/-- `tag || S || 1`, the derivation of `SK.prf`. -/
def prfInput (seed : MasterSeed) : HashInput := seedHashInput seed 1

/-- The input of the derivation that gives a secret, at the public parameter of the material. -/
def secretInput (seed : MasterSeed) (material : Material) (position : SecretPosition) : HashInput :=
  keygenHashInput (parameter material) (secretDomain position) seed

theorem secretInput_injective (seed : MasterSeed) (material : Material) :
    Function.Injective (secretInput seed material) := by
  intro left right h
  exact secretDomain_injective (keygenInput_injective h).2.1

theorem secretInput_ne_seedHashInput (seed seed' : MasterSeed) (material : Material)
    (position : SecretPosition) (domain : UInt8) : secretInput seed material position ≠ seedHashInput seed' domain := by
  intro h
  have := congrArg List.length h
  rw [secretInput, keygenHashInput_length', seedHashInput_length] at this
  omega

theorem parameterInput_ne_prfInput (seed : MasterSeed) : parameterInput seed ≠ prfInput seed := by
  intro h
  have := (seedHashInput_injective h).2
  exact absurd this (by decide)

/-- Program the parameter, `SK.prf` and every secret over a base cache. This definition overwrites its
specified entries; a later lemma explicitly requires those entries fresh to preserve the base. -/
noncomputable def programCache (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) (prf : HashOutput) : QueryCache HashSpec := fun input =>
  if input = parameterInput seed then some material.1
  else if input = prfInput seed then some prf
  else if h : ∃ position, input = secretInput seed material position then
    some (material.2 (Classical.choose h))
  else base input

theorem programCache_parameter (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : programCache base seed material prf (parameterInput seed) = some material.1 := by
  simp [programCache]

theorem programCache_prf (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : programCache base seed material prf (prfInput seed) = some prf := by
  rw [programCache, if_neg (parameterInput_ne_prfInput seed).symm, if_pos rfl]

theorem programCache_secret (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) (prf : HashOutput) (position : SecretPosition) :
    programCache base seed material prf (secretInput seed material position) =
      some (material.2 position) := by
  rw [programCache, if_neg (show secretInput seed material position ≠ parameterInput seed from
      secretInput_ne_seedHashInput seed seed material position 0),
    if_neg (show secretInput seed material position ≠ prfInput seed from
      secretInput_ne_seedHashInput seed seed material position 1)]
  have h : ∃ other, secretInput seed material position = secretInput seed material other :=
    ⟨position, rfl⟩
  rw [dif_pos h]
  exact congrArg (fun p => some (material.2 p))
    (secretInput_injective seed material (Classical.choose_spec h).symm)

/-- Precisely the addressed parameter, `SK.prf` and secret entries are programmed; other seed-bearing
inputs are left alone, including derivations under any other public parameter. -/
theorem programCache_other (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) (input : HashInput) (hparameter : input ≠ parameterInput seed)
    (hprf : input ≠ prfInput seed) (hsecret : ∀ position, input ≠ secretInput seed material position) :
    programCache base seed material prf input = base input := by
  simp only [programCache, hparameter, hprf, ↓reduceIte]
  refine dif_neg ?_
  rintro ⟨position, hd⟩
  exact hsecret position hd

def AgreeOutsideSeed (seed : MasterSeed) (left right : QueryCache HashSpec) : Prop :=
  ∀ input, ¬SeedGuess.SeedHit input seed → left input = right input

/-- Programming cannot affect an input that fails the exact hidden-seed predicate. -/
theorem programCache_agreeOutside (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) : AgreeOutsideSeed seed (programCache base seed material prf) base := by
  intro input hnot
  apply programCache_other
  · intro heq
    exact hnot (Or.inr ⟨0, heq.symm⟩)
  · intro heq
    exact hnot (Or.inr ⟨1, heq.symm⟩)
  · intro position heq
    exact hnot (Or.inl ⟨parameter material, secretDomain position, heq.symm⟩)

/-- The concrete verifier never touches a programmed derivation entry. -/
theorem programCache_verifier (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (prf : HashOutput) (p : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    programCache base seed material prf (tweakableHashInput p domain payload) =
      base (tweakableHashInput p domain payload) := by
  apply programCache_agreeOutside
  rintro (⟨p', domain', heq⟩ | ⟨domain', heq⟩)
  · exact keygenInput_ne_hashInput p' p domain' domain seed payload heq
  · have := congrArg List.length heq
    rw [seedHashInput_length, tweakableHashInput_length'] at this
    omega

/-- An answer function extends the prepared parameter and secret table. -/
def PreparedAgreement (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material) : Prop :=
  f (parameterInput seed) = material.1 ∧
    ∀ position, f (secretInput seed material position) = material.2 position

/-- The start of a WOTS+C chain reads the sampled table. -/
theorem eval_ots_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    evalWithAnswerFn f (Seeded.otsStart (parameter material) lay tree leaf chain seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inl (lay, tree, leaf, chain))) := by
  rw [← h.2 (.inl (lay, tree, leaf, chain))]
  exact Completeness.otsSecret_eq f _ lay tree leaf seed chain

/-- The secret of a FORS leaf reads the sampled table. -/
theorem eval_fors_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (index : Index) (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.forsSecret (parameter material) index κ leaf seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inl (index, κ, leaf)))) := by
  rw [← h.2 (.inr (.inl (index, κ, leaf)))]
  exact Completeness.forsSecretValue_eq f _ index κ seed leaf

/-- A surrogate reads the sampled table. -/
theorem eval_surrogate_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (level : Fin maxLayerHeight) :
    evalWithAnswerFn f (deriveKey (parameter material) (.surrogate level) seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inr level))) := by
  rw [← h.2 (.inr (.inr level)), Completeness.eval_deriveKey]
  rfl

end FORS.Security.SeedModel
