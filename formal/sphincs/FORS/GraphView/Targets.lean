import FORS.Scheme.Domains

section

/-!
Cached matches against fixed input-indexed target sets: a cache is bad when some cached answer
truncates into the target set of its input. Canonical inputs can be excluded by assigning them the
empty target set.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.CacheMatch

variable [Params]

open Completeness

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def Bad (targets : HashInput → Finset Digest) (cache : QueryCache HashSpec) : Prop :=
  ∃ input answer, cache input = some answer ∧ truncateHash answer ∈ targets input

end FORS.Security.CacheMatch

end

section

/-!
One structural target per exact serialized tweak. A canonical input is excluded from its own
target set; a surrogate target has no canonical input at the off-path node address. The table is
an explicit fixed reference: coupling a complete candidate graph to this table is separate. An input
is read at an address when it is `P || ADRS || payload` with a payload of other than `2 n + 4` bytes
(`n = hashBytes`; 36 at 16 bytes): an input of `3 n + 36` bytes is a digest call
(`P || root || m || BE32(i) || R`), never a tweakable input of the verifier (whose payloads are `n`,
`n + 4`, `2 n`, `n k` and `n v` bytes), and carries no target.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TargetAssignment

variable [Params]

open Concrete Completeness

attribute [local instance] Classical.propDecidable

def atFields (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) : Prop :=
  ∃ payload, payload.length ≠ 2 * hashBytes + 4 ∧ input = bytesLE hashBytes parameter ++ fieldBytes fields ++ payload

theorem atFields_unique (parameter : PublicParameter) (input : HashInput)
    {left right : TweakFields} (hl : atFields parameter input left)
    (hr : atFields parameter input right) : left = right := by
  obtain ⟨l, -, hl⟩ := hl
  obtain ⟨r, -, hr⟩ := hr
  exact (fieldInput_injective (hl.symm.trans hr)).1

noncomputable def parseFields (parameter : PublicParameter) (input : HashInput) : Option TweakFields :=
  if h : ∃ fields, atFields parameter input fields then some h.choose else none

theorem parseFields_some_iff (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) :
    parseFields parameter input = some fields ↔ atFields parameter input fields := by
  rw [parseFields]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hf; exact atFields_unique parameter input h.choose_spec hf
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hf; exact False.elim (h ⟨fields, hf⟩)

theorem parseFields_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hlen : payload.length ≠ 2 * hashBytes + 4) :
    parseFields parameter (tweakableHashInput parameter domain payload) =
      some (hashDomainFields domain) :=
  (parseFields_some_iff _ _ _).2 ⟨payload, hlen, rfl⟩

/-- An input of `3 n + 36` bytes, the length of a digest call, is read at no address. -/
theorem parseFields_length (parameter : PublicParameter) (input : HashInput) (h : input.length = 3 * hashBytes + 36) :
    parseFields parameter input = none := by
  cases hp : parseFields parameter input with
  | none => rfl
  | some fields =>
      obtain ⟨payload, hlen, heq⟩ := (parseFields_some_iff _ _ _).1 hp
      have := congrArg List.length heq
      rw [h] at this
      simp [fieldBytes_length, bytesLE_length] at this
      omega

/-- A digest call is read at no address. -/
theorem parseFields_digest (parameter parameter' : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    parseFields parameter (messageDigestInput parameter' root message randomness call) = none :=
  parseFields_length _ _ (messageDigestInput_length' _ _ _ _ _)

structure Entry where
  canonicalInput : Option HashInput
  value : Digest

abbrev Table := TweakFields → Option Entry

noncomputable def targets (parameter : PublicParameter) (table : Table) (input : HashInput) : Finset Digest :=
  match parseFields parameter input with
  | none => ∅
  | some fields => match table fields with
    | none => ∅
    | some entry => if entry.canonicalInput = some input then ∅ else {entry.value}

theorem targets_at_entry (parameter : PublicParameter) (table : Table) (domain : HashDomain)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 4) (entry : Entry)
    (hentry : table (hashDomainFields domain) = some entry) :
    targets parameter table (tweakableHashInput parameter domain payload) =
      if entry.canonicalInput = some (tweakableHashInput parameter domain payload) then ∅ else {entry.value} := by
  simp only [targets, parseFields_tweakable _ _ _ hlen, hentry]

theorem targets_length (parameter : PublicParameter) (table : Table) (input : HashInput)
    (h : input.length = 3 * hashBytes + 36) : targets parameter table input = ∅ := by
  simp only [targets, parseFields_length _ _ h]

theorem targets_digest (parameter : PublicParameter) (table : Table) (parameter' : PublicParameter)
    (root : Digest) (message : Message) (randomness : Randomness) (call : DigestCall) :
    targets parameter table (messageDigestInput parameter' root message randomness call) = ∅ := by
  simp only [targets, parseFields_digest]

theorem canonical_input_excluded (parameter : PublicParameter) (table : Table) (input : HashInput)
    (fields : TweakFields) (entry : Entry) (hfields : atFields parameter input fields)
    (hentry : table fields = some entry) (hcanonical : entry.canonicalInput = some input) :
    targets parameter table input = ∅ := by
  simp only [targets, (parseFields_some_iff parameter input fields).2 hfields, hentry,
    hcanonical, ↓reduceIte]

end FORS.Security.TargetAssignment

end
