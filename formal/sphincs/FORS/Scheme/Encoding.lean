import FORS.Scheme.Code
import FORS.Scheme.Uniform
import FORS.Scheme.Search

/-!
# What one encoding trial rejects

A trial keeps the low `D = digestBits` bits of a uniform answer, and that truncation is uniform on digests
(`probEvent_uniform_truncateHash_mem`). So one trial accepts exactly as often as a uniform digest
decodes, which by `Scheme/Code.lean` is at least `2 ^ (D - 15)` times in `2 ^ D`.
-/

open Finset ENNReal OracleComp OracleSpec

namespace FORS.Completeness

variable [Params]

open TargetSum

/-- The accepted share is the code's size over the digest space. -/
theorem probEvent_accept :
    Pr[fun u : HashOutput => (decodeDigest (truncateHash u)).isSome |
        ($ᵗ HashOutput : ProbComp HashOutput)]
      = ((univ.filter fun d : Digest => (decodeDigest d).isSome).card : ℝ≥0∞)
          / (Fintype.card Digest : ℝ≥0∞) := by
  rw [← FORS.probEvent_uniform_truncateHash_mem
    (univ.filter fun d : Digest => (decodeDigest d).isSome)]
  apply probEvent_congr'
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rfl

/-- One trial rejects at most `1 - 2 ^ -15` of the answers. -/
theorem failMass_encoding_add_le :
    failMass (fun out => decodeDigest (truncateHash out)) + ((2 : ℝ≥0∞) ^ 15)⁻¹ ≤ 1 := by
  obtain ⟨accepted, haccepted⟩ :
      ∃ n, (univ.filter fun d : Digest => (decodeDigest d).isSome).card = n := ⟨_, rfl⟩
  have hnat : (2 : Nat) ^ (digestBits - 15) ≤ accepted := haccepted ▸ two_pow_le_card_accepting
  have hcard : (Fintype.card Digest : ℝ≥0∞) = (2 : ℝ≥0∞) ^ digestBits := by
    rw [show Fintype.card Digest = 2 ^ digestBits by simp, Nat.cast_pow, Nat.cast_ofNat]
  have hcompl := probEvent_compl ($ᵗ HashOutput : ProbComp HashOutput)
    (fun u => (decodeDigest (truncateHash u)).isSome)
  have hreject : Pr[fun u : HashOutput => ¬ (decodeDigest (truncateHash u)).isSome = true |
      ($ᵗ HashOutput : ProbComp HashOutput)]
      = failMass (fun out => decodeDigest (truncateHash out)) := by
    rw [failMass_eq_probEvent]
    apply probEvent_congr'
    · intro u _
      cases decodeDigest (truncateHash u) <;> simp
    · rfl
  have hfail : Pr[⊥ | ($ᵗ HashOutput : ProbComp HashOutput)] = 0 := by simp
  rw [hreject, probEvent_accept, hfail, tsub_zero, hcard, haccepted] at hcompl
  have hshare : ((2 : ℝ≥0∞) ^ 15)⁻¹ ≤ (accepted : ℝ≥0∞) / (2 : ℝ≥0∞) ^ digestBits := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ digestBits = 2 ^ 15 * 2 ^ (digestBits - 15) by
        rw [← pow_add, Nat.add_sub_cancel' (le_trans (by decide) digestBits_ge)],
      ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact_mod_cast hnat
  exact (add_le_add le_rfl hshare).trans_eq ((add_comm _ _).trans hcompl)

end FORS.Completeness
