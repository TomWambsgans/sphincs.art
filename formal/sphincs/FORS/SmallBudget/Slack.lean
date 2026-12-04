import FORS.Scheme
import FORS.Checkers.Levels

/-! **The slack exponent at a digest of `D` bits.** The closing inequalities of the routes pay the failing
encoding searches, the cap terms of the scan signer and the guesses of the seed and of `SK.prf` with a slack
`2^-(slackOf D)` per unit, `slackOf D = min (D + 72) 254` (`Checkers/Levels.lean`): 200 at 128 bits, where the
terms are below `2^-201`, 232 at 160 bits and 254 at 192 bits. The expected share of failing indices and the cap
term at the start are far below these, at most `2^-512` (`expectedFail_le_pow`, `LazyRun/PreparedRun.lean`;
`H0.lam_start_le_pow`, `CoverPotential/FairCoin.lean`). -/

namespace FORS.Security.ForsPotential

variable [Params]

/-- The slack exponent at the digest size of the parameter set: `D + 62 ≤ slackOf D ≤ 254`
(200, 232, 254 at 128, 160, 192 bits). -/
theorem slackOf_digestBits : digestBits + 62 ≤ H0.slackOf digestBits ∧ H0.slackOf digestBits ≤ 254 := by
  unfold H0.slackOf
  rcases digestBits_cases with h | h | h <;> rw [h] <;> decide

/-- The values of the digest size and of its slack exponent. -/
theorem slackOf_cases : (digestBits = 128 ∧ H0.slackOf digestBits = 200) ∨
    (digestBits = 160 ∧ H0.slackOf digestBits = 232) ∨ (digestBits = 192 ∧ H0.slackOf digestBits = 254) := by
  rcases digestBits_cases with h | h | h
  · exact Or.inl ⟨h, by rw [h]; decide⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h]; decide⟩)
  · exact Or.inr (Or.inr ⟨h, by rw [h]; decide⟩)

end FORS.Security.ForsPotential
