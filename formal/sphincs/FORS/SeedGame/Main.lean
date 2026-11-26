import FORS.SeedGame.Statement
import FORS.SeedGame.Bound

/-!
# Proof of seed: the theorem

The game and `SeedSecure` are in `SeedGame/Statement.lean`. The proof is in the other files of
`SeedGame/`.
-/

namespace FORS.SeedGame

variable [Params]

/-- **Proof of seed: 250 bits.** In every configuration, an adversary given the public key, the
random oracle and a signing oracle, whose runs make at most `q` hash queries, outputs a seed `x` with
`Gen(x) = pk` with probability at most `q / 2^250`. -/
theorem seed_secure : SeedSecure 250 := seedSecure_250

end FORS.SeedGame
