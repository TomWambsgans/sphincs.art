import FORS.Statement

/-!
# Proof of seed: the statement

A uniform seed `s` gives the public key `pk = Gen(s)`. The adversary gets `pk`, the random oracle
and a signing oracle for `s`, and outputs a seed `x`. It wins when `Gen(x) = pk`.

`SeedGame/Main.lean` proves `SeedSecure 250`.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame

variable [Params]

/-- An adversary: from the public key, with its oracles, it outputs a seed. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningSpec) MasterSeed

/-- The adversary's oracles: randomness, the random oracle, and signing with `sk`. -/
noncomputable def oracles (sk : Seeded.SecretKey) :
    QueryImpl (OracleWorld + SigningSpec) (OracleComp OracleWorld) :=
  QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) +
    (fun message => liftM (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) :
      QueryImpl SigningSpec (OracleComp OracleWorld))

/-- The game: whether the adversary's seed `x` gives the public key. -/
noncomputable def game (adversary : Adversary) : OracleComp OracleWorld Bool := do
  let s ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed s)
  let x ← simulateQ (oracles sk) (adversary.main pk)
  let (pk', _) ← liftM (Seeded.keygenFromSeed x)
  return decide (pk' = pk)

/-- The game under the random oracle: the result, and the number of hash queries of all parties. -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  (simulateQ Security.countedOracle (game adversary)).run.run' ∅

/-- The probability that the adversary wins. -/
noncomputable def advantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr[fun run => run.1 = true | experiment adversary]

/-- Every run makes at most `q` hash queries. -/
def QueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ run ∈ support (experiment adversary), run.2 ≤ q

/-- `bits` bits of security: with at most `q` hash queries, an adversary wins with probability at
most `q / 2^bits`. -/
def SeedSecure (bits : Nat) : Prop :=
  ∀ q adversary, QueryBound adversary q → advantage adversary ≤ q / 2 ^ bits

end FORS.SeedGame
