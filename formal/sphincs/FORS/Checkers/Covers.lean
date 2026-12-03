import FORS.Checkers.Options

/-! **Checkers: the covers of the large route, their chains, the heavy covers and the rational checks of the small route.** The definitions that the certificates (`Certificates/H*.lean`) evaluate with
`decide +kernel`, apart from the proofs: this module imports no proof of the security bound, so the
kernel checks of the certificates start early and run in parallel with the proofs. Each section names the
module that states and proves what its definitions mean; the names and the namespaces are the same. -/

set_option exponentiation.threshold 512

/-! ### From `LargeBudget/Route.lean` -/

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- Rational form of the weighted baseline at budget `qb`: `(2 (2^128 - qb) + 1) / 2^256`. -/
def betaWQ (qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ 128 - qb) + 1) / 2 ^ 256

end FORS.Security.ForsPotential

/-! ### From `LargeBudget/Covers.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- A cover entry: budgets `[qa, qb]` and the index of its option. -/
abbrev EntryF := ℕ × ℕ × ℕ

/-- A cover certificate: a Poisson table, options, entries. -/
structure CoverW where
  qtop : ℕ
  tab : PoisT
  opts : List Opt
  entries : List EntryF

/-- The inverse landing probability at total height `H` and kept height `b`. -/
def scanMb (H b : ℕ) : ℕ := 2 ^ (H - b)

/-- The cap on the landed pairs at heights `H`, `b` and budget `q`. -/
def lmaxB (H b q : ℕ) : ℕ := 65 * ((q + 64 * scanMb H b - 1) / (64 * scanMb H b)) + 2 ^ 15

/-- The identity mass of a group, times `2^128`, at heights `H`, `b` and budget `q`. -/
def denB (H b q : ℕ) : ℕ := 2 ^ 128 - (q + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b q)

/-- The scan coin is fair up to the budget `qtop`, and the table rate covers the signatures and the
creations of the scan signer (`(2 − landing) q / denB` per unit) at every budget `q ≤ qtop`. -/
def checkRate (H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ 128) &&
    decide ((N : ℚ) / 2 ^ b + ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denB H b qtop * 2 ^ b) ≤ t.mu)

/-- The check of one entry, with the keygen credit `K`. -/
def checkEntryF (K N : ℕ) (opts : List Opt) (e : EntryF) : Bool :=
  match opts[e.2.2]? with
  | none => false
  | some o =>
      decide (2 * e.2.1 ≤ 2 ^ 128) && decide (o.cthr ≤ ForsPotential.betaWQ e.2.1) &&
        decide ((e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ 200 ≤
          ((e.1 : ℚ) / 2 ^ 128) ^ 2 + (K : ℚ) / 2 ^ 127)

/-- Consecutive entries cover `[last, 2^127]`. -/
def chainF (K N qtop : ℕ) (opts : List Opt) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest => decide (e.1 ≤ last) && checkEntryF K N opts e && chainF K N qtop opts (e.2.1 + 1) rest

/-- A cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverW (H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRate H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOpt H b k a c.tab) &&
    chainF K N c.qtop c.opts qstart c.entries

end FORS.Security.H0

/-! ### From `SmallBudget/Closing.lean` -/

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- The rational small-route check at the right end `qh` of the small budgets: the coin term is
`(2 M − 1) qh / (M 2^129)` with `M = 2^(H − b)` (the creation rate of the scan signer), the near term
is multiplied by `κ = 2 - ρ + qh / 2^128 + N / (2^b 2^a)`. -/
def checkSmallF (H b a N qh : ℕ) (ρ cthr B c : ℚ) : Bool :=
  decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 + 4032 * (2 - ρ) * ((qh : ℚ) / 2 ^ 128) ≤ ρ) && decide (1 + 66 * ((qh : ℚ) / 2 ^ 128) ≤ ρ) &&
    decide (64 * ((qh : ℚ) / 2 ^ 128) ≤ 1) && decide (qh ≤ 2 ^ 127) && decide (N ≤ 2 ^ 70) &&
    decide (cthr ≤ ρ / 2 ^ 128) && decide (0 ≤ B) && decide (0 ≤ c) &&
    decide ((N : ℚ) / (2 ^ b * 2 ^ a) ≤ ρ - 1 - (qh : ℚ) / 2 ^ 128) &&
    decide (ρ + 2 ^ 128 * B + (2 * (H0.scanMb H b : ℚ) - 1) * (qh : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ 129) +
      (2 - ρ + (qh : ℚ) / 2 ^ 128 + (N : ℚ) / (2 ^ b * 2 ^ a)) * qh * c + 1 / 2 ^ 60 ≤ 2)

end FORS.Security.ForsPotential

/-! ### From `Certificates/Closing.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The identity mass of a group under the heavy coin, times `2^128`, at subtree height `b` and
budget `q`. -/
def denHB (H b q : ℕ) : ℕ := 2 ^ 128 - (q / 2 + (scanMb H b - 1) * lmaxB H b q)

/-- The heavy coin is fair up to the budget `qtop`, and the table rate covers `N + 1` signatures and
the creations of the scan signer under the heavy coin at every budget `q ≤ qtop`. -/
def checkRateH (H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop / 2 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ 128) &&
    decide (((N : ℚ) + 1) / 2 ^ b +
      ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denHB H b qtop * 2 ^ b) ≤ t.mu)

/-- A heavy cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverH (H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateH H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOpt H b k a c.tab) &&
    chainF K N c.qtop c.opts qstart c.entries

end FORS.Security.H0

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- A chain of heavy covers of the large budgets, ending once every budget `q'` with
`q' + keygenCost < 2^127` is covered. -/
def checkCoversHeavy (H b k a K N : ℕ) : ℕ → List H0.CoverW → Bool
  | qstart, [] => decide (2 ^ 127 ≤ qstart + K)
  | qstart, c :: heavy =>
      H0.checkCoverH H b k a K N qstart c && checkCoversHeavy H b k a K N (c.qtop + 1) heavy

/-- A chain of covers of the large budgets: light covers first, then heavy covers. -/
def checkCoversH (H b k a K N : ℕ) : ℕ → List H0.CoverW → List H0.CoverW → Bool
  | qstart, [], heavy => checkCoversHeavy H b k a K N qstart heavy
  | qstart, c :: light, heavy =>
      H0.checkCoverW H b k a K N qstart c && checkCoversH H b k a K N (c.qtop + 1) light heavy

end FORS.Security.ForsPotential

/-! ### From `Certificates/ClosingBits.lean` -/

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- The rational small-route check at `bits` bits: `checkSmallF` with the right-hand side
`2^(128 - bits)`, for `bits ≤ 127` and a right end `qh ≥ 2^bits - 1` of the small budgets. -/
def checkSmallS (H b a N qh bits : ℕ) (ρ cthr B c : ℚ) : Bool :=
  decide (bits ≤ 127) && decide (2 ^ bits ≤ qh + 1) &&
  decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 + 4032 * (2 - ρ) * ((qh : ℚ) / 2 ^ 128) ≤ ρ) && decide (1 + 66 * ((qh : ℚ) / 2 ^ 128) ≤ ρ) &&
    decide (64 * ((qh : ℚ) / 2 ^ 128) ≤ 1) && decide (qh ≤ 2 ^ 127) && decide (N ≤ 2 ^ 70) &&
    decide (cthr ≤ ρ / 2 ^ 128) && decide (0 ≤ B) && decide (0 ≤ c) &&
    decide ((N : ℚ) / (2 ^ b * 2 ^ a) ≤ ρ - 1 - (qh : ℚ) / 2 ^ 128) &&
    decide (ρ + 2 ^ 128 * B + (2 * (H0.scanMb H b : ℚ) - 1) * (qh : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ 129) +
      (2 - ρ + (qh : ℚ) / 2 ^ 128 + (N : ℚ) / (2 ^ b * 2 ^ a)) * qh * c + 1 / 2 ^ 60 ≤
        2 ^ (128 - bits))

end FORS.Security.ForsPotential
