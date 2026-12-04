import FORS.Checkers.Covers

/-! **Checkers at a digest of `D` bits and a WOTS+C code of at most `v` chains.** The checkers of
`Checkers/Options.lean` and `Checkers/Covers.lean` are written for digests of 128 bits (units `2^128`, the
target `q / 2^127`) and at most 64 chains (a codeword has at most 63 unit neighbours at one chain and
`4032 = 64 · 63` in all). The definitions here are the same checks with these numbers as parameters: the
digest size `D` (160 and 192 at the levels of 159 and 191 bits) and the chain bound `v`; at `D = 128` and
`v = 64` they are the checkers above (the `_128` lemmas at the end). What changes with `D`:

* the unit `2^D` of a budget, the target `q / 2^(D - 1)`, the baseline `(2 (2^D - q) + 1) / 2^(2 D)`;
* the fixed-point precision of the cover tables, `D + 63` bits in place of `191 = 128 + 63` (the precision
  of the moment tables and of the Chernoff factors, 128 bits, does not follow `D`: these are not of the
  order of `2^-D`);
* the slack term `(q + K + N) / 2^(slackOf D)`, `slackOf D = min (D + 72) 254` (200 at `D = 128`): it pays
  the failing searches, the cap terms and the guesses of the seed and of `SK.prf`, `2 q / 2^256`, which at
  `D = 192` is not below `2^-(D + 73)`; and the limit `N ≤ 2^(slackOf D - D - 2)` (`2^70` at `D = 128`);
* the constants of the small route: `v (v - 1)` for 4032, `v + 2` for 66 and `v` for 64.

Like the other checkers, this module imports no proof: the certificates of the levels
(`Certificates/L159`, `Certificates/L191`) evaluate these definitions with `decide +kernel`. -/

set_option exponentiation.threshold 512

/-! ### The slack -/

namespace FORS.Security.H0

/-- The exponent of the slack term at digests of `D` bits: 200, 232 and 254 at 128, 160 and 192 bits. -/
def slackOf (D : ℕ) : ℕ := min (D + 72) 254

end FORS.Security.H0

/-! ### The option of the split by big indices (`Checkers/Options.lean`) -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The numerator over `2^(D + 63)` of the class-law bound of `E[(y - c1)^+ | n]`. -/
def lawGND (D H k a n T : ℕ) (c1 : ℚ) : ℕ :=
  cdiv (2 ^ (D + 63) * lawSumN k a n T (fun Y => Y * c1.den - c1.num.toNat * 2 ^ (H + a * k)))
    ((2 ^ a) ^ (n * k) * (2 ^ (H + a * k) * c1.den))

/-- The numerator over `2^(D + 63)` of `ḡ(n)`: zero by the support bound, the class law on `nx`, the
moment tables elsewhere. -/
def gEntryJD (D H k a : ℕ) (o : OptJ) (n : ℕ) : ℤ :=
  if n ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k) then 0
  else if n ∈ o.nx then (lawGND D H k a n o.T o.c1 : ℤ)
  else min (cdivZ (((p1N a n ^ k : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (H + 128 * k)))
    (cdivZ (((p2N a n ^ k * o.c1.den : ℕ) : ℤ) * 2 ^ (D + 63)) (p2 (2 * H + 128 * k) * 4 * o.c1.num))

/-- `ḡ` (numerators over `2^(D + 63)`). -/
def gkJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℤ := tabJ t.n1 (gEntryJD D H k a o)

def gtJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : List ℚ := overP (D + 63) (gkJD D H k a t o)

def JgJD (D H k a : ℕ) (t : PoisT) (o : OptJ) : ℚ := leafJ t.n1 (gtJD D H k a t o) (κQ H)

def EgJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (meanZ t (D + 63) (gkJD D H k a t o) (JgJD D H k a t o)) (D + 63 + 2 * b)

/-- The bound of the option. -/
def BJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (2 ^ b * EgJD D H b k a t o + ((List.range (o.m + 1)).map (termJ H b k a t o)).sum) (D + 63)

/-- The conditions on the scalars and the signs of the tables and of the means. -/
def okJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  decide (0 < o.c1) && decide (1 ≤ o.ths.length) &&
    decide (∀ j < o.m + 1, 0 < o.θ j ∧ o.θ j * o.c1 < 2 ^ o.s) &&
    decide (0 ≤ o.cthr) && decide (1 ≤ o.nb) &&
    decide (o.nb ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k)) &&
    decide (o.T ≤ k) && decide (∀ n ∈ o.nx, 2 ≤ n) && decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) &&
    decide (0 ≤ (gtJD D H k a t o).getD 0 0) &&
    decide (∀ j < o.m + 1, 0 ≤ (atJ H k a t o j).getD 0 0 ∧ 0 ≤ (htJ H k a t o j).getD 0 0) &&
    decide (0 ≤ EgJD D H b k a t o) && decide (∀ j < o.m + 1, 0 ≤ EaJ H b k a t o j ∧ 0 ≤ EhJ H b k a t o j)

/-- The check of an option of the split by big indices against a Poisson table, for subtree height `b`. -/
def checkOptJD (D H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  okJD D H b k a t o && decide (BJD D H b k a t o ≤ o.B)

/-- The check of an option of either kind (the option of one Chernoff factor does not read `D`: its tables are
part of it). -/
def checkOptD (D H b k a : ℕ) (t : PoisT) : Opt → Bool
  | .F o => checkOptF H b k a t o
  | .J o => checkOptJD D H b k a t o

end FORS.Security.H0

/-! ### The covers of the large route (`Checkers/Covers.lean`) -/

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- Rational form of the weighted baseline at budget `qb`: `(2 (2^D - qb) + 1) / 2^(2 D)`. -/
def betaWQD (D qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ D - qb) + 1) / 2 ^ (2 * D)

end FORS.Security.ForsPotential

namespace FORS.Security.H0

open FORS.Base.H0

/-- The identity mass of a group, times `2^D`, at heights `H`, `b` and budget `q`. -/
def denBD (D H b q : ℕ) : ℕ := 2 ^ D - (q + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b q)

/-- The scan coin is fair up to the budget `qtop`, and the table rate covers the signatures and the
creations of the scan signer at every budget `q ≤ qtop`. -/
def checkRateD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide ((N : ℚ) / 2 ^ b + ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- The check of one entry, with the keygen credit `K`. -/
def checkEntryFD (D K N : ℕ) (opts : List Opt) (e : EntryF) : Bool :=
  match opts[e.2.2]? with
  | none => false
  | some o =>
      decide (2 * e.2.1 ≤ 2 ^ D) && decide (o.cthr ≤ ForsPotential.betaWQD D e.2.1) &&
        decide ((e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
          ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1))

/-- Consecutive entries cover `[last, qtop]`. -/
def chainFD (D K N qtop : ℕ) (opts : List Opt) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest =>
      decide (e.1 ≤ last) && checkEntryFD D K N opts e && chainFD D K N qtop opts (e.2.1 + 1) rest

/-- A cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverWD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

/-- The identity mass of a group under the heavy coin, times `2^D`. -/
def denHBD (D H b q : ℕ) : ℕ := 2 ^ D - (q / 2 + (scanMb H b - 1) * lmaxB H b q)

/-- The heavy coin is fair up to the budget `qtop`, and the table rate covers `N + 1` signatures and
the creations of the scan signer under the heavy coin at every budget `q ≤ qtop`. -/
def checkRateHD (D H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop / 2 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ D) &&
    decide (((N : ℚ) + 1) / 2 ^ b +
      ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denHBD D H b qtop * 2 ^ b) ≤ t.mu)

/-- A heavy cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverHD (D H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRateHD D H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOptD D H b k a c.tab) &&
    chainFD D K N c.qtop c.opts qstart c.entries

end FORS.Security.H0

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

/-- A chain of heavy covers of the large budgets, ending once every budget `q'` with
`q' + keygenCost < 2^(D - 1)` is covered. -/
def checkCoversHeavyD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → Bool
  | qstart, [] => decide (2 ^ (D - 1) ≤ qstart + K)
  | qstart, c :: heavy =>
      H0.checkCoverHD D H b k a K N qstart c && checkCoversHeavyD D H b k a K N (c.qtop + 1) heavy

/-- A chain of covers of the large budgets: light covers first, then heavy covers. -/
def checkCoversHD (D H b k a K N : ℕ) : ℕ → List H0.CoverW → List H0.CoverW → Bool
  | qstart, [], heavy => checkCoversHeavyD D H b k a K N qstart heavy
  | qstart, c :: light, heavy =>
      H0.checkCoverWD D H b k a K N qstart c && checkCoversHD D H b k a K N (c.qtop + 1) light heavy

/-! ### The small route (`Checkers/Covers.lean`) -/

/-- The rational small-route check at the right end `qh` of the small budgets, at digests of `D` bits and
at most `v` chains: a codeword has at most `v - 1` unit neighbours at one chain and `v (v - 1)` in all. -/
def checkSmallFD (D v H b a N qh : ℕ) (ρ cthr B c : ℚ) : Bool :=
  decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 + ((v * (v - 1) : ℕ) : ℚ) * (2 - ρ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide (1 + ((v + 2 : ℕ) : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide ((v : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ 1) && decide (qh ≤ 2 ^ (D - 1)) &&
    decide (N ≤ 2 ^ (slackOf D - D - 2)) &&
    decide (cthr ≤ ρ / 2 ^ D) && decide (0 ≤ B) && decide (0 ≤ c) &&
    decide ((N : ℚ) / (2 ^ b * 2 ^ a) ≤ ρ - 1 - (qh : ℚ) / 2 ^ D) &&
    decide (ρ + 2 ^ D * B + (2 * (H0.scanMb H b : ℚ) - 1) * (qh : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ (D + 1)) +
      (2 - ρ + (qh : ℚ) / 2 ^ D + (N : ℚ) / (2 ^ b * 2 ^ a)) * qh * c + 1 / 2 ^ 60 ≤ 2)

/-- The rational small-route check at `bits` bits: `checkSmallFD` with the right-hand side
`2^(D - bits)`, for `bits ≤ D - 1` and a right end `qh ≥ 2^bits - 1` of the small budgets. -/
def checkSmallSD (D v H b a N qh bits : ℕ) (ρ cthr B c : ℚ) : Bool :=
  decide (bits ≤ D - 1) && decide (2 ^ bits ≤ qh + 1) &&
  decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 + ((v * (v - 1) : ℕ) : ℚ) * (2 - ρ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide (1 + ((v + 2 : ℕ) : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ ρ) &&
    decide ((v : ℚ) * ((qh : ℚ) / 2 ^ D) ≤ 1) && decide (qh ≤ 2 ^ (D - 1)) &&
    decide (N ≤ 2 ^ (slackOf D - D - 2)) &&
    decide (cthr ≤ ρ / 2 ^ D) && decide (0 ≤ B) && decide (0 ≤ c) &&
    decide ((N : ℚ) / (2 ^ b * 2 ^ a) ≤ ρ - 1 - (qh : ℚ) / 2 ^ D) &&
    decide (ρ + 2 ^ D * B + (2 * (H0.scanMb H b : ℚ) - 1) * (qh : ℚ) / ((H0.scanMb H b : ℚ) * 2 ^ (D + 1)) +
      (2 - ρ + (qh : ℚ) / 2 ^ D + (N : ℚ) / (2 ^ b * 2 ^ a)) * qh * c + 1 / 2 ^ 60 ≤
        2 ^ (D - bits))

end FORS.Security.ForsPotential

/-! ### At 128 bits and 64 chains: the checkers of `Checkers/Options.lean` and `Checkers/Covers.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

theorem slackOf_128 : slackOf 128 = 200 := by decide
theorem slackOf_160 : slackOf 160 = 232 := by decide
theorem slackOf_192 : slackOf 192 = 254 := by decide

theorem lawGND_128 : lawGND 128 = lawGN := rfl
theorem gEntryJD_128 : gEntryJD 128 = gEntryJ := rfl
theorem gkJD_128 : gkJD 128 = gkJ := rfl
theorem gtJD_128 : gtJD 128 = gtJ := rfl
theorem JgJD_128 : JgJD 128 = JgJ := rfl
theorem EgJD_128 : EgJD 128 = EgJ := rfl
theorem BJD_128 : BJD 128 = BJ := rfl
theorem okJD_128 : okJD 128 = okJ := rfl
theorem checkOptJD_128 : checkOptJD 128 = checkOptJ := rfl

theorem checkOptD_128 (H b k a : ℕ) (t : PoisT) (o : Opt) : checkOptD 128 H b k a t o = checkOpt H b k a t o := by
  cases o <;> rfl

theorem denBD_128 : denBD 128 = denB := rfl
theorem checkRateD_128 : checkRateD 128 = checkRate := rfl
theorem denHBD_128 : denHBD 128 = denHB := rfl
theorem checkRateHD_128 : checkRateHD 128 = checkRateH := rfl

theorem checkEntryFD_128 (K N : ℕ) (opts : List Opt) (e : EntryF) :
    checkEntryFD 128 K N opts e = checkEntryF K N opts e := by
  unfold checkEntryFD checkEntryF
  cases opts[e.2.2]? <;> rfl

theorem chainFD_128 (K N qtop : ℕ) (opts : List Opt) : ∀ (es : List EntryF) (last : ℕ),
    chainFD 128 K N qtop opts last es = chainF K N qtop opts last es
  | [], _ => rfl
  | e :: rest, last => by
      simp only [chainFD, chainF, checkEntryFD_128, chainFD_128 K N qtop opts rest]

theorem checkCoverWD_128 (H b k a K N qstart : ℕ) (c : CoverW) :
    checkCoverWD 128 H b k a K N qstart c = checkCoverW H b k a K N qstart c := by
  simp only [checkCoverWD, checkCoverW, checkRateD_128, chainFD_128,
    show checkOptD 128 H b k a c.tab = checkOpt H b k a c.tab from funext (checkOptD_128 H b k a c.tab)]

theorem checkCoverHD_128 (H b k a K N qstart : ℕ) (c : CoverW) :
    checkCoverHD 128 H b k a K N qstart c = checkCoverH H b k a K N qstart c := by
  simp only [checkCoverHD, checkCoverH, checkRateHD_128, chainFD_128,
    show checkOptD 128 H b k a c.tab = checkOpt H b k a c.tab from funext (checkOptD_128 H b k a c.tab)]

end FORS.Security.H0

namespace FORS.Security.ForsPotential

open FORS.Base.H0 FORS.Security.H0

theorem betaWQD_128 : betaWQD 128 = betaWQ := rfl

theorem checkCoversHeavyD_128 (H b k a K N : ℕ) : ∀ (heavy : List H0.CoverW) (qstart : ℕ),
    checkCoversHeavyD 128 H b k a K N qstart heavy = checkCoversHeavy H b k a K N qstart heavy
  | [], _ => rfl
  | c :: heavy, qstart => by
      simp only [checkCoversHeavyD, checkCoversHeavy, H0.checkCoverHD_128,
        checkCoversHeavyD_128 H b k a K N heavy]

theorem checkCoversHD_128 (H b k a K N : ℕ) (heavy : List H0.CoverW) : ∀ (light : List H0.CoverW) (qstart : ℕ),
    checkCoversHD 128 H b k a K N qstart light heavy = checkCoversH H b k a K N qstart light heavy
  | [], _ => by simp only [checkCoversHD, checkCoversH, checkCoversHeavyD_128]
  | c :: light, qstart => by
      simp only [checkCoversHD, checkCoversH, H0.checkCoverWD_128, checkCoversHD_128 H b k a K N heavy light]

theorem checkSmallFD_128 (H b a N qh : ℕ) (ρ cthr B c : ℚ) :
    checkSmallFD 128 64 H b a N qh ρ cthr B c = checkSmallF H b a N qh ρ cthr B c := by
  unfold checkSmallFD checkSmallF
  norm_num [H0.slackOf]

theorem checkSmallSD_128 (H b a N qh bits : ℕ) (ρ cthr B c : ℚ) :
    checkSmallSD 128 64 H b a N qh bits ρ cthr B c = checkSmallS H b a N qh bits ρ cthr B c := by
  unfold checkSmallSD checkSmallS
  norm_num [H0.slackOf]

end FORS.Security.ForsPotential
