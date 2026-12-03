import FORS.Checkers.Covers

/-! **Checkers: the SW cover: its rational side conditions, its tail certificates and its chain.** The definitions that the certificates (`Certificates/H*.lean`) evaluate with
`decide +kernel`, apart from the proofs: this module imports no proof of the security bound, so the
kernel checks of the certificates start early and run in parallel with the proofs. Each section names the
module that states and proves what its definitions mean; the names and the namespaces are the same. -/

set_option exponentiation.threshold 512

/-! ### From `SWRoute/ClosingReal.lean` -/

namespace FORS.Security.SWRoute

open FORS.Base.H0 FORS.Security.H0 FORS.Security.ForsPotential

/-- The rational second-order saturation bound. -/
def satUpQ (ρ x : ℚ) : ℚ := ρ * x - ρ * (ρ - 1) * x ^ 2 / 2

/-- The rational coin bound at budget `q`. -/
def coinQ (q : ℕ) : ℚ := ((q : ℚ) / 2 ^ 128) ^ 2 / 2 ^ 30 + ((q : ℚ) / 2 ^ 128) / 2 ^ 100 + 1 / 2 ^ 180

/-- The contact coefficient: the reveal rate `N / (2^b 2^a)` and the cap `m` of the own-leaf near
forecast. -/
def cUQ (b a N : ℕ) (m : ℚ) : ℚ := (N : ℚ) / (2 ^ b * 2 ^ a) + m

/-- **The side conditions, rationally**, at `x` with contact coefficient `cU`. -/
def checkNumSW (ρ β δ x cU : ℚ) : Bool :=
  decide (0 ≤ x) && decide (x ≤ 1 / 8) && decide (3 / 2 ≤ ρ) && decide (ρ ≤ 2) &&
    decide (1 / 2 ≤ (ρ - 1) * (1 - ρ * x)) &&
    decide (4032 * (2 - ρ) * x / (1 - x) ≤ ρ - 1) &&
    decide (2 - ρ ≤ (1 - x) ^ 65) &&
    decide (1 + (3 - ρ) * x / (1 - x) + cU / (1 - x) ^ 3 ≤ ρ) &&
    decide (0 ≤ cU) && decide (0 ≤ β) &&
    decide (β ≤ ρ / (1 + (ρ - 1) * x / (1 - x))) &&
    decide (β ≤ 2 * (1 - x)) && decide (β ≤ 3 * (1 - x) ^ 2) &&
    decide (β ≤ 66 * (1 - x) ^ 65) && decide (β ≤ 67 * (1 - x) ^ 66) &&
    decide ((1 - ρ * x + ρ * (ρ - 1) * x ^ 2 / 2) * (2 - ρ) * x / (1 - x) ≤ δ)

/-- The main inequality of an entry `[qa, qb]` with cover bound `BC`, near bound `BN`, forecast tail
`Pb`, keygen credit `K` and limit `N`. -/
def swMainQ (K N qa qb : ℕ) (ρ δ BC BN Pb : ℚ) : Bool :=
  decide (satUpQ ρ ((qa : ℚ) / 2 ^ 128) + (qb : ℚ) * BC + δ * ((qb : ℚ) * BN) + coinQ qb +
      (qb : ℚ) / 2 ^ 128 * Pb + ((qb : ℚ) + K + N) / 2 ^ 200 ≤ 2 * ((qa : ℚ) / 2 ^ 128) + (K : ℚ) / 2 ^ 127)

end FORS.Security.SWRoute

/-! ### From `SWRoute/ForecastTail.lean` -/

namespace FORS.Security.SWRoute

open FORS.Base.H0 FORS.Security.H0 FORS.Security.ForsPotential

/-- The binomial coefficient through factorials. -/
def chooseK {K : Type} [DivisionRing K] (n j : ℕ) : K := (n.factorial : K) / (j.factorial * (n - j).factorial)

/-- The Touchard polynomials `T_0, …` at `μ` (`T_{n+1} = μ Σ_{i ≤ n} C(n, i) T_i`), built iteratively:
`s` more steps after `T_0 … T_n` in `L`. -/
def touchardGo {K : Type} [DivisionRing K] (μ : K) : ℕ → ℕ → List K → List K
  | 0, _, L => L
  | s + 1, n, L => touchardGo μ s (n + 1)
      (L ++ [μ * ((List.range (n + 1)).map fun i => chooseK n i * L.getD i 0).sum])

/-- `T_r(μ) = E_{j ~ Pois(μ)}[j^r]`. -/
def touchard {K : Type} [DivisionRing K] (μ : K) (r : ℕ) : K := (touchardGo μ r 0 [1]).getD r 0

/-- **The per-pair weight** at `r` missing trees: `φ(r) = T_r(μ) / 2^(a r)`. -/
def phiK {K : Type} [DivisionRing K] (a : ℕ) (μ : K) (r : ℕ) : K := touchard μ r / 2 ^ (a * r)

/-- **The fresh part** at `D` distinct disclosed views: `q 2^-(b+a) Σ_{i < k} C(k-1, i) D^(k-1-i) T_i(μ) / 2^(a(k-1))`. -/
def freshK {K : Type} [DivisionRing K] (b k a : ℕ) (μ : K) (q D : ℕ) : K :=
  (q : K) / 2 ^ (b + a) *
    (((List.range k).map fun i => chooseK (k - 1) i * (D : K) ^ (k - 1 - i) * touchard μ i).sum / 2 ^ (a * (k - 1)))

/-- The pattern cap at budget `q` and size `s`: `max(6 q / 2^(b + a s) + 1, cf)`. -/
def patCapN (b a cf q s : ℕ) : ℕ := max (6 * q / 2 ^ (b + a * s) + 1) cf

/-- The coin covering bounds `coinV 0 … coinV n` (in `L`), then `t` more steps:
`coinV (n + 1) = Σ_{j ≤ n} C(n, j) patCapN(j + 1) / 2^128 · coinV (n - j)`. -/
def coinGo {K : Type} [DivisionRing K] (b a cf q : ℕ) : ℕ → ℕ → List K → List K
  | 0, _, L => L
  | t + 1, n, L => coinGo b a cf q t (n + 1)
      (L ++ [((List.range (n + 1)).map fun j =>
        chooseK n j * ((patCapN b a cf q (j + 1) : ℕ) : K) / 2 ^ 128 * L.getD (n - j) 0).sum])

/-- The chance bound that the group coins of the cached pairs cover `s` given leaves of a pair. -/
def coinV {K : Type} [DivisionRing K] (b a cf q s : ℕ) : K := (coinGo b a cf q s 0 [1]).getD s 0

/-- The coin-assisted part of one pair's forecast at `r` missing trees:
`Σ_{1 ≤ s ≤ r} C(r, s) coinV s φ(r - s)`. -/
def coinR {K : Type} [DivisionRing K] (b a cf q : ℕ) (μ : K) (r : ℕ) : K :=
  ((List.range (r + 1)).map fun s => if 1 ≤ s then chooseK r s * coinV b a cf q s * phiK a μ (r - s) else 0).sum

/-- The coin rate of the cached pairs at one index: `2^a patCapN(1) / 2^128`. -/
def coinRateK {K : Type} [DivisionRing K] (b a cf q : ℕ) : K := 2 ^ a * ((patCapN b a cf q 1 : ℕ) : K) / 2 ^ 128

end FORS.Security.SWRoute

/-! ### From `SWRoute/ForecastLight.lean` -/

namespace FORS.Security.SWRoute

open FORS.Base.H0 FORS.Security.H0 FORS.Security.ForsPotential

/-- **The light tail** of a Poisson table: the mean of `(n - n*)⁺`, head up to `n1` and geometric tail. -/
def lightTail (t : PoisT) (nstar : ℕ) : ℚ :=
  ((List.range (t.n1 + 1)).map fun n => t.pb n * ((n - nstar : ℕ) : ℚ)).sum +
    t.pb (t.n1 + 1) * (((t.n1 - nstar : ℕ) : ℚ) / (1 - t.r) + 1 / (1 - t.r) ^ 2)

end FORS.Security.SWRoute

/-! ### From `SWRoute/ForecastCert.lean` -/

namespace FORS.Security.SWRoute

open FORS.Base.H0 FORS.Security.H0 FORS.Security.ForsPotential

/-- An upper bound for `e^u - 1`: `u / (1 - u)` below `1/2`, `expUp u s P - 1` above. -/
def excessUp (u : ℚ) (s P : ℕ) : ℚ := if u < 1 / 2 then u / (1 - u) else expUp u s P - 1

/-- A tail certificate: the cap `n0`, `θ_D` for `D < n0`, and the precision (`s` squarings, `P`
bits, `J` series terms). -/
structure TailCert where
  n0 : ℕ
  th : List ℚ
  s : ℕ
  P : ℕ
  J : ℕ

/-- `Γ_D - 1 ≤ lam1Q`. -/
def lam1Q (b k a : ℕ) (mu : ℚ) (D : ℕ) (th : ℚ) (s P : ℕ) : ℚ :=
  ((List.range k).map fun j => if 1 ≤ j then
    chooseK (k - 1) j * ((D : ℚ) / 2 ^ a) ^ (k - 1 - j) * excessUp (th * phiK a mu j) s P else 0).sum / 2 ^ (b + a)

/-- The Chernoff exponent of `D`. -/
def vQ (b k a : ℕ) (mu : ℚ) (q : ℕ) (m : ℚ) (c : TailCert) (D : ℕ) : ℚ :=
  c.th.getD D 0 * (m - freshK b k a mu q D - 1 / 2 ^ 10) - q * lam1Q b k a mu D (c.th.getD D 0) c.s c.P

/-- The term of `D`. -/
def termQ (b k a : ℕ) (mu : ℚ) (q : ℕ) (m : ℚ) (c : TailCert) (D : ℕ) : ℚ :=
  k * 2 ^ a * 2 ^ b * (mu ^ D / D.factorial) / expLow (vQ b k a mu q m c D) c.J c.P

/-- The tail sum, before the excess factor. -/
def tailQ (b k a : ℕ) (t : PoisT) (q : ℕ) (m : ℚ) (c : TailCert) : ℚ :=
  2 ^ b * lightTail t (c.n0 - 1) + ((List.range c.n0).map (termQ b k a t.mu q m c)).sum + 1 / 2 ^ 99

/-- The cap floor at heights `b`, `a` and `k` trees (`capFloor` of the parameters). -/
def capFloorN (b k a : ℕ) : ℕ := 2 * (b + (a + 1) * k + 101)

/-- **The check of the coin condition** at budget `q` and cap `n0`. -/
def checkCoin (b k a : ℕ) (t : PoisT) (q n0 : ℕ) : Bool :=
  decide (0 < t.mu) &&
    decide (∀ r < k, 1 ≤ r → 4 * ((patCapN b a (capFloorN b k a) q 1 : ℕ) : ℚ) * coinR b a (capFloorN b k a) q t.mu r ≤
      (1 / 2 ^ 10) * (1 + ((patCapN b a (capFloorN b k a) q 1 : ℕ) : ℚ) * phiK a t.mu r)) &&
    decide (((1 + coinRateK b a (capFloorN b k a) q / t.mu) ^ (k - 1) - 1) * (1 + freshK b k a t.mu q n0) ≤
      (1 / 2 ^ 10) / 2)

/-- **The check of a tail certificate.** -/
def checkTail (b k a : ℕ) (t : PoisT) (q : ℕ) (m : ℚ) (c : TailCert) (Pb : ℚ) : Bool :=
  decide (1 ≤ c.n0) && decide (c.th.length = c.n0) && decide (1 ≤ t.n1) &&
    decide (∀ D < c.n0, 0 ≤ c.th.getD D 0 ∧ (∀ j < k, c.th.getD D 0 * phiK a t.mu j < 2 ^ c.s) ∧
      0 ≤ vQ b k a t.mu q m c D) &&
    decide (max 0 (1 - m) * tailQ b k a t q m c ≤ Pb) && checkCoin b k a t q c.n0

end FORS.Security.SWRoute

/-! ### From `SWRoute/Closing.lean` -/

namespace FORS.Security.SWRoute

open FORS.Base.H0 FORS.Security.H0 FORS.Security.ForsPotential

/-- A SW entry: budgets `[qa, qb]`, the rate `ρ`, the digest decrement `β`, the arming bound `δ`, the
cap `m` of the own-leaf near forecast and its tail `Pb`, the index of its cover option, of its near
option and of its tail certificate. -/
abbrev EntrySW := ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ × ℕ × ℕ × ℕ

/-- A SW cover certificate. -/
structure CoverSW where
  qtop : ℕ
  tab : PoisT
  opts : List Opt
  nopts : List OptNB
  tails : List TailCert
  entries : List EntrySW

/-- The check of one SW entry. -/
def checkEntrySW (b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt) (nopts : List OptNB)
    (tails : List TailCert) : EntrySW → Bool
  | (qa, qb, ρ, β, δ, m, Pb, ic, inr, itl) =>
    match opts[ic]?, nopts[inr]?, tails[itl]? with
    | some o, some n, some tc =>
        decide (qa ≤ qb) && decide (qb ≤ qtop) && checkTail b k a t qb m tc Pb && checkNumSW ρ β δ ((qb : ℚ) / 2 ^ 128) (cUQ b a N m) &&
          decide (0 ≤ δ) && decide (0 ≤ o.cthr) && decide (0 ≤ n.cthr) &&
          decide (o.cthr + δ * n.cthr ≤ β / 2 ^ 128) && decide (0 ≤ o.B) && decide (0 ≤ n.B) &&
          decide (0 ≤ Pb) && decide (0 ≤ m) && swMainQ K N qa qb ρ δ o.B n.B Pb
    | _, _, _ => false

/-- Consecutive SW entries cover `[last, qtop]`. -/
def chainSW (b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt) (nopts : List OptNB) (tails : List TailCert) :
    ℕ → List EntrySW → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest => decide (e.1 ≤ last) && checkEntrySW b k a K N qtop t opts nopts tails e &&
      chainSW b k a K N qtop t opts nopts tails (e.2.1 + 1) rest

/-- A SW cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverSW (H b k a K N qstart : ℕ) (c : CoverSW) : Bool :=
  decide (H = b) && decide (31 ≤ b + a) && decide ((k * a + 7) / 8 + (H + 7) / 8 + 1 ≤ 32) && checkRate H b N c.qtop c.tab && checkPT c.tab &&
    c.opts.all (checkOpt H b k a c.tab) && c.nopts.all (checkOptNB H b k a c.tab) &&
    chainSW b k a K N c.qtop c.tab c.opts c.nopts c.tails qstart c.entries

end FORS.Security.SWRoute
