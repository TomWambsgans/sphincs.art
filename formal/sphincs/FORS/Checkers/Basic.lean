import Mathlib.Analysis.Normed.Field.Lemmas

/-! **Checkers: the rounding and the exponential bounds, the integer moment tables and the Poisson table.** The definitions that the certificates (`Certificates/H*.lean`) evaluate with
`decide +kernel`, apart from the proofs: this module imports no proof of the security bound, so the
kernel checks of the certificates start early and run in parallel with the proofs. Each section names the
module that states and proves what its definitions mean; the names and the namespaces are the same. -/

set_option exponentiation.threshold 512

/-! ### From `Base/SplitCert.lean` -/

namespace FORS.Base.H0

/-- Round down to a multiple of `2^-P`. -/
def rdown (x : ℚ) (P : ℕ) : ℚ := ((⌊x * 2 ^ P⌋ : ℤ) : ℚ) / 2 ^ P

/-- Round up to a multiple of `2^-P`. -/
def rup (x : ℚ) (P : ℕ) : ℚ := ((⌈x * 2 ^ P⌉ : ℤ) : ℚ) / 2 ^ P

/-- Iterated squaring, rounded up: an upper bound for `x^(2^s)`. -/
def sqUp (P : ℕ) : ℕ → ℚ → ℚ
  | 0, x => x
  | s + 1, x => sqUp P s (rup (x * x) P)

/-- Upper bound for `e^u`: `(1 - u / 2^s)^(-2^s)`, rounded up. -/
def expUp (u : ℚ) (s P : ℕ) : ℚ := sqUp P s (rup (1 / (1 - u / 2 ^ s)) P)

/-- Partial sums of the exponential series with rounded-down terms. -/
def expLowGo (u : ℚ) (P : ℕ) : ℕ → ℕ → ℚ → ℚ → ℚ
  | 0, _, t, acc => acc + t
  | r + 1, j, t, acc => expLowGo u P r (j + 1) (rdown (t * u / (j + 1)) P) (acc + t)

/-- Lower bound for `e^u` from `J + 1` terms of the series. -/
def expLow (u : ℚ) (J P : ℕ) : ℚ := expLowGo u P J 0 1 0

/-- A lower bound for `e`. -/
def eLowQ : ℚ := 27182818283 / 10 ^ 10

theorem le_rup (x : ℚ) (P : ℕ) : x ≤ rup x P := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

end FORS.Base.H0

/-! ### From `CoverBound/MomentBounds.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- `⌈a / b⌉`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `⌈x / y⌉` for `y > 0`. -/
def cdivZ (x y : ℤ) : ℤ := -((-x) / y)

theorem le_cdivZ {x y : ℤ} (hy : 0 < y) : (x : ℚ) / y ≤ cdivZ x y := by
  have h := Int.ediv_mul_le (-x) (ne_of_gt hy)
  have h' : x ≤ cdivZ x y * y := by unfold cdivZ; linarith
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast h'

/-- `q ≤ ⌈x / y⌉ / 2^P` once `q 2^P = x / y`. -/
theorem le_cdivZ_div {q : ℚ} {x y : ℤ} {P : ℕ} (hy : 0 < y) (h : q * 2 ^ P = x / y) :
    q ≤ (cdivZ x y : ℚ) / 2 ^ P := by
  rw [le_div_iff₀ (by positivity), h]
  exact le_cdivZ hy

/-- The numerator over `2^128` of the bound of `Ψ1(n)`, for trees of height `a`. -/
def p1N (a n : ℕ) : ℕ := cdiv (2 ^ 128 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n)) ((2 ^ a) ^ n)

/-- The exact numerator of `Ψ2(n)` over `A^(n+1)`, `A = 2^a`. -/
def z2N (a n : ℕ) : ℤ :=
  (2 ^ a : ℤ) ^ (n + 1) - 2 * 2 ^ a * (2 ^ a - 1) ^ n + (2 ^ a - 1) ^ n +
    (2 ^ a - 1) * (2 ^ a - 2) ^ n

/-- The numerator over `2^128` of the bound of `Ψ2(n)`, for trees of height `a`. -/
def p2N (a n : ℕ) : ℕ := (cdivZ (2 ^ 128 * z2N a n) ((2 ^ a : ℤ) ^ (n + 1))).toNat

end FORS.Security.H0

/-! ### From `CoverBound/MomentTable.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The numerators over `2^128` of the upper bounds of `Ψ1(n)`, `n ≤ 255`. -/
def P1L (a : ℕ) : List ℕ := (List.range 256).map (p1N a)

/-- Upper bounds of `Ψ1(n)`, `n ≤ 255`. -/
def P1tab (a : ℕ) : List ℚ := (P1L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

theorem P1L_eq (a : ℕ) : (P1L a).map (fun x : ℕ => (x : ℚ) / 2 ^ 128) = P1tab a := rfl

theorem length_P1L (a : ℕ) : (P1L a).length = 256 := by
  rw [P1L, List.length_map, List.length_range]

/-- The numerators over `2^128` of the upper bounds of `Ψ2(n)`, `n ≤ 255`. -/
def P2L (a : ℕ) : List ℕ := (List.range 256).map (p2N a)

/-- Upper bounds of `Ψ2(n)`, `n ≤ 255`. -/
def P2tab (a : ℕ) : List ℚ := (P2L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

theorem P2L_eq (a : ℕ) : (P2L a).map (fun x : ℕ => (x : ℚ) / 2 ^ 128) = P2tab a := rfl

theorem length_P2L (a : ℕ) : (P2L a).length = 256 := by
  rw [P2L, List.length_map, List.length_range]

end FORS.Security.H0

/-! ### From `CoverBound/HTermCertificate.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- A Poisson table: rate bound `m / 2^64`, weight bounds `pm[n] / 2^P` for `n ≤ n1 + 1`, and `J`
series terms for `e^μ̄`. -/
structure PoisT where
  m : ℕ
  P : ℕ
  J : ℕ
  pm : List ℕ

end FORS.Security.H0

namespace FORS.Security.H0.PoisT

open FORS.Base.H0

def mu (t : PoisT) : ℚ := (t.m : ℚ) / 2 ^ 64

def n1 (t : PoisT) : ℕ := t.pm.length - 2

def pb (t : PoisT) (n : ℕ) : ℚ := (t.pm.getD n 0 : ℚ) / 2 ^ t.P

def r (t : PoisT) : ℚ := t.mu / (t.n1 + 2)

end FORS.Security.H0.PoisT

namespace FORS.Security.H0

open FORS.Base.H0

/-- The check of a Poisson table. -/
def checkPT (t : PoisT) : Bool :=
  decide (2 ≤ t.pm.length) &&
    decide ((2 : ℚ) ^ t.P ≤ (t.pm.getD 0 0 : ℚ) * expLow t.mu t.J t.P) &&
    decide (∀ n < t.pm.length - 1, t.pm.getD n 0 * t.m ≤ t.pm.getD (n + 1) 0 * ((n + 1) * 2 ^ 64)) &&
    decide (t.r < 1)

/-- Nonnegative, increasing and convex, with an extension slope at least the last increment. -/
def checkLeaf (tab : List ℚ) (J : ℚ) : Bool :=
  decide (2 ≤ tab.length) && decide (0 ≤ tab.getD 0 0) &&
    decide (∀ n < tab.length - 1, tab.getD n 0 ≤ tab.getD (n + 1) 0) &&
    decide (∀ n < tab.length - 2, 2 * tab.getD (n + 1) 0 ≤ tab.getD n 0 + tab.getD (n + 2) 0) &&
    decide (tab.getD (tab.length - 1) 0 - tab.getD (tab.length - 2) 0 ≤ J)

end FORS.Security.H0
