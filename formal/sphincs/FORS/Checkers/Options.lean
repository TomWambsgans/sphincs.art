import FORS.CoverBound.IntTables

/-! **Checkers: the options of one Chernoff factor and of the split by big indices, the class law and the near options.** The definitions that the certificates (`Certificates/H*.lean`) evaluate with
`decide +kernel`, apart from the proofs: this module imports no proof of the security bound, so the
kernel checks of the certificates start early and run in parallel with the proofs. Each section names the
module that states and proves what its definitions mean; the names and the namespaces are the same. -/

set_option exponentiation.threshold 512

/-! ### From `CoverBound/HTermOption.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The per-index weight `2^-H` of the cover probability, `H` the total height. -/
def κQ (H : ℕ) : ℚ := 1 / 2 ^ H

/-- One option of the certificate. -/
structure OptF where
  c1 : ℚ
  θ : ℚ
  cthr : ℚ
  s : ℕ
  eC : ℚ
  A2 : ℚ
  gt : List ℚ
  Jg : ℚ
  ht : List ℚ
  Jh : ℚ
  Eg : ℚ
  Ee : ℚ
  B : ℚ

/-- The excess part bound at `n` from the moment tables. -/
def gBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (κQ H * (P1tab a).getD n 0 ^ k) (κQ H ^ 2 * (P2tab a).getD n 0 ^ k / (4 * o.c1))

/-- The Chernoff factor bound (minus one) at `n` from the moment tables. -/
def hBound (H k a : ℕ) (o : OptF) (n : ℕ) : ℚ :=
  min (o.eC - 1) (o.θ * κQ H * (P1tab a).getD n 0 ^ k + o.A2 * κQ H ^ 2 * (P2tab a).getD n 0 ^ k)

/-- The check of an option against a Poisson table, for subtree height `b`. -/
def checkOptF (H b k a : ℕ) (t : PoisT) (o : OptF) : Bool :=
  decide (0 < o.c1) && decide (0 < o.θ) && decide (0 ≤ o.cthr) && decide (o.θ * o.c1 < 2 ^ o.s) &&
    decide (expUp (o.θ * o.c1) o.s t.P ≤ o.eC) &&
    decide ((o.eC - 1 - o.θ * o.c1) / o.c1 ^ 2 ≤ o.A2) &&
    decide (t.n1 ≤ 255) && decide (o.gt.length = t.n1 + 1) && decide (o.ht.length = t.n1 + 1) &&
    checkLeaf o.gt o.Jg && checkLeaf o.ht o.Jh &&
    decide (∀ n < t.n1 + 1, gBound H k a o n ≤ o.gt.getD n 0) &&
    decide (∀ n < t.n1 + 1, hBound H k a o n ≤ o.ht.getD n 0) &&
    decide (κQ H ≤ o.gt.getD t.n1 0 + o.Jg) && decide (o.eC - 1 ≤ o.ht.getD t.n1 0 + o.Jh) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.gt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.gt.getD t.n1 0 / (1 - t.r) + o.Jg / (1 - t.r) ^ 2)) ≤ o.Eg) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.ht.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.ht.getD t.n1 0 / (1 - t.r) + o.Jh / (1 - t.r) ^ 2)) ≤ o.Ee) &&
    decide (2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B) &&
    decide (0 ≤ o.Eg) && decide (0 ≤ o.Ee)

end FORS.Security.H0

/-! ### From `CoverBound/ClassLaw.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The numerator over `A^n` of `q0`, all `n` leaves distinct: `A (A - 1) ⋯ (A - n + 1)`. -/
def lawW0 (a n : ℕ) : ℕ := (2 ^ a).descFactorial n

/-- The numerator over `A^n` of `q1`, exactly one repeat: `C(n, 2) A (A - 1) ⋯ (A - n + 2)`. -/
def lawW1 (a n : ℕ) : ℕ := n * (n - 1) / 2 * (2 ^ a).descFactorial (n - 1)

/-- The numerator over `A^n` of `q2`, more than one repeat. -/
def lawW2 (a n : ℕ) : ℕ := (2 ^ a) ^ n - lawW0 a n - lawW1 a n

/-- `C(n, r)` through factorials. -/
def chooseF (n r : ℕ) : ℕ := n.factorial / (r.factorial * (n - r).factorial)

/-- The numerator over `A^(n k)` of the weight of the class `(w, v)`. -/
def lawWt (k a n w v : ℕ) : ℕ :=
  chooseF k w * chooseF w v * lawW0 a n ^ (k - w) * lawW1 a n ^ (w - v) * lawW2 a n ^ v

/-- The numerator over `A^k` of the representative of the class `(w, v)`. -/
def lawY (k n w v : ℕ) : ℕ := n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v

/-- The classes `(w, v)`, `v ≤ w < T`. -/
def lawStates (T : ℕ) : List (ℕ × ℕ) :=
  (List.range T).flatMap fun w => (List.range (w + 1)).map fun v => (w, v)

/-- The numerator over `A^(n k)` of the total weight of the classes `w < T`. -/
def lawMass (k a n T : ℕ) : ℕ := ((lawStates T).map fun p => lawWt k a n p.1 p.2).sum

end FORS.Security.H0

/-! ### From `CoverBound/HTermOptionJ.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- Iterated squaring of a numerator over `2^P`, rounded up. -/
def sqUpN (P : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => sqUpN P s ((x * x + (2 ^ P - 1)) / 2 ^ P)

/-- The numerator over `2^P` of an upper bound of `e^(un / ud)`: `(1 - u / 2^s)^(-2^s)`, rounded up. -/
def expUpN (un ud s P : ℕ) : ℕ :=
  sqUpN P s ((2 ^ P * (2 ^ s * ud) + (2 ^ s * ud - un - 1)) / (2 ^ s * ud - un))

/-- The numerator over `2^P` of the bound of `e^u`. -/
def expQN (u : ℚ) (s P : ℕ) : ℕ := expUpN u.num.toNat u.den s P

/-- An option of the split by big indices: the cap `c1`, the Chernoff parameters `ths = [θ_0, …, θ_m]`,
the threshold `cthr`, `s` squarings for the exponentials, the big-index count `nb`, the counts `nx`
read through the class law with overflow `T`, and the bound `B`. -/
structure OptJ where
  c1 : ℚ
  ths : List ℚ
  cthr : ℚ
  s : ℕ
  nb : ℕ
  nx : List ℕ
  T : ℕ
  B : ℚ

end FORS.Security.H0

namespace FORS.Security.H0.OptJ

open FORS.Base.H0

/-- The index `m` of the last term. -/
def m (o : OptJ) : ℕ := o.ths.length - 1

/-- `θ_j`. -/
def θ (o : OptJ) (j : ℕ) : ℚ := o.ths.getD j 0

end FORS.Security.H0.OptJ

namespace FORS.Security.H0

open FORS.Base.H0

/-- `c2 = κ (nb / A)^k = nb^k / 2^(H + a k)`. -/
def c2Q (H k a nb : ℕ) : ℚ := ((nb ^ k : ℕ) : ℚ) / 2 ^ (H + a * k)

/-- The cap of the `j`-th term off the big set: `c2` for `j < m`, `c1` for `j = m`. -/
def capQ (H k a : ℕ) (o : OptJ) (j : ℕ) : ℚ := if j < o.m then c2Q H k a o.nb else o.c1

/-- The numerator over `2^P` of the bound of `e^{θ min(Y / 2^E, cap)}`. -/
def expAtN (θ cap : ℚ) (E Y s P : ℕ) : ℕ :=
  expUpN (θ.num.toNat * min (Y * cap.den) (cap.num.toNat * 2 ^ E)) (θ.den * 2 ^ E * cap.den) s P

/-- The weights of the classes times `f` at their representatives, plus the overflow: a numerator
over `A^(n k)`. -/
def lawSumN (k a n T : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((lawStates T).map fun p => lawWt k a n p.1 p.2 * f (lawY k n p.1 p.2)).sum +
    ((2 ^ a) ^ (n * k) - lawMass k a n T) * f (lawY k n T 0)

/-- The numerator over `2^191` of the class-law bound of `E[(y - c1)^+ | n]`. -/
def lawGN (H k a n T : ℕ) (c1 : ℚ) : ℕ :=
  cdiv (2 ^ 191 * lawSumN k a n T (fun Y => Y * c1.den - c1.num.toNat * 2 ^ (H + a * k)))
    ((2 ^ a) ^ (n * k) * (2 ^ (H + a * k) * c1.den))

/-- The numerator over `2^128` of the class-law bound of `E[e^{θ min(y, cap)} | n]`. -/
def lawEN (H k a n T s P : ℕ) (θ cap : ℚ) : ℕ :=
  cdiv (2 ^ 128 * lawSumN k a n T (fun Y => expAtN θ cap (H + a * k) Y s P)) ((2 ^ a) ^ (n * k) * 2 ^ P)

/-- The numerator over `2^191` of `ḡ(n)`: zero by the support bound, the class law on `nx`, the moment
tables elsewhere. -/
def gEntryJ (H k a : ℕ) (o : OptJ) (n : ℕ) : ℤ :=
  if n ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k) then 0
  else if n ∈ o.nx then (lawGN H k a n o.T o.c1 : ℤ)
  else min (cdivZ (((p1N a n ^ k : ℕ) : ℤ) * 2 ^ 191) (p2 (H + 128 * k)))
    (cdivZ (((p2N a n ^ k * o.c1.den : ℕ) : ℤ) * 2 ^ 191) (p2 (2 * H + 128 * k) * 4 * o.c1.num))

/-- The numerator over `2^P` of the bound of `e^{θ_j c1}`. -/
def eAN (o : OptJ) (P j : ℕ) : ℕ := expQN (o.θ j * o.c1) o.s P

/-- The numerator over `2^P` of the bound of `e^{θ_j cap_j}`. -/
def eHN (H k a : ℕ) (o : OptJ) (P j : ℕ) : ℕ := expQN (o.θ j * capQ H k a o j) o.s P

/-- The numerator over `2^128` of `e^{θ_j cap_j} - 1`, rounded up. -/
def eH1N (H k a : ℕ) (o : OptJ) (P j : ℕ) : ℕ := cdiv (2 ^ 128 * (eHN H k a o P j - 2 ^ P)) (2 ^ P)

/-- The cap of the quadratic bound at `n` views: `U(n) = n^k / 2^(H + a k)` (which bounds `y` there) if
`n ≥ 1` and it is below `cap_j`, else `cap_j`. -/
def zQ (H k a : ℕ) (o : OptJ) (j n : ℕ) : ℚ :=
  if 1 ≤ n ∧ c2Q H k a n < capQ H k a o j then c2Q H k a n else capQ H k a o j

/-- The quadratic coefficient `(e^{θ z} - 1 - θ z) / z^2` at `z = zQ`, rounded up. -/
def A2Jn (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℚ :=
  rup (((expQN (o.θ j * zQ H k a o j n) o.s P : ℚ) / 2 ^ P - 1 - o.θ j * zQ H k a o j n) / zQ H k a o j n ^ 2)
    (2 * 127 + 64)

/-- The numerator over `2^128` of `ā_j(n)`. -/
def aEntryJ (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℤ :=
  if n ≤ o.nb then 0
  else if n ∈ o.nx then (lawEN H k a n o.T o.s P (o.θ j) o.c1 : ℤ)
  else (cdiv (2 ^ 128 * eAN o P j) (2 ^ P) : ℤ)

/-- The numerator over `2^128` of `h̄_j(n) - 1`. -/
def hEntryJ (H k a : ℕ) (o : OptJ) (P j n : ℕ) : ℤ :=
  if j < o.m ∧ o.nb < n then (eH1N H k a o P j : ℤ)
  else if n ∈ o.nx then ((lawEN H k a n o.T o.s P (o.θ j) (capQ H k a o j) - 2 ^ 128 : ℕ) : ℤ)
  else min (eH1N H k a o P j : ℤ)
    (cdivZ (((o.θ j).num * (A2Jn H k a o P j n).den * ((p1N a n ^ k : ℕ) : ℤ) * p2 H +
      (A2Jn H k a o P j n).num * (o.θ j).den * ((p2N a n ^ k : ℕ) : ℤ)) * 2 ^ 128)
      ((o.θ j).den * (A2Jn H k a o P j n).den * p2 (2 * H + 128 * k)))

/-- A table of numerators over `n ≤ n1`, made convex. -/
def tabJ (n1 : ℕ) (f : ℕ → ℤ) : List ℤ := convexZ ((List.range (n1 + 1)).map f)

/-- `ḡ` (numerators over `2^191`). -/
def gkJ (H k a : ℕ) (t : PoisT) (o : OptJ) : List ℤ := tabJ t.n1 (gEntryJ H k a o)

def gtJ (H k a : ℕ) (t : PoisT) (o : OptJ) : List ℚ := overP 191 (gkJ H k a t o)

def JgJ (H k a : ℕ) (t : PoisT) (o : OptJ) : ℚ := leafJ t.n1 (gtJ H k a t o) (κQ H)

def EgJ (H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (meanZ t 191 (gkJ H k a t o) (JgJ H k a t o)) (64 + 127 + 2 * b)

/-- `ā_j` (numerators over `2^128`). -/
def akJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℤ := tabJ t.n1 (aEntryJ H k a o t.P j)

def atJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℚ := overP 128 (akJ H k a t o j)

def JaJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  leafJ t.n1 (atJ H k a t o j) ((eAN o t.P j : ℚ) / 2 ^ t.P)

def EaJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  rup (meanZ t 128 (akJ H k a t o j) (JaJ H k a t o j)) (64 + 2 * b)

/-- `h̄_j - 1` (numerators over `2^128`). -/
def hkJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℤ := tabJ t.n1 (hEntryJ H k a o t.P j)

def htJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : List ℚ := overP 128 (hkJ H k a t o j)

def JhJ (H k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  leafJ t.n1 (htJ H k a t o j) ((eHN H k a o t.P j : ℚ) / 2 ^ t.P - 1)

def EhJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  rup (meanZ t 128 (hkJ H k a t o j) (JhJ H k a t o j)) (64 + 2 * b)

/-- The lower bound of `e^{θ_j cthr}` (`expLow`, in integers). -/
def expLowJ (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  (expLowN (o.θ j * o.cthr).num.toNat (o.θ j * o.cthr).den t.P t.J 0 (2 ^ t.P) 0 : ℚ) / 2 ^ t.P

/-- The `j`-th term: `C(L, j) E[ā_j]^j E[h̄_j]^L e^{-θ_j cthr} / (e θ_j)`, `L = 2^b`. -/
def termJ (H b k a : ℕ) (t : PoisT) (o : OptJ) (j : ℕ) : ℚ :=
  (((2 ^ b).descFactorial j / j.factorial : ℕ) : ℚ) * EaJ H b k a t o j ^ j * sqUp t.P b (1 + EhJ H b k a t o j) /
    (expLowJ t o j * eLowQ * o.θ j)

/-- The bound of the option. -/
def BJ (H b k a : ℕ) (t : PoisT) (o : OptJ) : ℚ :=
  rup (2 ^ b * EgJ H b k a t o + ((List.range (o.m + 1)).map (termJ H b k a t o)).sum) (64 + 127)

/-- The conditions on the scalars and the signs of the tables and of the means. -/
def okJ (H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  decide (0 < o.c1) && decide (1 ≤ o.ths.length) &&
    decide (∀ j < o.m + 1, 0 < o.θ j ∧ o.θ j * o.c1 < 2 ^ o.s) &&
    decide (0 ≤ o.cthr) && decide (1 ≤ o.nb) &&
    decide (o.nb ^ k * o.c1.den ≤ o.c1.num.toNat * 2 ^ (H + a * k)) &&
    decide (o.T ≤ k) && decide (∀ n ∈ o.nx, 2 ≤ n) && decide (1 ≤ t.n1) && decide (t.n1 ≤ 255) &&
    decide (0 ≤ (gtJ H k a t o).getD 0 0) &&
    decide (∀ j < o.m + 1, 0 ≤ (atJ H k a t o j).getD 0 0 ∧ 0 ≤ (htJ H k a t o j).getD 0 0) &&
    decide (0 ≤ EgJ H b k a t o) && decide (∀ j < o.m + 1, 0 ≤ EaJ H b k a t o j ∧ 0 ≤ EhJ H b k a t o j)

/-- The check of an option against a Poisson table, for subtree height `b`. -/
def checkOptJ (H b k a : ℕ) (t : PoisT) (o : OptJ) : Bool :=
  okJ H b k a t o && decide (BJ H b k a t o ≤ o.B)

/-- An option of either kind: the option of one Chernoff factor (`OptF`, `CoverBound/HTermOption.lean`)
or of the split by big indices (`OptJ`). -/
inductive Opt where
  | F (o : OptF)
  | J (o : OptJ)

end FORS.Security.H0

namespace FORS.Security.H0.Opt

open FORS.Base.H0

/-- The threshold of an option. -/
def cthr : Opt → ℚ
  | .F o => o.cthr
  | .J o => o.cthr

/-- The bound of an option. -/
def B : Opt → ℚ
  | .F o => o.B
  | .J o => o.B

end FORS.Security.H0.Opt

namespace FORS.Security.H0

open FORS.Base.H0

/-- The check of an option of either kind. -/
def checkOpt (H b k a : ℕ) (t : PoisT) : Opt → Bool
  | .F o => checkOptF H b k a t o
  | .J o => checkOptJ H b k a t o

end FORS.Security.H0

/-! ### From `CoverBound/NearOption.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- The near bound at `n` from the moment table: the free tree contributes a factor one. -/
def nBound (H k a n : ℕ) : ℚ := k * κQ H * (P1tab a).getD n 0 ^ (k - 1)

/-- A near certificate: the table, its extension slope, and its Poisson mean. -/
structure OptN where
  nt : List ℚ
  Jn : ℚ
  En : ℚ

/-- The check of a near certificate against a Poisson table. -/
def checkOptN (H k a : ℕ) (t : PoisT) (o : OptN) : Bool :=
  decide (t.n1 ≤ 255) && decide (o.nt.length = t.n1 + 1) && checkLeaf o.nt o.Jn &&
    decide (∀ n < t.n1 + 1, nBound H k a n ≤ o.nt.getD n 0) &&
    decide ((k : ℚ) * κQ H ≤ o.nt.getD t.n1 0 + o.Jn) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.nt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.nt.getD t.n1 0 / (1 - t.r) + o.Jn / (1 - t.r) ^ 2)) ≤ o.En)

end FORS.Security.H0

/-! ### From `CoverBound/NearOptionB.lean` -/

namespace FORS.Security.H0

open FORS.Base.H0

/-- A near option at a baseline: the cap `c1`, the Chernoff parameter `θ`, the threshold `cthr`,
`s` squarings for `eC ≥ e^{θ c1}`, the leaf tables `ḡ`, `h̄ - 1` with their slopes and Poisson
means, and the bound `B`. -/
structure OptNB where
  c1 : ℚ
  θ : ℚ
  cthr : ℚ
  s : ℕ
  eC : ℚ
  gt : List ℚ
  Jg : ℚ
  ht : List ℚ
  Jh : ℚ
  Eg : ℚ
  Ee : ℚ
  B : ℚ

/-- The support bound of the near value at an index with `n` views: `k 2^-H (min(n, A) / A)^(k-1)`. -/
def UNQ (H k a n : ℕ) : ℚ := k * κQ H * (((min n (2 ^ a) : ℕ) : ℚ) / 2 ^ a) ^ (k - 1)

/-- The excess part bound at `n`. -/
def gNB (H k a : ℕ) (o : OptNB) (n : ℕ) : ℚ :=
  if UNQ H k a n ≤ o.c1 then 0 else nBound H k a n * (1 - o.c1 / UNQ H k a n)

/-- The chord slope of the capped exponential on `[0, UN(n)]`. -/
def slNB (H k a P : ℕ) (o : OptNB) (n : ℕ) : ℚ :=
  if o.c1 ≤ UNQ H k a n then (o.eC - 1) / o.c1 else (expUp (o.θ * UNQ H k a n) o.s P - 1) / UNQ H k a n

/-- The Chernoff factor bound (minus one) at `n`. -/
def hNB (H k a P : ℕ) (o : OptNB) (n : ℕ) : ℚ := min (o.eC - 1) (nBound H k a n * slNB H k a P o n)

/-- The Poisson mean of a leaf table with its linear extension, as `checkOptF` reads it. -/
def meanNB (t : PoisT) (tab : List ℚ) (J : ℚ) : ℚ :=
  ((List.range (t.n1 + 1)).map fun n => t.pb n * tab.getD n 0).sum +
    t.pb (t.n1 + 1) * (tab.getD t.n1 0 / (1 - t.r) + J / (1 - t.r) ^ 2)

/-- **The check of a near option** against a Poisson table, for subtree height `b`. -/
def checkOptNB (H b k a : ℕ) (t : PoisT) (o : OptNB) : Bool :=
  decide (0 < o.c1) && decide (0 < o.θ) && decide (0 ≤ o.cthr) && decide (o.θ * o.c1 < 2 ^ o.s) &&
    decide (expUp (o.θ * o.c1) o.s t.P ≤ o.eC) &&
    decide (t.n1 ≤ 255) && decide (o.gt.length = t.n1 + 1) && decide (o.ht.length = t.n1 + 1) &&
    checkLeaf o.gt o.Jg && checkLeaf o.ht o.Jh &&
    decide (∀ n < t.n1 + 1, gNB H k a o n ≤ o.gt.getD n 0) &&
    decide (∀ n < t.n1 + 1, hNB H k a t.P o n ≤ o.ht.getD n 0) &&
    decide ((k : ℚ) * κQ H ≤ o.gt.getD t.n1 0 + o.Jg) && decide (o.eC - 1 ≤ o.ht.getD t.n1 0 + o.Jh) &&
    decide (meanNB t o.gt o.Jg ≤ o.Eg) && decide (meanNB t o.ht o.Jh ≤ o.Ee) &&
    decide (2 ^ b * o.Eg + sqUp t.P b (1 + o.Ee) / (expLow (o.θ * o.cthr) t.J t.P * eLowQ * o.θ) ≤ o.B) &&
    decide (0 ≤ o.Eg) && decide (0 ≤ o.Ee)

/-- The loop of `convexNB`: each entry raised to at least the line through the two before it. -/
def convexGoNB : ℚ → ℚ → List ℚ → List ℚ
  | _, _, [] => []
  | a, b, x :: xs => max x (2 * b - a) :: convexGoNB b (max x (2 * b - a)) xs

/-- The least convex increasing list above a list (from the left). -/
def convexNB : List ℚ → List ℚ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => x :: max y x :: convexGoNB x (max y x) xs

/-- The extension slope of a leaf table with cap `cap`. -/
def leafJNB (n1 : ℕ) (tab : List ℚ) (cap : ℚ) : ℚ :=
  max (max (tab.getD n1 0 - tab.getD (n1 - 1) 0) (cap - tab.getD n1 0)) 0

/-- **The option with cap `c1`, Chernoff parameter `θ`, `s` squarings and threshold `cthr`**
(`fill_optNB` of `scripts/fors_sw_near.py`). -/
def buildOptNB (H b k a : ℕ) (t : PoisT) (c1 θ : ℚ) (s : ℕ) (cthr : ℚ) : OptNB :=
  let eC := expUp (θ * c1) s t.P
  let o0 : OptNB := ⟨c1, θ, cthr, s, eC, [], 0, [], 0, 0, 0, 0⟩
  let gt := convexNB ((List.range (t.n1 + 1)).map fun n => rup (gNB H k a o0 n) (64 + 127))
  let ht := convexNB ((List.range (t.n1 + 1)).map fun n => rup (hNB H k a t.P o0 n) (64 + 64))
  let Jg := leafJNB t.n1 gt ((k : ℚ) * κQ H)
  let Jh := leafJNB t.n1 ht (eC - 1)
  let Eg := rup (meanNB t gt Jg) (64 + 127 + 2 * b)
  let Ee := rup (meanNB t ht Jh) (64 + 2 * b)
  let B := rup (2 ^ b * Eg + sqUp t.P b (1 + Ee) / (expLow (θ * cthr) t.J t.P * eLowQ * θ)) (64 + 127)
  ⟨c1, θ, cthr, s, eC, gt, Jg, ht, Jh, Eg, Ee, B⟩

end FORS.Security.H0
