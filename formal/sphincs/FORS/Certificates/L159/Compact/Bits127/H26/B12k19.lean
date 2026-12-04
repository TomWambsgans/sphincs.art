import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_b12k19` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, kept subtree height 12, 19 FORS trees of height 12, 241,000 signatures, 127 bits. -/
def tab127_c20h26_b12k19 : PoisT := poisOf 1085367510196290584545 220 226 255
    47165866868514435995468113846032575749847

theorem tab127_c20h26_b12k19_ok : checkPT tab127_c20h26_b12k19 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_b12k19_ok : checkRateD 160 26 12 241000 170141183460469231731687303715884105728 tab127_c20h26_b12k19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_b12k19 : Opt := .F (buildOptD 160 26 12 19 12 tab127_c20h26_b12k19
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 1569275433846670190958947355801916604025588861116008628224 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_b12k19_ok : checkOptD 160 26 12 19 12 tab127_c20h26_b12k19 small127_c20h26_b12k19 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_b12k19 : OptN := buildOptND 160 26 12 19 12 tab127_c20h26_b12k19

theorem near127_c20h26_b12k19_ok : checkOptN 26 19 12 tab127_c20h26_b12k19 near127_c20h26_b12k19 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_b12k19 : ℚ := 3 / 2

theorem check127_c20h26_b12k19_ok : ForsPotential.checkSmallSD 160 40 26 12 12 241000 170141183460469231731687303715884105728 127 rho127_c20h26_b12k19 small127_c20h26_b12k19.cthr small127_c20h26_b12k19.B
    ((2 ^ 12 * near127_c20h26_b12k19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
