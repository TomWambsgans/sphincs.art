import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_Lk19` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, layered (12 + 7 + 7), 19 FORS trees of height 11, 894,200,000 signatures, 127 bits. -/
def tab127_c20h26_Lk19 : PoisT := poisOf 245795824389324800033 220 124 255
    2752902484537654604906842060254639718801139103798499755374323

theorem tab127_c20h26_Lk19_ok : checkPT tab127_c20h26_Lk19 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_Lk19_ok : checkRateD 160 26 26 894200000 170141183460469231731687303715884105728 tab127_c20h26_Lk19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_Lk19 : Opt := .F (buildOptD 160 26 26 19 11 tab127_c20h26_Lk19
    (11863283 / 6582018229284824168619876730229402019930943462534319453394436096) 55616901673978200338914614206599619962162034769920 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_Lk19_ok : checkOptD 160 26 26 19 11 tab127_c20h26_Lk19 small127_c20h26_Lk19 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_Lk19 : OptN := buildOptND 160 26 26 19 11 tab127_c20h26_Lk19

theorem near127_c20h26_Lk19_ok : checkOptN 26 19 11 tab127_c20h26_Lk19 near127_c20h26_Lk19 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_Lk19 : ℚ := 3 / 2

theorem check127_c20h26_Lk19_ok : ForsPotential.checkSmallSD 160 40 26 26 11 894200000 170141183460469231731687303715884105728 127 rho127_c20h26_Lk19 small127_c20h26_Lk19.cthr small127_c20h26_Lk19.B
    ((2 ^ 26 * near127_c20h26_Lk19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
