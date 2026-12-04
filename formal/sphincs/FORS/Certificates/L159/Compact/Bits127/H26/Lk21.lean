import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_Lk21` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, layered (12 + 7 + 7), 21 FORS trees of height 11, 1,558,000,000 signatures, 127 bits. -/
def tab127_c20h26_Lk21 : PoisT := poisOf 428259779018752000033 220 150 255
    139320294801021219197053982033488758840912824487960395253

theorem tab127_c20h26_Lk21_ok : checkPT tab127_c20h26_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_Lk21_ok : checkRateD 160 26 26 1558000000 170141183460469231731687303715884105728 tab127_c20h26_Lk21 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_Lk21 : Opt := .F (buildOptD 160 26 26 21 11 tab127_c20h26_Lk21
    (1 / 784637716923335095479473677900958302012794430558004314112) 55616901673978200338914614206599619962162034769920 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_Lk21_ok : checkOptD 160 26 26 21 11 tab127_c20h26_Lk21 small127_c20h26_Lk21 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_Lk21 : OptN := buildOptND 160 26 26 21 11 tab127_c20h26_Lk21

theorem near127_c20h26_Lk21_ok : checkOptN 26 21 11 tab127_c20h26_Lk21 near127_c20h26_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_Lk21 : ℚ := 3 / 2

theorem check127_c20h26_Lk21_ok : ForsPotential.checkSmallSD 160 40 26 26 11 1558000000 170141183460469231731687303715884105728 127 rho127_c20h26_Lk21 small127_c20h26_Lk21.cthr small127_c20h26_Lk21.B
    ((2 ^ 26 * near127_c20h26_Lk21.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
