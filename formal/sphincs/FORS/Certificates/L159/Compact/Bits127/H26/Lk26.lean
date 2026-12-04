import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_Lk26` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, layered (12 + 7 + 7), 26 FORS trees of height 11, 4,008,000,000 signatures, 127 bits. -/
def tab127_c20h26_Lk26 : PoisT := poisOf 1101710651031552000033 220 227 255
    19447276440214799307650102636795680261031

theorem tab127_c20h26_Lk26_ok : checkPT tab127_c20h26_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_Lk26_ok : checkRateD 160 26 26 4008000000 170141183460469231731687303715884105728 tab127_c20h26_Lk26 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_Lk26 : Opt := .F (buildOptD 160 26 26 26 11 tab127_c20h26_Lk26
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 95780971304118053647396689196894323976171195136475136 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_Lk26_ok : checkOptD 160 26 26 26 11 tab127_c20h26_Lk26 small127_c20h26_Lk26 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_Lk26 : OptN := buildOptND 160 26 26 26 11 tab127_c20h26_Lk26

theorem near127_c20h26_Lk26_ok : checkOptN 26 26 11 tab127_c20h26_Lk26 near127_c20h26_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_Lk26 : ℚ := 3 / 2

theorem check127_c20h26_Lk26_ok : ForsPotential.checkSmallSD 160 40 26 26 11 4008000000 170141183460469231731687303715884105728 127 rho127_c20h26_Lk26 small127_c20h26_Lk26.cthr small127_c20h26_Lk26.B
    ((2 ^ 26 * near127_c20h26_Lk26.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
