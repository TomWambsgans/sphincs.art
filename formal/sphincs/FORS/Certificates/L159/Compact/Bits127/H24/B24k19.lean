import FORS.Certificates.BuildLevels

/-! The certificate `c20h24_b24k19` (`Certificates/L159/Compact/Bits127/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 24, full key, 19 FORS trees of height 12, 543,500,000 signatures, 127 bits. -/
def tab127_c20h24_b24k19 : PoisT := poisOf 597584569696256000129 220 172 255
    14373921317235208649004809478945790155560989418418688

theorem tab127_c20h24_b24k19_ok : checkPT tab127_c20h24_b24k19 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h24_b24k19_ok : checkRateD 160 24 24 543500000 170141183460469231731687303715884105728 tab127_c20h24_b24k19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h24_b24k19 : Opt := .F (buildOptD 160 24 24 19 12 tab127_c20h24_b24k19
    (19951585 / 6582018229284824168619876730229402019930943462534319453394436096) 33070006425132495811798410059587334003968983433216 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h24_b24k19_ok : checkOptD 160 24 24 19 12 tab127_c20h24_b24k19 small127_c20h24_b24k19 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h24_b24k19 : OptN := buildOptND 160 24 24 19 12 tab127_c20h24_b24k19

theorem near127_c20h24_b24k19_ok : checkOptN 24 19 12 tab127_c20h24_b24k19 near127_c20h24_b24k19 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h24_b24k19 : ℚ := 3 / 2

theorem check127_c20h24_b24k19_ok : ForsPotential.checkSmallSD 160 40 24 24 12 543500000 170141183460469231731687303715884105728 127 rho127_c20h24_b24k19 small127_c20h24_b24k19.cthr small127_c20h24_b24k19.B
    ((2 ^ 24 * near127_c20h24_b24k19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
