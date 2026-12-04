import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_b26k19` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, full key, 19 FORS trees of height 12, 2,174,000,000 signatures, 127 bits. -/
def tab127_c20h26_b26k19 : PoisT := poisOf 597584569696256000033 220 172 255
    14373921317235208723809145731499950921645720972025707

theorem tab127_c20h26_b26k19_ok : checkPT tab127_c20h26_b26k19 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_b26k19_ok : checkRateD 160 26 26 2174000000 170141183460469231731687303715884105728 tab127_c20h26_b26k19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_b26k19 : Opt := .F (buildOptD 160 26 26 19 12 tab127_c20h26_b26k19
    (19951585 / 26328072917139296674479506920917608079723773850137277813577744384) 33070006425132495811798410059587334003968983433216 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_b26k19_ok : checkOptD 160 26 26 19 12 tab127_c20h26_b26k19 small127_c20h26_b26k19 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_b26k19 : OptN := buildOptND 160 26 26 19 12 tab127_c20h26_b26k19

theorem near127_c20h26_b26k19_ok : checkOptN 26 19 12 tab127_c20h26_b26k19 near127_c20h26_b26k19 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_b26k19 : ℚ := 3 / 2

theorem check127_c20h26_b26k19_ok : ForsPotential.checkSmallSD 160 40 26 26 12 2174000000 170141183460469231731687303715884105728 127 rho127_c20h26_b26k19 small127_c20h26_b26k19.cthr small127_c20h26_b26k19.B
    ((2 ^ 26 * near127_c20h26_b26k19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
