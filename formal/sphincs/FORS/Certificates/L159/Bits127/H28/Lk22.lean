import FORS.Certificates.BuildLevels

/-! The certificate `s20h28_Lk22` (`Certificates/L159/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 28, layered (10 + 6 + 6 + 6), 22 FORS trees of height 10, 3,100,000,000 signatures, 127 bits. -/
def tab127_s20h28_Lk22 : PoisT := poisOf 213030377881600000009 220 119 255
    16262701241139441323111650148277441085164878770856818893016083

theorem tab127_s20h28_Lk22_ok : checkPT tab127_s20h28_Lk22 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h28_Lk22_ok : checkRateD 160 28 28 3100000000 170141183460469231731687303715884105728 tab127_s20h28_Lk22 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h28_Lk22 : Opt := .F (buildOptD 160 28 28 22 10 tab127_s20h28_Lk22
    (19951585 / 26328072917139296674479506920917608079723773850137277813577744384) 33070006425132495811798410059587334003968983433216 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h28_Lk22_ok : checkOptD 160 28 28 22 10 tab127_s20h28_Lk22 small127_s20h28_Lk22 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h28_Lk22 : OptN := buildOptND 160 28 28 22 10 tab127_s20h28_Lk22

theorem near127_s20h28_Lk22_ok : checkOptN 28 22 10 tab127_s20h28_Lk22 near127_s20h28_Lk22 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h28_Lk22 : ℚ := 3 / 2

theorem check127_s20h28_Lk22_ok : ForsPotential.checkSmallSD 160 80 28 28 10 3100000000 170141183460469231731687303715884105728 127 rho127_s20h28_Lk22 small127_s20h28_Lk22.cthr small127_s20h28_Lk22.B
    ((2 ^ 28 * near127_s20h28_Lk22.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
