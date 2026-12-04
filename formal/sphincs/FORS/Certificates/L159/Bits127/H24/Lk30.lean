import FORS.Certificates.BuildLevels

/-! The certificate `s20h24_Lk30` (`Certificates/L159/Bits127/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 24, layered (10 + 7 + 7), 30 FORS trees of height 9, 298,300,000 signatures, 127 bits. -/
def tab127_s20h24_Lk30 : PoisT := poisOf 327984318565580800129 220 136 255
    31975304997020424579411133201329426203900108082050677976256

theorem tab127_s20h24_Lk30_ok : checkPT tab127_s20h24_Lk30 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h24_Lk30_ok : checkRateD 160 24 24 298300000 170141183460469231731687303715884105728 tab127_s20h24_Lk30 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h24_Lk30 : Opt := .F (buildOptD 160 24 24 30 9 tab127_s20h24_Lk30
    (19951585 / 1645504557321206042154969182557350504982735865633579863348609024) 33070006425132495811798410059587334003968983433216 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h24_Lk30_ok : checkOptD 160 24 24 30 9 tab127_s20h24_Lk30 small127_s20h24_Lk30 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h24_Lk30 : OptN := buildOptND 160 24 24 30 9 tab127_s20h24_Lk30

theorem near127_s20h24_Lk30_ok : checkOptN 24 30 9 tab127_s20h24_Lk30 near127_s20h24_Lk30 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h24_Lk30 : ℚ := 3 / 2

theorem check127_s20h24_Lk30_ok : ForsPotential.checkSmallSD 160 80 24 24 9 298300000 170141183460469231731687303715884105728 127 rho127_s20h24_Lk30 small127_s20h24_Lk30.cthr small127_s20h24_Lk30.B
    ((2 ^ 24 * near127_s20h24_Lk30.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
