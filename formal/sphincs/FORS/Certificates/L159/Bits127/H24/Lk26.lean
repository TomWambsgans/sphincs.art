import FORS.Certificates.BuildLevels

/-! The certificate `s20h24_Lk26` (`Certificates/L159/Bits127/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 24, layered (10 + 7 + 7), 26 FORS trees of height 9, 160,500,000 signatures, 127 bits. -/
def tab127_s20h24_Lk26 : PoisT := poisOf 176471616258048000129 220 112 255
    118005195964660453762560740749958929376110319358870151232787849

theorem tab127_s20h24_Lk26_ok : checkPT tab127_s20h24_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h24_Lk26_ok : checkRateD 160 24 24 160500000 170141183460469231731687303715884105728 tab127_s20h24_Lk26 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h24_Lk26 : Opt := .F (buildOptD 160 24 24 26 9 tab127_s20h24_Lk26
    (11863283 / 822752278660603021077484591278675252491367932816789931674304512) 27808450836989100169457307103299809981081017384960 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h24_Lk26_ok : checkOptD 160 24 24 26 9 tab127_s20h24_Lk26 small127_s20h24_Lk26 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h24_Lk26 : OptN := buildOptND 160 24 24 26 9 tab127_s20h24_Lk26

theorem near127_s20h24_Lk26_ok : checkOptN 24 26 9 tab127_s20h24_Lk26 near127_s20h24_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h24_Lk26 : ℚ := 3 / 2

theorem check127_s20h24_Lk26_ok : ForsPotential.checkSmallSD 160 80 24 24 9 160500000 170141183460469231731687303715884105728 127 rho127_s20h24_Lk26 small127_s20h24_Lk26.cthr small127_s20h24_Lk26.B
    ((2 ^ 24 * near127_s20h24_Lk26.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
