import FORS.Certificates.BuildLevels

/-! The certificate `s20h26_b26k32` (`Certificates/L159/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 26, full key, 32 FORS trees of height 10, 3,679,000,000 signatures, 127 bits. -/
def tab127_s20h26_b26k32 : PoisT := poisOf 1011275819646976000033 220 218 255
    2618060523060219402213385645801791125052574

theorem tab127_s20h26_b26k32_ok : checkPT tab127_s20h26_b26k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h26_b26k32_ok : checkRateD 160 26 26 3679000000 170141183460469231731687303715884105728 tab127_s20h26_b26k32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h26_b26k32 : Opt := .F (buildOptD 160 26 26 32 10 tab127_s20h26_b26k32
    (11863283 / 13164036458569648337239753460458804039861886925068638906788872192) 111233803347956400677829228413199239924324069539840 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h26_b26k32_ok : checkOptD 160 26 26 32 10 tab127_s20h26_b26k32 small127_s20h26_b26k32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h26_b26k32 : OptN := buildOptND 160 26 26 32 10 tab127_s20h26_b26k32

theorem near127_s20h26_b26k32_ok : checkOptN 26 32 10 tab127_s20h26_b26k32 near127_s20h26_b26k32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h26_b26k32 : ℚ := 3 / 2

theorem check127_s20h26_b26k32_ok : ForsPotential.checkSmallSD 160 80 26 26 10 3679000000 170141183460469231731687303715884105728 127 rho127_s20h26_b26k32 small127_s20h26_b26k32.cthr small127_s20h26_b26k32.B
    ((2 ^ 26 * near127_s20h26_b26k32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
