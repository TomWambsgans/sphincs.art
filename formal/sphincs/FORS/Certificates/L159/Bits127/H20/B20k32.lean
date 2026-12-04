import FORS.Certificates.BuildLevels

/-! The certificate `s20h20_b20k32` (`Certificates/L159/Bits127/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 20, full key, 32 FORS trees of height 10, 57,490,000 signatures, 127 bits. -/
def tab127_s20h20_b20k32 : PoisT := poisOf 1011374775693475842049 220 218 255
    2604053754657085854963172972474318700240060

theorem tab127_s20h20_b20k32_ok : checkPT tab127_s20h20_b20k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h20_b20k32_ok : checkRateD 160 20 20 57490000 170141183460469231731687303715884105728 tab127_s20h20_b20k32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h20_b20k32 : Opt := .F (buildOptD 160 20 20 32 10 tab127_s20h20_b20k32
    (11863283 / 205688069665150755269371147819668813122841983204197482918576128) 111233803347956400677829228413199239924324069539840 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h20_b20k32_ok : checkOptD 160 20 20 32 10 tab127_s20h20_b20k32 small127_s20h20_b20k32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h20_b20k32 : OptN := buildOptND 160 20 20 32 10 tab127_s20h20_b20k32

theorem near127_s20h20_b20k32_ok : checkOptN 20 32 10 tab127_s20h20_b20k32 near127_s20h20_b20k32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h20_b20k32 : ℚ := 3 / 2

theorem check127_s20h20_b20k32_ok : ForsPotential.checkSmallSD 160 80 20 20 10 57490000 170141183460469231731687303715884105728 127 rho127_s20h20_b20k32 small127_s20h20_b20k32.cthr small127_s20h20_b20k32.B
    ((2 ^ 20 * near127_s20h20_b20k32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
