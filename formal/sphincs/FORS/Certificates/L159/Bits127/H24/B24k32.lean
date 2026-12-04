import FORS.Certificates.BuildLevels

/-! The certificate `s20h24_b24k32` (`Certificates/L159/Bits127/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 24, full key, 32 FORS trees of height 10, 919,800,000 signatures, 127 bits. -/
def tab127_s20h24_b24k32 : PoisT := poisOf 1011330795228364800129 220 218 255
    2610269709669321813954505709622613239894407

theorem tab127_s20h24_b24k32_ok : checkPT tab127_s20h24_b24k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h24_b24k32_ok : checkRateD 160 24 24 919800000 170141183460469231731687303715884105728 tab127_s20h24_b24k32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h24_b24k32 : Opt := .F (buildOptD 160 24 24 32 10 tab127_s20h24_b24k32
    (11863283 / 3291009114642412084309938365114701009965471731267159726697218048) 111233803347956400677829228413199239924324069539840 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h24_b24k32_ok : checkOptD 160 24 24 32 10 tab127_s20h24_b24k32 small127_s20h24_b24k32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h24_b24k32 : OptN := buildOptND 160 24 24 32 10 tab127_s20h24_b24k32

theorem near127_s20h24_b24k32_ok : checkOptN 24 32 10 tab127_s20h24_b24k32 near127_s20h24_b24k32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h24_b24k32 : ℚ := 3 / 2

theorem check127_s20h24_b24k32_ok : ForsPotential.checkSmallSD 160 80 24 24 10 919800000 170141183460469231731687303715884105728 127 rho127_s20h24_b24k32 small127_s20h24_b24k32.cthr small127_s20h24_b24k32.B
    ((2 ^ 24 * near127_s20h24_b24k32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
