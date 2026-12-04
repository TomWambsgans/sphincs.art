import FORS.Certificates.BuildLevels

/-! The certificate `s20h24_b12k32` (`Certificates/L159/Bits127/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 24, kept subtree height 12, 32 FORS trees of height 10, 309,000 signatures, 127 bits. -/
def tab127_s20h24_b12k32 : PoisT := poisOf 1391612284857484312449 220 257 255
    2908444869950731048148384291593134

theorem tab127_s20h24_b12k32_ok : checkPT tab127_s20h24_b12k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h24_b12k32_ok : checkRateD 160 24 12 309000 170141183460469231731687303715884105728 tab127_s20h24_b12k32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h24_b12k32 : Opt := .F (buildOptD 160 24 12 32 10 tab127_s20h24_b12k32
    (14107901 / 1606938044258990275541962092341162602522202993782792835301376) 23384026197294446691258957323460528314494920687616 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h24_b12k32_ok : checkOptD 160 24 12 32 10 tab127_s20h24_b12k32 small127_s20h24_b12k32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h24_b12k32 : OptN := buildOptND 160 24 12 32 10 tab127_s20h24_b12k32

theorem near127_s20h24_b12k32_ok : checkOptN 24 32 10 tab127_s20h24_b12k32 near127_s20h24_b12k32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h24_b12k32 : ℚ := 3 / 2

theorem check127_s20h24_b12k32_ok : ForsPotential.checkSmallSD 160 80 24 12 10 309000 170141183460469231731687303715884105728 127 rho127_s20h24_b12k32 small127_s20h24_b12k32.cthr small127_s20h24_b12k32.B
    ((2 ^ 12 * near127_s20h24_b12k32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
