import FORS.Certificates.BuildLevels

/-! The certificate `c20h28_b28k22` (`Certificates/L159/Compact/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 28, full key, 22 FORS trees of height 12, 17,770,000,000 signatures, 127 bits. -/
def tab127_c20h28_b28k22 : PoisT := poisOf 1221145101598720000009 220 240 255
    29991312960145866957620107077032624024

theorem tab127_c20h28_b28k22_ok : checkPT tab127_c20h28_b28k22 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h28_b28k22_ok : checkRateD 160 28 28 17770000000 170141183460469231731687303715884105728 tab127_c20h28_b28k22 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h28_b28k22 : Opt := .F (buildOptD 160 28 28 22 12 tab127_c20h28_b28k22
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 23945242826029513411849172299223580994042798784118784 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h28_b28k22_ok : checkOptD 160 28 28 22 12 tab127_c20h28_b28k22 small127_c20h28_b28k22 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h28_b28k22 : OptN := buildOptND 160 28 28 22 12 tab127_c20h28_b28k22

theorem near127_c20h28_b28k22_ok : checkOptN 28 22 12 tab127_c20h28_b28k22 near127_c20h28_b28k22 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h28_b28k22 : ℚ := 3 / 2

theorem check127_c20h28_b28k22_ok : ForsPotential.checkSmallSD 160 40 28 28 12 17770000000 170141183460469231731687303715884105728 127 rho127_c20h28_b28k22 small127_c20h28_b28k22.cthr small127_c20h28_b28k22.B
    ((2 ^ 28 * near127_c20h28_b28k22.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
