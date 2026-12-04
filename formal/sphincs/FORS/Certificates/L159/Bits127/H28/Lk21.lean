import FORS.Certificates.BuildLevels

/-! The certificate `s20h28_Lk21` (`Certificates/L159/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 28, layered (10 + 6 + 6 + 6), 21 FORS trees of height 11, 6,234,000,000 signatures, 127 bits. -/
def tab127_s20h28_Lk21 : PoisT := poisOf 428397217972224000009 220 150 255
    138286135045070384498104167811353605841012927915247601410

theorem tab127_s20h28_Lk21_ok : checkPT tab127_s20h28_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h28_Lk21_ok : checkRateD 160 28 28 6234000000 170141183460469231731687303715884105728 tab127_s20h28_Lk21 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h28_Lk21 : Opt := .F (buildOptD 160 28 28 21 11 tab127_s20h28_Lk21
    (1 / 3138550867693340381917894711603833208051177722232017256448) 55616901673978200338914614206599619962162034769920 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h28_Lk21_ok : checkOptD 160 28 28 21 11 tab127_s20h28_Lk21 small127_s20h28_Lk21 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h28_Lk21 : OptN := buildOptND 160 28 28 21 11 tab127_s20h28_Lk21

theorem near127_s20h28_Lk21_ok : checkOptN 28 21 11 tab127_s20h28_Lk21 near127_s20h28_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h28_Lk21 : ℚ := 3 / 2

theorem check127_s20h28_Lk21_ok : ForsPotential.checkSmallSD 160 80 28 28 11 6234000000 170141183460469231731687303715884105728 127 rho127_s20h28_Lk21 small127_s20h28_Lk21.cthr small127_s20h28_Lk21.B
    ((2 ^ 28 * near127_s20h28_Lk21.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
