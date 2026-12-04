import FORS.Certificates.BuildLevels

/-! The certificate `s20h28_b12k32` (`Certificates/L159/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 159 bits, height 28, kept subtree height 12, 32 FORS trees of height 10, 343,100 signatures, 127 bits. -/
def tab127_s20h28_b12k32 : PoisT := poisOf 1545185032150818226169 220 271 255
    704813884856550765675328583836

theorem tab127_s20h28_b12k32_ok : checkPT tab127_s20h28_b12k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_s20h28_b12k32_ok : checkRateD 160 28 12 343100 170141183460469231731687303715884105728 tab127_s20h28_b12k32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_s20h28_b12k32 : Opt := .F (buildOptD 160 28 12 32 10 tab127_s20h28_b12k32
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 1569275433846670190958947355801916604025588861116008628224 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_s20h28_b12k32_ok : checkOptD 160 28 12 32 10 tab127_s20h28_b12k32 small127_s20h28_b12k32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_s20h28_b12k32 : OptN := buildOptND 160 28 12 32 10 tab127_s20h28_b12k32

theorem near127_s20h28_b12k32_ok : checkOptN 28 32 10 tab127_s20h28_b12k32 near127_s20h28_b12k32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_s20h28_b12k32 : ℚ := 3 / 2

theorem check127_s20h28_b12k32_ok : ForsPotential.checkSmallSD 160 80 28 12 10 343100 170141183460469231731687303715884105728 127 rho127_s20h28_b12k32 small127_s20h28_b12k32.cthr small127_s20h28_b12k32.B
    ((2 ^ 12 * near127_s20h28_b12k32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
