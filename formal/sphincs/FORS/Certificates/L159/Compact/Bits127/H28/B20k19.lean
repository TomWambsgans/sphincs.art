import FORS.Certificates.BuildLevels

/-! The certificate `c20h28_b20k19` (`Certificates/L159/Compact/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 28, kept subtree height 20, 19 FORS trees of height 12, 47,990,000 signatures, 127 bits. -/
def tab127_c20h28_b20k19 : PoisT := poisOf 844249008271523844089 220 200 255
    22403564913445350005065594877749753091430931741

theorem tab127_c20h28_b20k19_ok : checkPT tab127_c20h28_b20k19 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h28_b20k19_ok : checkRateD 160 28 20 47990000 170141183460469231731687303715884105728 tab127_c20h28_b20k19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h28_b20k19 : Opt := .F (buildOptD 160 28 20 19 12 tab127_c20h28_b20k19
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 6129982163463555433433388108601236734474956488734408704 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h28_b20k19_ok : checkOptD 160 28 20 19 12 tab127_c20h28_b20k19 small127_c20h28_b20k19 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h28_b20k19 : OptN := buildOptND 160 28 20 19 12 tab127_c20h28_b20k19

theorem near127_c20h28_b20k19_ok : checkOptN 28 19 12 tab127_c20h28_b20k19 near127_c20h28_b20k19 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h28_b20k19 : ℚ := 3 / 2

theorem check127_c20h28_b20k19_ok : ForsPotential.checkSmallSD 160 40 28 20 12 47990000 170141183460469231731687303715884105728 127 rho127_c20h28_b20k19 small127_c20h28_b20k19.cthr small127_c20h28_b20k19.B
    ((2 ^ 20 * near127_c20h28_b20k19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
