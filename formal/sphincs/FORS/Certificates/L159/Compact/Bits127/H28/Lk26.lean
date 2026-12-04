import FORS.Certificates.BuildLevels

/-! The certificate `c20h28_Lk26` (`Certificates/L159/Compact/Bits127/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 28, layered (10 + 6 + 6 + 6), 26 FORS trees of height 11, 16,030,000,000 signatures, 127 bits. -/
def tab127_c20h28_Lk26 : PoisT := poisOf 1101573212078080000009 220 227 255
    19592711054109866714959631296316244086803

theorem tab127_c20h28_Lk26_ok : checkPT tab127_c20h28_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h28_Lk26_ok : checkRateD 160 28 28 16030000000 170141183460469231731687303715884105728 tab127_c20h28_Lk26 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h28_Lk26 : Opt := .F (buildOptD 160 28 28 26 11 tab127_c20h28_Lk26
    (1 / 6582018229284824168619876730229402019930943462534319453394436096) 23945242826029513411849172299223580994042798784118784 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h28_Lk26_ok : checkOptD 160 28 28 26 11 tab127_c20h28_Lk26 small127_c20h28_Lk26 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h28_Lk26 : OptN := buildOptND 160 28 28 26 11 tab127_c20h28_Lk26

theorem near127_c20h28_Lk26_ok : checkOptN 28 26 11 tab127_c20h28_Lk26 near127_c20h28_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h28_Lk26 : ℚ := 3 / 2

theorem check127_c20h28_Lk26_ok : ForsPotential.checkSmallSD 160 40 28 28 11 16030000000 170141183460469231731687303715884105728 127 rho127_c20h28_Lk26 small127_c20h28_Lk26.cthr small127_c20h28_Lk26.B
    ((2 ^ 28 * near127_c20h28_Lk26.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
