import FORS.Certificates.BuildLevels

/-! The certificate `c20h26_Lk17` (`Certificates/L159/Compact/Bits127/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 159 bits, height 26, layered (12 + 7 + 7), 17 FORS trees of height 11, 423,400,000 signatures, 127 bits. -/
def tab127_c20h26_Lk17 : PoisT := poisOf 116383305800089600033 220 101 255
    3065979870667320475384832997553611759509957945172620182165432560

theorem tab127_c20h26_Lk17_ok : checkPT tab127_c20h26_Lk17 = true := checkPT_poisOf (by decide +kernel)

theorem rate127_c20h26_Lk17_ok : checkRateD 160 26 26 423400000 170141183460469231731687303715884105728 tab127_c20h26_Lk17 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^160`. -/
def small127_c20h26_Lk17 : Opt := .F (buildOptD 160 26 26 17 11 tab127_c20h26_Lk17
    (19951585 / 6582018229284824168619876730229402019930943462534319453394436096) 33070006425132495811798410059587334003968983433216 0
    (3 / 2923003274661805836407369665432566039311865085952))

theorem small127_c20h26_Lk17_ok : checkOptD 160 26 26 17 11 tab127_c20h26_Lk17 small127_c20h26_Lk17 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near127_c20h26_Lk17 : OptN := buildOptND 160 26 26 17 11 tab127_c20h26_Lk17

theorem near127_c20h26_Lk17_ok : checkOptN 26 17 11 tab127_c20h26_Lk17 near127_c20h26_Lk17 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho127_c20h26_Lk17 : ℚ := 3 / 2

theorem check127_c20h26_Lk17_ok : ForsPotential.checkSmallSD 160 40 26 26 11 423400000 170141183460469231731687303715884105728 127 rho127_c20h26_Lk17 small127_c20h26_Lk17.cthr small127_c20h26_Lk17.B
    ((2 ^ 26 * near127_c20h26_Lk17.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
