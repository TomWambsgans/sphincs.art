import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_b28k23` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, full key, 23 FORS trees of height 12, 6,803,000,000 signatures, 159 bits. -/
def tab159_c24h28_b28k23 : PoisT := poisOf 467498600235008000009 220 155 255
    16603853401976999330386088748582459296367295807260053101

theorem tab159_c24h28_b28k23_ok : checkPT tab159_c24h28_b28k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_b28k23_ok : checkRateD 192 28 28 6803000000 730750818665451459101842416358141509827966271488 tab159_c24h28_b28k23 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_b28k23 : Opt := .F (buildOptD 192 28 28 23 12 tab159_c24h28_b28k23
    (1 / 13479973333575319897333507543509815336818572211270286240551805124608) 238872773794584024672574384153802355103514696789621284536320 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_b28k23_ok : checkOptD 192 28 28 23 12 tab159_c24h28_b28k23 small159_c24h28_b28k23 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_b28k23 : OptN := buildOptND 192 28 28 23 12 tab159_c24h28_b28k23

theorem near159_c24h28_b28k23_ok : checkOptN 28 23 12 tab159_c24h28_b28k23 near159_c24h28_b28k23 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_b28k23 : ℚ := 3 / 2

theorem check159_c24h28_b28k23_ok : ForsPotential.checkSmallSD 192 48 28 28 12 6803000000 730750818665451459101842416358141509827966271488 159 rho159_c24h28_b28k23 small159_c24h28_b28k23.cthr small159_c24h28_b28k23.B
    ((2 ^ 28 * near159_c24h28_b28k23.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
