import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_b28k27` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, full key, 27 FORS trees of height 12, 15,690,000,000 signatures, 159 bits. -/
def tab159_c24h28_b28k27 : PoisT := poisOf 1078208589987840000009 220 225 255
    69529860901329458961721344298895879768634

theorem tab159_c24h28_b28k27_ok : checkPT tab159_c24h28_b28k27 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_b28k27_ok : checkRateD 192 28 28 15690000000 730750818665451459101842416358141509827966271488 tab159_c24h28_b28k27 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_b28k27 : Opt := .F (buildOptD 192 28 28 27 12 tab159_c24h28_b28k27
    (19951585 / 904625697166532776746648320380374280103671755200316906558262375061821325312) 84454278802646149573135087432347164382359348752317044228096 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_b28k27_ok : checkOptD 192 28 28 27 12 tab159_c24h28_b28k27 small159_c24h28_b28k27 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_b28k27 : OptN := buildOptND 192 28 28 27 12 tab159_c24h28_b28k27

theorem near159_c24h28_b28k27_ok : checkOptN 28 27 12 tab159_c24h28_b28k27 near159_c24h28_b28k27 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_b28k27 : ℚ := 3 / 2

theorem check159_c24h28_b28k27_ok : ForsPotential.checkSmallSD 192 48 28 28 12 15690000000 730750818665451459101842416358141509827966271488 159 rho159_c24h28_b28k27 small159_c24h28_b28k27.cthr small159_c24h28_b28k27.B
    ((2 ^ 28 * near159_c24h28_b28k27.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
