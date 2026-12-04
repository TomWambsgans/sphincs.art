import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_b12k23` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, kept subtree height 12, 23 FORS trees of height 12, 188,200 signatures, 159 bits. -/
def tab159_c24h28_b12k23 : PoisT := poisOf 847577449871128395769 220 200 255
    18704888624322313510744276395429395829894506316

theorem tab159_c24h28_b12k23_ok : checkPT tab159_c24h28_b12k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_b12k23_ok : checkRateD 192 28 12 188200 730750818665451459101842416358141509827966271488 tab159_c24h28_b12k23 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_b12k23 : Opt := .F (buildOptD 192 28 12 23 12 tab159_c24h28_b12k23
    (1 / 28269553036454149273332760011886696253239742350009903329945699220681916416) 6739986666787659948666753771754907668409286105635143120275902562304 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_b12k23_ok : checkOptD 192 28 12 23 12 tab159_c24h28_b12k23 small159_c24h28_b12k23 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_b12k23 : OptN := buildOptND 192 28 12 23 12 tab159_c24h28_b12k23

theorem near159_c24h28_b12k23_ok : checkOptN 28 23 12 tab159_c24h28_b12k23 near159_c24h28_b12k23 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_b12k23 : ℚ := 3 / 2

theorem check159_c24h28_b12k23_ok : ForsPotential.checkSmallSD 192 48 28 12 12 188200 730750818665451459101842416358141509827966271488 159 rho159_c24h28_b12k23 small159_c24h28_b12k23.cthr small159_c24h28_b12k23.B
    ((2 ^ 12 * near159_c24h28_b12k23.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
