import FORS.Certificates.BuildLevels

/-! The certificate `c24h26_Lk23` (`Certificates/L191/Compact/Bits159/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 26, layered (12 + 7 + 7), 23 FORS trees of height 11, 648,900,000 signatures, 159 bits. -/
def tab159_c24h26_Lk23 : PoisT := poisOf 178368273815961600033 220 113 255
    106475045682917502367474244261645970852809790069829005228141354

theorem tab159_c24h26_Lk23_ok : checkPT tab159_c24h26_Lk23 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h26_Lk23_ok : checkRateD 192 26 26 648900000 730750818665451459101842416358141509827966271488 tab159_c24h26_Lk23 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h26_Lk23 : Opt := .F (buildOptD 192 26 26 23 11 tab159_c24h26_Lk23
    (19951585 / 28269553036454149273332760011886696253239742350009903329945699220681916416) 142034596074453941978531142150725010802875518044028520103936 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h26_Lk23_ok : checkOptD 192 26 26 23 11 tab159_c24h26_Lk23 small159_c24h26_Lk23 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h26_Lk23 : OptN := buildOptND 192 26 26 23 11 tab159_c24h26_Lk23

theorem near159_c24h26_Lk23_ok : checkOptN 26 23 11 tab159_c24h26_Lk23 near159_c24h26_Lk23 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h26_Lk23 : ℚ := 3 / 2

theorem check159_c24h26_Lk23_ok : ForsPotential.checkSmallSD 192 48 26 26 11 648900000 730750818665451459101842416358141509827966271488 159 rho159_c24h26_Lk23 small159_c24h26_Lk23.cthr small159_c24h26_Lk23.B
    ((2 ^ 26 * near159_c24h26_Lk23.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
