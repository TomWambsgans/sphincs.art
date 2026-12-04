import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_b20k27` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, kept subtree height 20, 27 FORS trees of height 12, 77,880,000 signatures, 159 bits. -/
def tab159_c24h28_b20k27 : PoisT := poisOf 1370079449139118084089 220 254 255
    9345695777580841307336461221558826

theorem tab159_c24h28_b20k27_ok : checkPT tab159_c24h28_b20k27 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_b20k27_ok : checkRateD 192 28 20 77880000 730750818665451459101842416358141509827966271488 tab159_c24h28_b20k27 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_b20k27 : Opt := .F (buildOptD 192 28 20 27 12 tab159_c24h28_b20k27
    (1 / 28269553036454149273332760011886696253239742350009903329945699220681916416) 26328072917139296674479506920917608079723773850137277813577744384 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_b20k27_ok : checkOptD 192 28 20 27 12 tab159_c24h28_b20k27 small159_c24h28_b20k27 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_b20k27 : OptN := buildOptND 192 28 20 27 12 tab159_c24h28_b20k27

theorem near159_c24h28_b20k27_ok : checkOptN 28 27 12 tab159_c24h28_b20k27 near159_c24h28_b20k27 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_b20k27 : ℚ := 3 / 2

theorem check159_c24h28_b20k27_ok : ForsPotential.checkSmallSD 192 48 28 20 12 77880000 730750818665451459101842416358141509827966271488 159 rho159_c24h28_b20k27 small159_c24h28_b20k27.cthr small159_c24h28_b20k27.B
    ((2 ^ 20 * near159_c24h28_b20k27.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
