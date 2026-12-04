import FORS.Certificates.BuildLevels

/-! The certificate `c24h28_Lk26` (`Certificates/L191/Compact/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 28, layered (10 + 6 + 6 + 6), 26 FORS trees of height 11, 5,460,000,000 signatures, 159 bits. -/
def tab159_c24h28_Lk26 : PoisT := poisOf 375208342978560000009 220 143 255
    2471794469976123033108853390642913625930112116940464897876

theorem tab159_c24h28_Lk26_ok : checkPT tab159_c24h28_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h28_Lk26_ok : checkRateD 192 28 28 5460000000 730750818665451459101842416358141509827966271488 tab159_c24h28_Lk26 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h28_Lk26 : Opt := .F (buildOptD 192 28 28 26 11 tab159_c24h28_Lk26
    (11863283 / 113078212145816597093331040047546785012958969400039613319782796882727665664) 200867255532373784442745261542645325315275374222849104412672 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h28_Lk26_ok : checkOptD 192 28 28 26 11 tab159_c24h28_Lk26 small159_c24h28_Lk26 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h28_Lk26 : OptN := buildOptND 192 28 28 26 11 tab159_c24h28_Lk26

theorem near159_c24h28_Lk26_ok : checkOptN 28 26 11 tab159_c24h28_Lk26 near159_c24h28_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h28_Lk26 : ℚ := 3 / 2

theorem check159_c24h28_Lk26_ok : ForsPotential.checkSmallSD 192 48 28 28 11 5460000000 730750818665451459101842416358141509827966271488 159 rho159_c24h28_Lk26 small159_c24h28_Lk26.cthr small159_c24h28_Lk26.B
    ((2 ^ 28 * near159_c24h28_Lk26.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
