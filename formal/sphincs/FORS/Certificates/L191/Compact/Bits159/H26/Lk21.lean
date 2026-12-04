import FORS.Certificates.BuildLevels

/-! The certificate `c24h26_Lk21` (`Certificates/L191/Compact/Bits159/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact at 191 bits, height 26, layered (12 + 7 + 7), 21 FORS trees of height 11, 327,400,000 signatures, 159 bits. -/
def tab159_c24h26_Lk21 : PoisT := poisOf 89995026733465600033 220 95 255
    12818362198412554902389165627475751321492944734539829080209842089

theorem tab159_c24h26_Lk21_ok : checkPT tab159_c24h26_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_c24h26_Lk21_ok : checkRateD 192 26 26 327400000 730750818665451459101842416358141509827966271488 tab159_c24h26_Lk21 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_c24h26_Lk21 : Opt := .F (buildOptD 192 26 26 21 11 tab159_c24h26_Lk21
    (14107901 / 14134776518227074636666380005943348126619871175004951664972849610340958208) 100433627766186892221372630771322662657637687111424552206336 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_c24h26_Lk21_ok : checkOptD 192 26 26 21 11 tab159_c24h26_Lk21 small159_c24h26_Lk21 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_c24h26_Lk21 : OptN := buildOptND 192 26 26 21 11 tab159_c24h26_Lk21

theorem near159_c24h26_Lk21_ok : checkOptN 26 21 11 tab159_c24h26_Lk21 near159_c24h26_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_c24h26_Lk21 : ℚ := 3 / 2

theorem check159_c24h26_Lk21_ok : ForsPotential.checkSmallSD 192 48 26 26 11 327400000 730750818665451459101842416358141509827966271488 159 rho159_c24h26_Lk21 small159_c24h26_Lk21.cthr small159_c24h26_Lk21.B
    ((2 ^ 26 * near159_c24h26_Lk21.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
