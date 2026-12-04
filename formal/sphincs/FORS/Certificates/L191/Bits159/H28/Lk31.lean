import FORS.Certificates.BuildLevels

/-! The certificate `s24h28_Lk31` (`Certificates/L191/Bits159/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 28, layered (12 + 8 + 8), 31 FORS trees of height 10, 5,090,000,000 signatures, 159 bits. -/
def tab159_s24h28_Lk31 : PoisT := poisOf 349782136586240000009 220 139 255
    9809014436642210683169798567502411675996963873699057218488

theorem tab159_s24h28_Lk31_ok : checkPT tab159_s24h28_Lk31 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h28_Lk31_ok : checkRateD 192 28 28 5090000000 730750818665451459101842416358141509827966271488 tab159_s24h28_Lk31 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h28_Lk31 : Opt := .F (buildOptD 192 28 28 31 10 tab159_s24h28_Lk31
    (19951585 / 113078212145816597093331040047546785012958969400039613319782796882727665664) 142034596074453941978531142150725010802875518044028520103936 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h28_Lk31_ok : checkOptD 192 28 28 31 10 tab159_s24h28_Lk31 small159_s24h28_Lk31 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h28_Lk31 : OptN := buildOptND 192 28 28 31 10 tab159_s24h28_Lk31

theorem near159_s24h28_Lk31_ok : checkOptN 28 31 10 tab159_s24h28_Lk31 near159_s24h28_Lk31 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h28_Lk31 : ℚ := 3 / 2

theorem check159_s24h28_Lk31_ok : ForsPotential.checkSmallSD 192 96 28 28 10 5090000000 730750818665451459101842416358141509827966271488 159 rho159_s24h28_Lk31 small159_s24h28_Lk31.cthr small159_s24h28_Lk31.B
    ((2 ^ 28 * near159_s24h28_Lk31.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
