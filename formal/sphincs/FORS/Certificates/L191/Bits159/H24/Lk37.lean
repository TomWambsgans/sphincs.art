import FORS.Certificates.BuildLevels

/-! The certificate `s24h24_Lk37` (`Certificates/L191/Bits159/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 24, layered (10 + 7 + 7), 37 FORS trees of height 9, 251,700,000 signatures, 159 bits. -/
def tab159_s24h24_Lk37 : PoisT := poisOf 276747076711219200129 220 129 255
    514162998332017828071383638292039985707565170032830837185103

theorem tab159_s24h24_Lk37_ok : checkPT tab159_s24h24_Lk37 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h24_Lk37_ok : checkRateD 192 24 24 251700000 730750818665451459101842416358141509827966271488 tab159_s24h24_Lk37 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h24_Lk37 : Opt := .F (buildOptD 192 24 24 37 9 tab159_s24h24_Lk37
    (1 / 210624583337114373395836055367340864637790190801098222508621955072) 84454278802646149573135087432347164382359348752317044228096 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h24_Lk37_ok : checkOptD 192 24 24 37 9 tab159_s24h24_Lk37 small159_s24h24_Lk37 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h24_Lk37 : OptN := buildOptND 192 24 24 37 9 tab159_s24h24_Lk37

theorem near159_s24h24_Lk37_ok : checkOptN 24 37 9 tab159_s24h24_Lk37 near159_s24h24_Lk37 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h24_Lk37 : ℚ := 3 / 2

theorem check159_s24h24_Lk37_ok : ForsPotential.checkSmallSD 192 96 24 24 9 251700000 730750818665451459101842416358141509827966271488 159 rho159_s24h24_Lk37 small159_s24h24_Lk37.cthr small159_s24h24_Lk37.B
    ((2 ^ 24 * near159_s24h24_Lk37.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
