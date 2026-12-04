import FORS.Certificates.BuildLevels

/-! The certificate `s24h24_b12k39` (`Certificates/L191/Bits159/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 24, kept subtree height 12, 39 FORS trees of height 10, 256,300 signatures, 159 bits. -/
def tab159_s24h24_b12k39 : PoisT := poisOf 1154272584495059173249 220 233 255
    1125603018978158078366416317039484607556

theorem tab159_s24h24_b12k39_ok : checkPT tab159_s24h24_b12k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h24_b12k39_ok : checkRateD 192 24 12 256300 730750818665451459101842416358141509827966271488 tab159_s24h24_b12k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h24_b12k39 : Opt := .F (buildOptD 192 24 12 39 10 tab159_s24h24_b12k39
    (1 / 205688069665150755269371147819668813122841983204197482918576128) 337817115210584598292540349729388657529437395009268176912384 3
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h24_b12k39_ok : checkOptD 192 24 12 39 10 tab159_s24h24_b12k39 small159_s24h24_b12k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h24_b12k39 : OptN := buildOptND 192 24 12 39 10 tab159_s24h24_b12k39

theorem near159_s24h24_b12k39_ok : checkOptN 24 39 10 tab159_s24h24_b12k39 near159_s24h24_b12k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h24_b12k39 : ℚ := 3 / 2

theorem check159_s24h24_b12k39_ok : ForsPotential.checkSmallSD 192 96 24 12 10 256300 730750818665451459101842416358141509827966271488 159 rho159_s24h24_b12k39 small159_s24h24_b12k39.cthr small159_s24h24_b12k39.B
    ((2 ^ 12 * near159_s24h24_b12k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
