import FORS.Certificates.BuildLevels

/-! The certificate `s24h26_b12k39` (`Certificates/L191/Bits159/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 26, kept subtree height 12, 39 FORS trees of height 10, 268,000 signatures, 159 bits. -/
def tab159_s24h26_b12k39 : PoisT := poisOf 1206964700135293976545 220 238 255
    64691439067463057689398102643546891685

theorem tab159_s24h26_b12k39_ok : checkPT tab159_s24h26_b12k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h26_b12k39_ok : checkRateD 192 26 12 268000 730750818665451459101842416358141509827966271488 tab159_s24h26_b12k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h26_b12k39 : Opt := .F (buildOptD 192 26 12 39 10 tab159_s24h26_b12k39
    (14107901 / 3450873173395281893717377931138512726225554486085193277581262111899648) 284069192148907883957062284301450021605751036088057040207872 3
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h26_b12k39_ok : checkOptD 192 26 12 39 10 tab159_s24h26_b12k39 small159_s24h26_b12k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h26_b12k39 : OptN := buildOptND 192 26 12 39 10 tab159_s24h26_b12k39

theorem near159_s24h26_b12k39_ok : checkOptN 26 39 10 tab159_s24h26_b12k39 near159_s24h26_b12k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h26_b12k39 : ℚ := 3 / 2

theorem check159_s24h26_b12k39_ok : ForsPotential.checkSmallSD 192 96 26 12 10 268000 730750818665451459101842416358141509827966271488 159 rho159_s24h26_b12k39 small159_s24h26_b12k39.cthr small159_s24h26_b12k39.B
    ((2 ^ 12 * near159_s24h26_b12k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
