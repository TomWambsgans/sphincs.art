import FORS.Certificates.BuildLevels

/-! The certificate `s24h22_b22k39` (`Certificates/L191/Bits159/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 22, full key, 39 FORS trees of height 10, 199,500,000 signatures, 159 bits. -/
def tab159_s24h22_b22k39 : PoisT := poisOf 877410278965248000513 220 204 255
    3711900492896889396311752003754902743246799013

theorem tab159_s24h22_b22k39_ok : checkPT tab159_s24h22_b22k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h22_b22k39_ok : checkRateD 192 22 22 199500000 730750818665451459101842416358141509827966271488 tab159_s24h22_b22k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h22_b22k39 : Opt := .F (buildOptD 192 22 22 39 10 tab159_s24h22_b22k39
    (19951585 / 3533694129556768659166595001485837031654967793751237916243212402585239552) 284069192148907883957062284301450021605751036088057040207872 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h22_b22k39_ok : checkOptD 192 22 22 39 10 tab159_s24h22_b22k39 small159_s24h22_b22k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h22_b22k39 : OptN := buildOptND 192 22 22 39 10 tab159_s24h22_b22k39

theorem near159_s24h22_b22k39_ok : checkOptN 22 39 10 tab159_s24h22_b22k39 near159_s24h22_b22k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h22_b22k39 : ℚ := 3 / 2

theorem check159_s24h22_b22k39_ok : ForsPotential.checkSmallSD 192 96 22 22 10 199500000 730750818665451459101842416358141509827966271488 159 rho159_s24h22_b22k39 small159_s24h22_b22k39.cthr small159_s24h22_b22k39.B
    ((2 ^ 22 * near159_s24h22_b22k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
