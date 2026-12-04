import FORS.Certificates.BuildLevels

/-! The certificate `s24h26_b26k39` (`Certificates/L191/Bits159/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 26, full key, 39 FORS trees of height 10, 3,192,000,000 signatures, 159 bits. -/
def tab159_s24h26_b26k39 : PoisT := poisOf 877410278965248000033 220 204 255
    3711900492896889492898565886526636881983032519

theorem tab159_s24h26_b26k39_ok : checkPT tab159_s24h26_b26k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h26_b26k39_ok : checkRateD 192 26 26 3192000000 730750818665451459101842416358141509827966271488 tab159_s24h26_b26k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h26_b26k39 : Opt := .F (buildOptD 192 26 26 39 10 tab159_s24h26_b26k39
    (19951585 / 56539106072908298546665520023773392506479484700019806659891398441363832832) 284069192148907883957062284301450021605751036088057040207872 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h26_b26k39_ok : checkOptD 192 26 26 39 10 tab159_s24h26_b26k39 small159_s24h26_b26k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h26_b26k39 : OptN := buildOptND 192 26 26 39 10 tab159_s24h26_b26k39

theorem near159_s24h26_b26k39_ok : checkOptN 26 39 10 tab159_s24h26_b26k39 near159_s24h26_b26k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h26_b26k39 : ℚ := 3 / 2

theorem check159_s24h26_b26k39_ok : ForsPotential.checkSmallSD 192 96 26 26 10 3192000000 730750818665451459101842416358141509827966271488 159 rho159_s24h26_b26k39 small159_s24h26_b26k39.cthr small159_s24h26_b26k39.B
    ((2 ^ 26 * near159_s24h26_b26k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
