import FORS.Certificates.BuildLevels

/-! The certificate `s24h26_b20k39` (`Certificates/L191/Bits159/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 26, kept subtree height 20, 39 FORS trees of height 10, 57,270,000 signatures, 159 bits. -/
def tab159_s24h26_b20k39 : PoisT := poisOf 1007504494763704324065 220 218 255
    3211948353920735349688708070362712496142172

theorem tab159_s24h26_b20k39_ok : checkPT tab159_s24h26_b20k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h26_b20k39_ok : checkRateD 192 26 20 57270000 730750818665451459101842416358141509827966271488 tab159_s24h26_b20k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h26_b20k39 : Opt := .F (buildOptD 192 26 20 39 10 tab159_s24h26_b20k39
    (19951585 / 883423532389192164791648750371459257913741948437809479060803100646309888) 284069192148907883957062284301450021605751036088057040207872 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h26_b20k39_ok : checkOptD 192 26 20 39 10 tab159_s24h26_b20k39 small159_s24h26_b20k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h26_b20k39 : OptN := buildOptND 192 26 20 39 10 tab159_s24h26_b20k39

theorem near159_s24h26_b20k39_ok : checkOptN 26 39 10 tab159_s24h26_b20k39 near159_s24h26_b20k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h26_b20k39 : ℚ := 3 / 2

theorem check159_s24h26_b20k39_ok : ForsPotential.checkSmallSD 192 96 26 20 10 57270000 730750818665451459101842416358141509827966271488 159 rho159_s24h26_b20k39 small159_s24h26_b20k39.cthr small159_s24h26_b20k39.B
    ((2 ^ 20 * near159_s24h26_b20k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
