import FORS.Certificates.BuildLevels

/-! The certificate `s24h24_b24k39` (`Certificates/L191/Bits159/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 24, full key, 39 FORS trees of height 10, 798,200,000 signatures, 159 bits. -/
def tab159_s24h24_b24k39 : PoisT := poisOf 877630181290803200129 220 204 255
    3667913892307803366555491422550679025194637869

theorem tab159_s24h24_b24k39_ok : checkPT tab159_s24h24_b24k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h24_b24k39_ok : checkRateD 192 24 24 798200000 730750818665451459101842416358141509827966271488 tab159_s24h24_b24k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h24_b24k39 : Opt := .F (buildOptD 192 24 24 39 10 tab159_s24h24_b24k39
    (19951585 / 14134776518227074636666380005943348126619871175004951664972849610340958208) 284069192148907883957062284301450021605751036088057040207872 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h24_b24k39_ok : checkOptD 192 24 24 39 10 tab159_s24h24_b24k39 small159_s24h24_b24k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h24_b24k39 : OptN := buildOptND 192 24 24 39 10 tab159_s24h24_b24k39

theorem near159_s24h24_b24k39_ok : checkOptN 24 39 10 tab159_s24h24_b24k39 near159_s24h24_b24k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h24_b24k39 : ℚ := 3 / 2

theorem check159_s24h24_b24k39_ok : ForsPotential.checkSmallSD 192 96 24 24 10 798200000 730750818665451459101842416358141509827966271488 159 rho159_s24h24_b24k39 small159_s24h24_b24k39.cthr small159_s24h24_b24k39.B
    ((2 ^ 24 * near159_s24h24_b24k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
