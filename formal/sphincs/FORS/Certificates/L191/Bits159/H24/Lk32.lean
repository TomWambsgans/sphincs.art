import FORS.Certificates.BuildLevels

/-! The certificate `s24h24_Lk32` (`Certificates/L191/Bits159/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 24, layered (10 + 7 + 7), 32 FORS trees of height 9, 126,900,000 signatures, 159 bits. -/
def tab159_s24h24_Lk32 : PoisT := poisOf 139528025564774400129 220 106 255
    874318496328042131245347881392624499453390119278779215520003404

theorem tab159_s24h24_Lk32_ok : checkPT tab159_s24h24_Lk32 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h24_Lk32_ok : checkRateD 192 24 24 126900000 730750818665451459101842416358141509827966271488 tab159_s24h24_Lk32 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h24_Lk32 : Opt := .F (buildOptD 192 24 24 32 9 tab159_s24h24_Lk32
    (19951585 / 1766847064778384329583297500742918515827483896875618958121606201292619776) 35508649018613485494632785537681252700718879511007130025984 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h24_Lk32_ok : checkOptD 192 24 24 32 9 tab159_s24h24_Lk32 small159_s24h24_Lk32 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h24_Lk32 : OptN := buildOptND 192 24 24 32 9 tab159_s24h24_Lk32

theorem near159_s24h24_Lk32_ok : checkOptN 24 32 9 tab159_s24h24_Lk32 near159_s24h24_Lk32 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h24_Lk32 : ℚ := 3 / 2

theorem check159_s24h24_Lk32_ok : ForsPotential.checkSmallSD 192 96 24 24 9 126900000 730750818665451459101842416358141509827966271488 159 rho159_s24h24_Lk32 small159_s24h24_Lk32.cthr small159_s24h24_Lk32.B
    ((2 ^ 24 * near159_s24h24_Lk32.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
