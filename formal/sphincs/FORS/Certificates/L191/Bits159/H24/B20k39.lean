import FORS.Certificates.BuildLevels

/-! The certificate `s24h24_b20k39` (`Certificates/L191/Bits159/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, signer-friendly at 191 bits, height 24, kept subtree height 20, 39 FORS trees of height 10, 54,710,000 signatures, 159 bits. -/
def tab159_s24h24_b20k39 : PoisT := poisOf 962468498489999363969 220 213 255
    36902672239982789436818983504163970281342521

theorem tab159_s24h24_b20k39_ok : checkPT tab159_s24h24_b20k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate159_s24h24_b20k39_ok : checkRateD 192 24 20 54710000 730750818665451459101842416358141509827966271488 tab159_s24h24_b20k39 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^192`. -/
def small159_s24h24_b20k39 : Opt := .F (buildOptD 192 24 20 39 10 tab159_s24h24_b20k39
    (14107901 / 883423532389192164791648750371459257913741948437809479060803100646309888) 200867255532373784442745261542645325315275374222849104412672 0
    (3 / 12554203470773361527671578846415332832204710888928069025792))

theorem small159_s24h24_b20k39_ok : checkOptD 192 24 20 39 10 tab159_s24h24_b20k39 small159_s24h24_b20k39 = true :=
    checkOptF_buildD (by decide +kernel)

/-- The near certificate. -/
def near159_s24h24_b20k39 : OptN := buildOptND 192 24 20 39 10 tab159_s24h24_b20k39

theorem near159_s24h24_b20k39_ok : checkOptN 24 39 10 tab159_s24h24_b20k39 near159_s24h24_b20k39 = true :=
    checkOptN_buildD (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho159_s24h24_b20k39 : ℚ := 3 / 2

theorem check159_s24h24_b20k39_ok : ForsPotential.checkSmallSD 192 96 24 20 10 54710000 730750818665451459101842416358141509827966271488 159 rho159_s24h24_b20k39 small159_s24h24_b20k39.cthr small159_s24h24_b20k39.B
    ((2 ^ 20 * near159_s24h24_b20k39.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
