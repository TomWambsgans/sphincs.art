import FORS.Certificates.Build

/-! The certificate `c26_b26k13` (`Certificates/Compact/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 26, full key, 13 FORS trees of height 13, 2,305,000,000 signatures, 100 bits. -/
def tab100_c26_b26k13 : PoisT := poisOf 633593575505920001025 220 176 255
    2040843960993883061330543851623392691198452139495061

theorem tab100_c26_b26k13_ok : checkPT tab100_c26_b26k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c26_b26k13_ok : checkRate 26 26 2305000000 1267650600228229401496703205376 tab100_c26_b26k13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c26_b26k13 : Opt := .F (buildOpt 26 26 13 13 tab100_c26_b26k13
    (1 / 1532495540865888858358347027150309183618739122183602176) 22300745198530623141535718272648361505980416 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c26_b26k13_ok : checkOpt 26 26 13 13 tab100_c26_b26k13 small100_c26_b26k13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c26_b26k13 : OptN := buildOptN 26 26 13 13 tab100_c26_b26k13

theorem near100_c26_b26k13_ok : checkOptN 26 13 13 tab100_c26_b26k13 near100_c26_b26k13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c26_b26k13 : ℚ := 3 / 2

theorem check100_c26_b26k13_ok : ForsPotential.checkSmallS 26 26 13 2305000000 1267650600228229401496703205376 100 rho100_c26_b26k13 small100_c26_b26k13.cthr small100_c26_b26k13.B
    ((2 ^ 26 * near100_c26_b26k13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
