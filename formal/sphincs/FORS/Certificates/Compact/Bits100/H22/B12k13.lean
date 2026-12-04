import FORS.Certificates.Build

/-! The certificate `c22_b12k13` (`Certificates/Compact/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 22, kept subtree height 12, 13 FORS trees of height 13, 254,700 signatures, 100 bits. -/
def tab100_c22_b12k13 : PoisT := poisOf 1147066825091298869249 220 232 255
    1663533424113008531991070726919923537062

theorem tab100_c22_b12k13_ok : checkPT tab100_c22_b12k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c22_b12k13_ok : checkRate 22 12 254700 1267650600228229401496703205376 tab100_c22_b12k13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c22_b12k13 : Opt := .F (buildOpt 22 12 13 13 tab100_c22_b12k13
    (1 / 1532495540865888858358347027150309183618739122183602176) 365375409332725729550921208179070754913983135744 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c22_b12k13_ok : checkOpt 22 12 13 13 tab100_c22_b12k13 small100_c22_b12k13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c22_b12k13 : OptN := buildOptN 22 12 13 13 tab100_c22_b12k13

theorem near100_c22_b12k13_ok : checkOptN 22 13 13 tab100_c22_b12k13 near100_c22_b12k13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c22_b12k13 : ℚ := 3 / 2

theorem check100_c22_b12k13_ok : ForsPotential.checkSmallS 22 12 13 254700 1267650600228229401496703205376 100 rho100_c22_b12k13 small100_c22_b12k13.cthr small100_c22_b12k13.B
    ((2 ^ 12 * near100_c22_b12k13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
