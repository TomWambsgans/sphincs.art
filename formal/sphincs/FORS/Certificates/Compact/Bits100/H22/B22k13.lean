import FORS.Certificates.Build

/-! The certificate `c22_b22k13` (`Certificates/Compact/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 22, full key, 13 FORS trees of height 13, 144,000,000 signatures, 100 bits. -/
def tab100_c22_b22k13 : PoisT := poisOf 633318697598976016385 220 176 255
    2071482614659779729268132522379356935936543501683647

theorem tab100_c22_b22k13_ok : checkPT tab100_c22_b22k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c22_b22k13_ok : checkRate 22 22 144000000 1267650600228229401496703205376 tab100_c22_b22k13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c22_b22k13 : Opt := .F (buildOpt 22 22 13 13 tab100_c22_b22k13
    (1 / 1532495540865888858358347027150309183618739122183602176) 356811923176489970264571492362373784095686656 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c22_b22k13_ok : checkOpt 22 22 13 13 tab100_c22_b22k13 small100_c22_b22k13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c22_b22k13 : OptN := buildOptN 22 22 13 13 tab100_c22_b22k13

theorem near100_c22_b22k13_ok : checkOptN 22 13 13 tab100_c22_b22k13 near100_c22_b22k13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c22_b22k13 : ℚ := 3 / 2

theorem check100_c22_b22k13_ok : ForsPotential.checkSmallS 22 22 13 144000000 1267650600228229401496703205376 100 rho100_c22_b22k13 small100_c22_b22k13.cthr small100_c22_b22k13.B
    ((2 ^ 22 * near100_c22_b22k13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
