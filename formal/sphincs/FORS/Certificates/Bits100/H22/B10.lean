import FORS.Certificates.Build

/-! The certificate `h22_b10` (`Certificates/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 22, kept subtree height 10, 75,780 signatures, 100 bits. -/
def tab100_h22_b10 : PoisT := poisOf 1365131119048678948866 220 254 255
    12221117577845078153137421733043634

theorem tab100_h22_b10_ok : checkPT tab100_h22_b10 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h22_b10_ok : checkRate 22 10 75780 1267650600228229401496703205376 tab100_h22_b10 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h22_b10 : Opt := .F (buildOpt 22 10 24 10 tab100_h22_b10
    (1 / 1532495540865888858358347027150309183618739122183602176) 1461501637330902918203684832716283019655932542976 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h22_b10_ok : checkOpt 22 10 24 10 tab100_h22_b10 small100_h22_b10 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h22_b10 : OptN := buildOptN 22 10 24 10 tab100_h22_b10

theorem near100_h22_b10_ok : checkOptN 22 24 10 tab100_h22_b10 near100_h22_b10 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h22_b10 : ℚ := 3 / 2

theorem check100_h22_b10_ok : ForsPotential.checkSmallS 22 10 10 75780 1267650600228229401496703205376 100 rho100_h22_b10 small100_h22_b10.cthr small100_h22_b10.B
    ((2 ^ 10 * near100_h22_b10.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
