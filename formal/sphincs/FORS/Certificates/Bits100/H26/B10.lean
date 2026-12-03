import FORS.Certificates.Build

/-! The certificate `h26_b10` (`Certificates/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 26, kept subtree height 10, 86,760 signatures, 100 bits. -/
def tab100_h26_b10 : PoisT := poisOf 1562929214682791148546 220 273 255
    269352171835693585599889998089

theorem tab100_h26_b10_ok : checkPT tab100_h26_b10 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h26_b10_ok : checkRate 26 10 86760 1267650600228229401496703205376 tab100_h26_b10 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h26_b10 : Opt := .F (buildOpt 26 10 24 10 tab100_h26_b10
    (1 / 1532495540865888858358347027150309183618739122183602176) 1461501637330902918203684832716283019655932542976 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h26_b10_ok : checkOpt 26 10 24 10 tab100_h26_b10 small100_h26_b10 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h26_b10 : OptN := buildOptN 26 10 24 10 tab100_h26_b10

theorem near100_h26_b10_ok : checkOptN 26 24 10 tab100_h26_b10 near100_h26_b10 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h26_b10 : ℚ := 3 / 2

theorem check100_h26_b10_ok : ForsPotential.checkSmallS 26 10 10 86760 1267650600228229401496703205376 100 rho100_h26_b10 small100_h26_b10.cthr small100_h26_b10.B
    ((2 ^ 10 * near100_h26_b10.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
