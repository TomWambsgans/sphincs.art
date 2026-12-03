import FORS.Certificates.Build

/-! The certificate `h20_b10` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, kept subtree height 10, 70,800 signatures, 100 bits. -/
def tab100_h20_b10 : PoisT := poisOf 1275419414471458619394 220 245 255
    1582002382572243792858239927313259383

theorem tab100_h20_b10_ok : checkPT tab100_h20_b10 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b10_ok : checkRate 20 10 70800 1267650600228229401496703205376 tab100_h20_b10 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b10 : Opt := .F (buildOpt 20 10 24 10 tab100_h20_b10
    (1 / 1532495540865888858358347027150309183618739122183602176) 1461501637330902918203684832716283019655932542976 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b10_ok : checkOpt 20 10 24 10 tab100_h20_b10 small100_h20_b10 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b10 : OptN := buildOptN 20 10 24 10 tab100_h20_b10

theorem near100_h20_b10_ok : checkOptN 20 24 10 tab100_h20_b10 near100_h20_b10 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b10 : ℚ := 3 / 2

theorem check100_h20_b10_ok : ForsPotential.checkSmallS 20 10 10 70800 1267650600228229401496703205376 100 rho100_h20_b10 small100_h20_b10.cthr small100_h20_b10.B
    ((2 ^ 10 * near100_h20_b10.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
