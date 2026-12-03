import FORS.Certificates.Build

/-! The certificate `h20_b8` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, kept subtree height 8, 18,940 signatures, 100 bits. -/
def tab100_h20_b8 : PoisT := poisOf 1364770831078891913221 220 254 255
    12462157523583323373301962394805911

theorem tab100_h20_b8_ok : checkPT tab100_h20_b8 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b8_ok : checkRate 20 8 18940 1267650600228229401496703205376 tab100_h20_b8 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b8 : Opt := .F (buildOpt 20 8 24 10 tab100_h20_b8
    (1 / 1532495540865888858358347027150309183618739122183602176) 5846006549323611672814739330865132078623730171904 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b8_ok : checkOpt 20 8 24 10 tab100_h20_b8 small100_h20_b8 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b8 : OptN := buildOptN 20 8 24 10 tab100_h20_b8

theorem near100_h20_b8_ok : checkOptN 20 24 10 tab100_h20_b8 near100_h20_b8 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b8 : ℚ := 3 / 2

theorem check100_h20_b8_ok : ForsPotential.checkSmallS 20 8 10 18940 1267650600228229401496703205376 100 rho100_h20_b8 small100_h20_b8.cthr small100_h20_b8.B
    ((2 ^ 8 * near100_h20_b8.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
