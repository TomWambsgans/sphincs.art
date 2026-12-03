import FORS.Certificates.Build

/-! The certificate `h20_b12` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, kept subtree height 12, 264,400 signatures, 100 bits. -/
def tab100_h20_b12 : PoisT := poisOf 1190751741476792631297 220 237 255
    155794078460503163330902739276119806407

theorem tab100_h20_b12_ok : checkPT tab100_h20_b12 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b12_ok : checkRate 20 12 264400 1267650600228229401496703205376 tab100_h20_b12 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b12 : Opt := .F (buildOpt 20 12 24 10 tab100_h20_b12
    (11863283 / 374144419156711147060143317175368453031918731001856) 6474659507393161805685913912788920565760 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b12_ok : checkOpt 20 12 24 10 tab100_h20_b12 small100_h20_b12 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b12 : OptN := buildOptN 20 12 24 10 tab100_h20_b12

theorem near100_h20_b12_ok : checkOptN 20 24 10 tab100_h20_b12 near100_h20_b12 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b12 : ℚ := 3 / 2

theorem check100_h20_b12_ok : ForsPotential.checkSmallS 20 12 10 264400 1267650600228229401496703205376 100 rho100_h20_b12 small100_h20_b12.cthr small100_h20_b12.B
    ((2 ^ 12 * near100_h20_b12.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
