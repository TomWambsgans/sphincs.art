import FORS.Certificates.Build

/-! The certificate `h24_b13` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, kept subtree height 13, 586,000 signatures, 100 bits. -/
def tab100_h24_b13 : PoisT := poisOf 1319554690819572101121 220 249 255
    144585138726411514821636887449176623

theorem tab100_h24_b13_ok : checkPT tab100_h24_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_b13_ok : checkRate 24 13 586000 1267650600228229401496703205376 tab100_h24_b13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_b13 : Opt := .F (buildOpt 24 13 24 10 tab100_h24_b13
    (1 / 1532495540865888858358347027150309183618739122183602176) 182687704666362864775460604089535377456991567872 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_b13_ok : checkOpt 24 13 24 10 tab100_h24_b13 small100_h24_b13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_b13 : OptN := buildOptN 24 13 24 10 tab100_h24_b13

theorem near100_h24_b13_ok : checkOptN 24 24 10 tab100_h24_b13 near100_h24_b13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_b13 : ℚ := 3 / 2

theorem check100_h24_b13_ok : ForsPotential.checkSmallS 24 13 10 586000 1267650600228229401496703205376 100 rho100_h24_b13 small100_h24_b13.cthr small100_h24_b13.B
    ((2 ^ 13 * near100_h24_b13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
