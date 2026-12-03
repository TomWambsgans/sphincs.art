import FORS.Certificates.Build

/-! The certificate `h26_b13` (`Certificates/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 26, kept subtree height 13, 627,100 signatures, 100 bits. -/
def tab100_h26_b13 : PoisT := poisOf 1412103663162035796993 220 259 255
    957699413972166545644601638511978

theorem tab100_h26_b13_ok : checkPT tab100_h26_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h26_b13_ok : checkRate 26 13 627100 1267650600228229401496703205376 tab100_h26_b13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h26_b13 : Opt := .F (buildOpt 26 13 24 10 tab100_h26_b13
    (1 / 1532495540865888858358347027150309183618739122183602176) 182687704666362864775460604089535377456991567872 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h26_b13_ok : checkOpt 26 13 24 10 tab100_h26_b13 small100_h26_b13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h26_b13 : OptN := buildOptN 26 13 24 10 tab100_h26_b13

theorem near100_h26_b13_ok : checkOptN 26 24 10 tab100_h26_b13 near100_h26_b13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h26_b13 : ℚ := 3 / 2

theorem check100_h26_b13_ok : ForsPotential.checkSmallS 26 13 10 627100 1267650600228229401496703205376 100 rho100_h26_b13 small100_h26_b13.cthr small100_h26_b13.B
    ((2 ^ 13 * near100_h26_b13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
