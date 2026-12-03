import FORS.Certificates.Build

/-! The certificate `h28_b13` (`Certificates/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 28, kept subtree height 13, 671,000 signatures, 100 bits. -/
def tab100_h28_b13 : PoisT := poisOf 1510957674982818184961 220 268 255
    4507069868763952933902815484718

theorem tab100_h28_b13_ok : checkPT tab100_h28_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h28_b13_ok : checkRate 28 13 671000 1267650600228229401496703205376 tab100_h28_b13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h28_b13 : Opt := .F (buildOpt 28 13 24 10 tab100_h28_b13
    (1 / 1532495540865888858358347027150309183618739122183602176) 182687704666362864775460604089535377456991567872 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h28_b13_ok : checkOpt 28 13 24 10 tab100_h28_b13 small100_h28_b13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h28_b13 : OptN := buildOptN 28 13 24 10 tab100_h28_b13

theorem near100_h28_b13_ok : checkOptN 28 24 10 tab100_h28_b13 near100_h28_b13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h28_b13 : ℚ := 3 / 2

theorem check100_h28_b13_ok : ForsPotential.checkSmallS 28 13 10 671000 1267650600228229401496703205376 100 rho100_h28_b13 small100_h28_b13.cthr small100_h28_b13.B
    ((2 ^ 13 * near100_h28_b13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
