import FORS.Certificates.Build

/-! The certificate `h22_b12` (`Certificates/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 22, kept subtree height 12, 283,200 signatures, 100 bits. -/
def tab100_h22_b12 : PoisT := poisOf 1275419414471358005249 220 245 255
    1582002382580872514353745264364329526

theorem tab100_h22_b12_ok : checkPT tab100_h22_b12 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h22_b12_ok : checkRate 22 12 283200 1267650600228229401496703205376 tab100_h22_b12 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h22_b12 : Opt := .F (buildOpt 22 12 24 10 tab100_h22_b12
    (1 / 1532495540865888858358347027150309183618739122183602176) 365375409332725729550921208179070754913983135744 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h22_b12_ok : checkOpt 22 12 24 10 tab100_h22_b12 small100_h22_b12 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h22_b12 : OptN := buildOptN 22 12 24 10 tab100_h22_b12

theorem near100_h22_b12_ok : checkOptN 22 24 10 tab100_h22_b12 near100_h22_b12 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h22_b12 : ℚ := 3 / 2

theorem check100_h22_b12_ok : ForsPotential.checkSmallS 22 12 10 283200 1267650600228229401496703205376 100 rho100_h22_b12 small100_h22_b12.cthr small100_h22_b12.B
    ((2 ^ 12 * near100_h22_b12.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
