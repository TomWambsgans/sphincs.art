import FORS.Certificates.Build

/-! The certificate `h22_b20` (`Certificates/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 22, kept subtree height 20, 55,040,000 signatures, 100 bits. -/
def tab100_h22_b20 : PoisT := poisOf 968273919884656754689 220 213 255
    26938902795363856297528828188072563050190821

theorem tab100_h22_b20_ok : checkPT tab100_h22_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h22_b20_ok : checkRate 22 20 55040000 1267650600228229401496703205376 tab100_h22_b20 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h22_b20 : Opt := .F (buildOpt 22 20 24 10 tab100_h22_b20
    (11863283 / 47890485652059026823698344598447161988085597568237568) 15399421763202406378369038020999792033792 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h22_b20_ok : checkOpt 22 20 24 10 tab100_h22_b20 small100_h22_b20 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h22_b20 : OptN := buildOptN 22 20 24 10 tab100_h22_b20

theorem near100_h22_b20_ok : checkOptN 22 24 10 tab100_h22_b20 near100_h22_b20 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h22_b20 : ℚ := 3 / 2

theorem check100_h22_b20_ok : ForsPotential.checkSmallS 22 20 10 55040000 1267650600228229401496703205376 100 rho100_h22_b20 small100_h22_b20.cthr small100_h22_b20.B
    ((2 ^ 20 * near100_h22_b20.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
