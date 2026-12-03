import FORS.Certificates.Build

/-! The certificate `h22_b14` (`Certificates/Bits100/H22.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 22, kept subtree height 14, 1,057,000 signatures, 100 bits. -/
def tab100_h22_b14 : PoisT := poisOf 1190076201532661940225 220 236 255
    161605183090402085720493349090772276217

theorem tab100_h22_b14_ok : checkPT tab100_h22_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h22_b14_ok : checkRate 22 14 1057000 1267650600228229401496703205376 tab100_h22_b14 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h22_b14 : Opt := .F (buildOpt 22 14 24 10 tab100_h22_b14
    (11863283 / 2993155353253689176481146537402947624255349848014848) 4578275627676272077210813605843782598656 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h22_b14_ok : checkOpt 22 14 24 10 tab100_h22_b14 small100_h22_b14 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h22_b14 : OptN := buildOptN 22 14 24 10 tab100_h22_b14

theorem near100_h22_b14_ok : checkOptN 22 24 10 tab100_h22_b14 near100_h22_b14 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h22_b14 : ℚ := 3 / 2

theorem check100_h22_b14_ok : ForsPotential.checkSmallS 22 14 10 1057000 1267650600228229401496703205376 100 rho100_h22_b14 small100_h22_b14.cthr small100_h22_b14.B
    ((2 ^ 14 * near100_h22_b14.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
