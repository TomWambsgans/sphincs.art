import FORS.Certificates.Build

/-! The certificate `h24_b14` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, kept subtree height 14, 1,132,000 signatures, 100 bits. -/
def tab100_h24_b14 : PoisT := poisOf 1274518694545858752513 220 245 255
    1661165559739664727669081742493126935

theorem tab100_h24_b14_ok : checkPT tab100_h24_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_b14_ok : checkRate 24 14 1132000 1267650600228229401496703205376 tab100_h24_b14 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_b14 : Opt := .F (buildOpt 24 14 24 10 tab100_h24_b14
    (14107901 / 1496577676626844588240573268701473812127674924007424) 7699710881601203189184519010499896016896 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_b14_ok : checkOpt 24 14 24 10 tab100_h24_b14 small100_h24_b14 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_b14 : OptN := buildOptN 24 14 24 10 tab100_h24_b14

theorem near100_h24_b14_ok : checkOptN 24 24 10 tab100_h24_b14 near100_h24_b14 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_b14 : ℚ := 3 / 2

theorem check100_h24_b14_ok : ForsPotential.checkSmallS 24 14 10 1132000 1267650600228229401496703205376 100 rho100_h24_b14 small100_h24_b14.cthr small100_h24_b14.B
    ((2 ^ 14 * near100_h24_b14.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
