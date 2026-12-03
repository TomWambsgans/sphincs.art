import FORS.Certificates.Build

/-! The certificate `h24_b20` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, kept subtree height 20, 59,000,000 signatures, 100 bits. -/
def tab100_h24_b20 : PoisT := poisOf 1037938976620544126977 220 221 255
    616942871249879821279257712874912449474609

theorem tab100_h24_b20_ok : checkPT tab100_h24_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_b20_ok : checkRate 24 20 59000000 1267650600228229401496703205376 tab100_h24_b20 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_b20 : Opt := .F (buildOpt 24 20 24 10 tab100_h24_b20
    (19951585 / 95780971304118053647396689196894323976171195136475136) 30798843526404812756738076041999584067584 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_b20_ok : checkOpt 24 20 24 10 tab100_h24_b20 small100_h24_b20 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_b20 : OptN := buildOptN 24 20 24 10 tab100_h24_b20

theorem near100_h24_b20_ok : checkOptN 24 24 10 tab100_h24_b20 near100_h24_b20 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_b20 : ℚ := 3 / 2

theorem check100_h24_b20_ok : ForsPotential.checkSmallS 24 20 10 59000000 1267650600228229401496703205376 100 rho100_h24_b20 small100_h24_b20.cthr small100_h24_b20.B
    ((2 ^ 20 * near100_h24_b20.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
