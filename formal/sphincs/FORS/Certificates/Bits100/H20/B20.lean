import FORS.Certificates.Build

/-! The certificate `h20_b20` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, full key, 51,330,000 signatures, 100 bits. -/
def tab100_h20_b20 : PoisT := poisOf 903006909659873345537 220 206 255
    926767899676651529607565824585976876773169371

theorem tab100_h20_b20_ok : checkPT tab100_h20_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b20_ok : checkRate 20 20 51330000 1267650600228229401496703205376 tab100_h20_b20 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b20 : Opt := .F (buildOpt 20 20 24 10 tab100_h20_b20
    (14107901 / 47890485652059026823698344598447161988085597568237568) 21778071482940061661655974875633165533184 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b20_ok : checkOpt 20 20 24 10 tab100_h20_b20 small100_h20_b20 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b20 : OptN := buildOptN 20 20 24 10 tab100_h20_b20

theorem near100_h20_b20_ok : checkOptN 20 24 10 tab100_h20_b20 near100_h20_b20 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b20 : ℚ := 3 / 2

theorem check100_h20_b20_ok : ForsPotential.checkSmallS 20 20 10 51330000 1267650600228229401496703205376 100 rho100_h20_b20 small100_h20_b20.cthr small100_h20_b20.B
    ((2 ^ 20 * near100_h20_b20.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
