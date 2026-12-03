import FORS.Certificates.Build

/-! The certificate `h24_b24` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, full key, 821,300,000 signatures, 100 bits. -/
def tab100_h24_b24 : PoisT := poisOf 903028899892428804097 220 206 255
    925663764494274546120074789089056903087410075

theorem tab100_h24_b24_ok : checkPT tab100_h24_b24 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_b24_ok : checkRate 24 24 821300000 1267650600228229401496703205376 tab100_h24_b24 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_b24 : Opt := .F (buildOpt 24 24 24 10 tab100_h24_b24
    (14107901 / 766247770432944429179173513575154591809369561091801088) 21778071482940061661655974875633165533184 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_b24_ok : checkOpt 24 24 24 10 tab100_h24_b24 small100_h24_b24 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_b24 : OptN := buildOptN 24 24 24 10 tab100_h24_b24

theorem near100_h24_b24_ok : checkOptN 24 24 10 tab100_h24_b24 near100_h24_b24 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_b24 : ℚ := 3 / 2

theorem check100_h24_b24_ok : ForsPotential.checkSmallS 24 24 10 821300000 1267650600228229401496703205376 100 rho100_h24_b24 small100_h24_b24.cthr small100_h24_b24.B
    ((2 ^ 24 * near100_h24_b24.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
