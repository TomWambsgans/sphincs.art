import FORS.Certificates.Build

/-! The certificate `h20_b14` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, kept subtree height 14, 987,800 signatures, 100 bits. -/
def tab100_h20_b14 : PoisT := poisOf 1112163927979152310273 220 228 255
    11034577510613011920083059779333676337232

theorem tab100_h20_b14_ok : checkPT tab100_h20_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b14_ok : checkRate 20 14 987800 1267650600228229401496703205376 tab100_h20_b14 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b14 : Opt := .F (buildOpt 20 14 24 10 tab100_h20_b14
    (11863283 / 748288838313422294120286634350736906063837462003712) 25898638029572647222743655651155682263040 1
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b14_ok : checkOpt 20 14 24 10 tab100_h20_b14 small100_h20_b14 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b14 : OptN := buildOptN 20 14 24 10 tab100_h20_b14

theorem near100_h20_b14_ok : checkOptN 20 24 10 tab100_h20_b14 near100_h20_b14 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b14 : ℚ := 3 / 2

theorem check100_h20_b14_ok : ForsPotential.checkSmallS 20 14 10 987800 1267650600228229401496703205376 100 rho100_h20_b14 small100_h20_b14.cthr small100_h20_b14.B
    ((2 ^ 14 * near100_h20_b14.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
