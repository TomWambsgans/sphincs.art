import FORS.Certificates.Build

/-! The certificate `h26_b26` (`Certificates/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 26, full key, 3,285,000,000 signatures, 100 bits. -/
def tab100_h26_b26 : PoisT := poisOf 902973924311040001025 220 206 255
    928426572347109285140412078274123902455130545

theorem tab100_h26_b26_ok : checkPT tab100_h26_b26 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h26_b26_ok : checkRate 26 26 3285000000 1267650600228229401496703205376 tab100_h26_b26 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h26_b26 : Opt := .F (buildOpt 26 26 24 10 tab100_h26_b26
    (14107901 / 3064991081731777716716694054300618367237478244367204352) 21778071482940061661655974875633165533184 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h26_b26_ok : checkOpt 26 26 24 10 tab100_h26_b26 small100_h26_b26 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h26_b26 : OptN := buildOptN 26 26 24 10 tab100_h26_b26

theorem near100_h26_b26_ok : checkOptN 26 24 10 tab100_h26_b26 near100_h26_b26 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h26_b26 : ℚ := 3 / 2

theorem check100_h26_b26_ok : ForsPotential.checkSmallS 26 26 10 3285000000 1267650600228229401496703205376 100 rho100_h26_b26 small100_h26_b26.cthr small100_h26_b26.B
    ((2 ^ 26 * near100_h26_b26.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
