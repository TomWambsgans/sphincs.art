import FORS.Certificates.Build

/-! The certificate `c28_Lk15` (`Certificates/Compact/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 28, layered (12 + 8 + 8), 15 FORS trees of height 11, 3,956,000,000 signatures, 100 bits. -/
def tab100_c28_Lk15 : PoisT := poisOf 271854249967616000257 220 128 255
    670337288785923889867333182644908080915283919343516950059788

theorem tab100_c28_Lk15_ok : checkPT tab100_c28_Lk15 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c28_Lk15_ok : checkRate 28 28 3956000000 1267650600228229401496703205376 tab100_c28_Lk15 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c28_Lk15 : Opt := .F (buildOpt 28 28 15 11 tab100_c28_Lk15
    (1 / 730750818665451459101842416358141509827966271488) 18313102510705088308843254423375130394624 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c28_Lk15_ok : checkOpt 28 28 15 11 tab100_c28_Lk15 small100_c28_Lk15 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c28_Lk15 : OptN := buildOptN 28 28 15 11 tab100_c28_Lk15

theorem near100_c28_Lk15_ok : checkOptN 28 15 11 tab100_c28_Lk15 near100_c28_Lk15 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c28_Lk15 : ℚ := 3 / 2

theorem check100_c28_Lk15_ok : ForsPotential.checkSmallS 28 28 11 3956000000 1267650600228229401496703205376 100 rho100_c28_Lk15 small100_c28_Lk15.cthr small100_c28_Lk15.B
    ((2 ^ 28 * near100_c28_Lk15.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
