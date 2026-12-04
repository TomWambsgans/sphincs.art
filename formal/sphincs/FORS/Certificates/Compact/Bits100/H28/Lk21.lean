import FORS.Certificates.Build

/-! The certificate `c28_Lk21` (`Certificates/Compact/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 28, layered (12 + 8 + 8), 21 FORS trees of height 11, 18,250,000,000 signatures, 100 bits. -/
def tab100_c28_Lk21 : PoisT := poisOf 1254130450432000000257 220 243 255
    5016680341845816245536315528662774059

theorem tab100_c28_Lk21_ok : checkPT tab100_c28_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c28_Lk21_ok : checkRate 28 28 18250000000 1267650600228229401496703205376 tab100_c28_Lk21 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c28_Lk21 : Opt := .F (buildOpt 28 28 21 11 tab100_c28_Lk21
    (1 / 1532495540865888858358347027150309183618739122183602176) 5575186299632655785383929568162090376495104 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c28_Lk21_ok : checkOpt 28 28 21 11 tab100_c28_Lk21 small100_c28_Lk21 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c28_Lk21 : OptN := buildOptN 28 28 21 11 tab100_c28_Lk21

theorem near100_c28_Lk21_ok : checkOptN 28 21 11 tab100_c28_Lk21 near100_c28_Lk21 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c28_Lk21 : ℚ := 3 / 2

theorem check100_c28_Lk21_ok : ForsPotential.checkSmallS 28 28 11 18250000000 1267650600228229401496703205376 100 rho100_c28_Lk21 small100_c28_Lk21.cthr small100_c28_Lk21.B
    ((2 ^ 28 * near100_c28_Lk21.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
