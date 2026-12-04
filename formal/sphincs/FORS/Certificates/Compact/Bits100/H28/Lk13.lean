import FORS.Certificates.Build

/-! The certificate `c28_Lk13` (`Certificates/Compact/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 28, layered (12 + 8 + 8), 13 FORS trees of height 11, 1,556,000,000 signatures, 100 bits. -/
def tab100_c28_Lk13 : PoisT := poisOf 106927505801216000257 220 99 255
    5119041221839528118069719264545614918701668560864965137684800071

theorem tab100_c28_Lk13_ok : checkPT tab100_c28_Lk13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c28_Lk13_ok : checkRate 28 28 1556000000 1267650600228229401496703205376 tab100_c28_Lk13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c28_Lk13 : Opt := .F (buildOpt 28 28 13 11 tab100_c28_Lk13
    (14107901 / 3064991081731777716716694054300618367237478244367204352) 5444517870735015415413993718908291383296 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c28_Lk13_ok : checkOpt 28 28 13 11 tab100_c28_Lk13 small100_c28_Lk13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c28_Lk13 : OptN := buildOptN 28 28 13 11 tab100_c28_Lk13

theorem near100_c28_Lk13_ok : checkOptN 28 13 11 tab100_c28_Lk13 near100_c28_Lk13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c28_Lk13 : ℚ := 3 / 2

theorem check100_c28_Lk13_ok : ForsPotential.checkSmallS 28 28 11 1556000000 1267650600228229401496703205376 100 rho100_c28_Lk13 small100_c28_Lk13.cthr small100_c28_Lk13.B
    ((2 ^ 28 * near100_c28_Lk13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
