import FORS.Certificates.Build

/-! The certificate `c26_Lk13` (`Certificates/Compact/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 26, layered (10 + 8 + 8), 13 FORS trees of height 11, 389,100,000 signatures, 100 bits. -/
def tab100_c26_Lk13 : PoisT := poisOf 106954993591910401025 220 99 255
    5111418936454635098563948664353769917086592901091444074508517781

theorem tab100_c26_Lk13_ok : checkPT tab100_c26_Lk13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c26_Lk13_ok : checkRate 26 26 389100000 1267650600228229401496703205376 tab100_c26_Lk13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c26_Lk13 : Opt := .F (buildOpt 26 26 13 11 tab100_c26_Lk13
    (14107901 / 766247770432944429179173513575154591809369561091801088) 5444517870735015415413993718908291383296 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c26_Lk13_ok : checkOpt 26 26 13 11 tab100_c26_Lk13 small100_c26_Lk13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c26_Lk13 : OptN := buildOptN 26 26 13 11 tab100_c26_Lk13

theorem near100_c26_Lk13_ok : checkOptN 26 13 11 tab100_c26_Lk13 near100_c26_Lk13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c26_Lk13 : ℚ := 3 / 2

theorem check100_c26_Lk13_ok : ForsPotential.checkSmallS 26 26 11 389100000 1267650600228229401496703205376 100 rho100_c26_Lk13 small100_c26_Lk13.cthr small100_c26_Lk13.B
    ((2 ^ 26 * near100_c26_Lk13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
