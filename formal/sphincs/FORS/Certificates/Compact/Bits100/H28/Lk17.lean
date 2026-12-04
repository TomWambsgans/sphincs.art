import FORS.Certificates.Build

/-! The certificate `c28_Lk17` (`Certificates/Compact/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 28, layered (12 + 8 + 8), 17 FORS trees of height 11, 7,589,000,000 signatures, 100 bits. -/
def tab100_c28_Lk17 : PoisT := poisOf 521512108949504000257 220 162 255
    888302115656429130067787142365392846823829199799194291

theorem tab100_c28_Lk17_ok : checkPT tab100_c28_Lk17 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c28_Lk17_ok : checkRate 28 28 7589000000 1267650600228229401496703205376 tab100_c28_Lk17 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c28_Lk17 : Opt := .F (buildOpt 28 28 17 11 tab100_c28_Lk17
    (11863283 / 12259964326927110866866776217202473468949912977468817408) 15399421763202406378369038020999792033792 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c28_Lk17_ok : checkOpt 28 28 17 11 tab100_c28_Lk17 small100_c28_Lk17 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c28_Lk17 : OptN := buildOptN 28 28 17 11 tab100_c28_Lk17

theorem near100_c28_Lk17_ok : checkOptN 28 17 11 tab100_c28_Lk17 near100_c28_Lk17 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c28_Lk17 : ℚ := 3 / 2

theorem check100_c28_Lk17_ok : ForsPotential.checkSmallS 28 28 11 7589000000 1267650600228229401496703205376 100 rho100_c28_Lk17 small100_c28_Lk17.cthr small100_c28_Lk17.B
    ((2 ^ 28 * near100_c28_Lk17.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
