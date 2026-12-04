import FORS.Certificates.Build

/-! The certificate `c28_b20k16` (`Certificates/Compact/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 28, kept subtree height 20, 16 FORS trees of height 13, 122,700,000 signatures, 100 bits. -/
def tab100_c28_b20k16 : PoisT := poisOf 2158561227649843330817 220 328 255
    2554265496020217

theorem tab100_c28_b20k16_ok : checkPT tab100_c28_b20k16 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c28_b20k16_ok : checkRate 28 20 122700000 1267650600228229401496703205376 tab100_c28_b20k16 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c28_b20k16 : Opt := .F (buildOpt 28 20 16 13 tab100_c28_b20k16
    (1 / 1532495540865888858358347027150309183618739122183602176) 1427247692705959881058285969449495136382746624 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c28_b20k16_ok : checkOpt 28 20 16 13 tab100_c28_b20k16 small100_c28_b20k16 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c28_b20k16 : OptN := buildOptN 28 20 16 13 tab100_c28_b20k16

theorem near100_c28_b20k16_ok : checkOptN 28 16 13 tab100_c28_b20k16 near100_c28_b20k16 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c28_b20k16 : ℚ := 3 / 2

theorem check100_c28_b20k16_ok : ForsPotential.checkSmallS 28 20 13 122700000 1267650600228229401496703205376 100 rho100_c28_b20k16 small100_c28_b20k16.cthr small100_c28_b20k16.B
    ((2 ^ 20 * near100_c28_b20k16.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
