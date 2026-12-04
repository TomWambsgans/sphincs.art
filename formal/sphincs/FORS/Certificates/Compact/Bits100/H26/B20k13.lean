import FORS.Certificates.Build

/-! The certificate `c26_b20k13` (`Certificates/Compact/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, compact, height 26, kept subtree height 20, 13 FORS trees of height 13, 51,600,000 signatures, 100 bits. -/
def tab100_c26_b20k13 : PoisT := poisOf 907756799891865730049 220 207 255
    716380242454040274328228264289379854925495774

theorem tab100_c26_b20k13_ok : checkPT tab100_c26_b20k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_c26_b20k13_ok : checkRate 26 20 51600000 1267650600228229401496703205376 tab100_c26_b20k13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_c26_b20k13 : Opt := .F (buildOpt 26 20 13 13 tab100_c26_b20k13
    (1 / 1532495540865888858358347027150309183618739122183602176) 1427247692705959881058285969449495136382746624 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_c26_b20k13_ok : checkOpt 26 20 13 13 tab100_c26_b20k13 small100_c26_b20k13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_c26_b20k13 : OptN := buildOptN 26 20 13 13 tab100_c26_b20k13

theorem near100_c26_b20k13_ok : checkOptN 26 13 13 tab100_c26_b20k13 near100_c26_b20k13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_c26_b20k13 : ℚ := 3 / 2

theorem check100_c26_b20k13_ok : ForsPotential.checkSmallS 26 20 13 51600000 1267650600228229401496703205376 100 rho100_c26_b20k13 small100_c26_b20k13.cthr small100_c26_b20k13.B
    ((2 ^ 20 * near100_c26_b20k13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
