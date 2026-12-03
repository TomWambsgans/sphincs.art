import FORS.Certificates.Build

/-! The certificate `h26_b14` (`Certificates/Bits100/H26.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 26, kept subtree height 14, 1,212,000 signatures, 100 bits. -/
def tab100_h26_b14 : PoisT := poisOf 1364590687093268675585 220 254 255
    12584454462101206527501550837493479

theorem tab100_h26_b14_ok : checkPT tab100_h26_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h26_b14_ok : checkRate 26 14 1212000 1267650600228229401496703205376 tab100_h26_b14 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h26_b14 : Opt := .F (buildOpt 26 14 24 10 tab100_h26_b14
    (1 / 1532495540865888858358347027150309183618739122183602176) 91343852333181432387730302044767688728495783936 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h26_b14_ok : checkOpt 26 14 24 10 tab100_h26_b14 small100_h26_b14 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h26_b14 : OptN := buildOptN 26 14 24 10 tab100_h26_b14

theorem near100_h26_b14_ok : checkOptN 26 24 10 tab100_h26_b14 near100_h26_b14 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h26_b14 : ℚ := 3 / 2

theorem check100_h26_b14_ok : ForsPotential.checkSmallS 26 14 10 1212000 1267650600228229401496703205376 100 rho100_h26_b14 small100_h26_b14.cthr small100_h26_b14.B
    ((2 ^ 14 * near100_h26_b14.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
