import FORS.Certificates.Build

/-! The certificate `h24_Lk23` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, layered (10 + 7 + 7), 23 FORS trees of height 9, 296,100,000 signatures, 100 bits. -/
def tab100_h24_Lk23 : PoisT := poisOf 325565392984473604097 220 136 255
    36455564374278119606491351767070498089583413501060136491571

theorem tab100_h24_Lk23_ok : checkPT tab100_h24_Lk23 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_Lk23_ok : checkRate 24 24 296100000 1267650600228229401496703205376 tab100_h24_Lk23 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_Lk23 : Opt := .F (buildOpt 24 24 23 9 tab100_h24_Lk23
    (1 / 22835963083295358096932575511191922182123945984) 9156551255352544154421627211687565197312 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_Lk23_ok : checkOpt 24 24 23 9 tab100_h24_Lk23 small100_h24_Lk23 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_Lk23 : OptN := buildOptN 24 24 23 9 tab100_h24_Lk23

theorem near100_h24_Lk23_ok : checkOptN 24 23 9 tab100_h24_Lk23 near100_h24_Lk23 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_Lk23 : ℚ := 3 / 2

theorem check100_h24_Lk23_ok : ForsPotential.checkSmallS 24 24 9 296100000 1267650600228229401496703205376 100 rho100_h24_Lk23 small100_h24_Lk23.cthr small100_h24_Lk23.B
    ((2 ^ 24 * near100_h24_Lk23.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
