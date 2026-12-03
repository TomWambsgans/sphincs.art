import FORS.Certificates.Build

/-! The certificate `h28_b20` (`Certificates/Bits100/H28.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 28, kept subtree height 20, 67,710,000 signatures, 100 bits. -/
def tab100_h28_b20 : PoisT := poisOf 1191166917067407490817 220 237 255
    152326830256887557229343091886555700338

theorem tab100_h28_b20_ok : checkPT tab100_h28_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h28_b20_ok : checkRate 28 20 67710000 1267650600228229401496703205376 tab100_h28_b20 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h28_b20 : Opt := .F (buildOpt 28 20 24 10 tab100_h28_b20
    (11863283 / 95780971304118053647396689196894323976171195136475136) 6474659507393161805685913912788920565760 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h28_b20_ok : checkOpt 28 20 24 10 tab100_h28_b20 small100_h28_b20 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h28_b20 : OptN := buildOptN 28 20 24 10 tab100_h28_b20

theorem near100_h28_b20_ok : checkOptN 28 24 10 tab100_h28_b20 near100_h28_b20 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h28_b20 : ℚ := 3 / 2

theorem check100_h28_b20_ok : ForsPotential.checkSmallS 28 20 10 67710000 1267650600228229401496703205376 100 rho100_h28_b20 small100_h28_b20.cthr small100_h28_b20.B
    ((2 ^ 20 * near100_h28_b20.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
