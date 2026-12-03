import FORS.Certificates.Build

/-! The certificate `h20_b13` (`Certificates/Bits100/H20.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 20, kept subtree height 13, 511,100 signatures, 100 bits. -/
def tab100_h20_b13 : PoisT := poisOf 1150894884774546964481 220 232 255
    1351782886300274435630751896958919502998

theorem tab100_h20_b13_ok : checkPT tab100_h20_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h20_b13_ok : checkRate 20 13 511100 1267650600228229401496703205376 tab100_h20_b13 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h20_b13 : Opt := .F (buildOpt 20 13 24 10 tab100_h20_b13
    (11863283 / 374144419156711147060143317175368453031918731001856) 18313102510705088308843254423375130394624 2
    (3 / 680564733841876926926749214863536422912))

theorem small100_h20_b13_ok : checkOpt 20 13 24 10 tab100_h20_b13 small100_h20_b13 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h20_b13 : OptN := buildOptN 20 13 24 10 tab100_h20_b13

theorem near100_h20_b13_ok : checkOptN 20 24 10 tab100_h20_b13 near100_h20_b13 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h20_b13 : ℚ := 3 / 2

theorem check100_h20_b13_ok : ForsPotential.checkSmallS 20 13 10 511100 1267650600228229401496703205376 100 rho100_h20_b13 small100_h20_b13.cthr small100_h20_b13.B
    ((2 ^ 13 * near100_h20_b13.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
