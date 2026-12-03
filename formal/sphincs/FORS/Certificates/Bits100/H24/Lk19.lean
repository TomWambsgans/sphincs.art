import FORS.Certificates.Build

/-! The certificate `h24_Lk19` (`Certificates/Bits100/H24.lean`). -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-- Poisson table, height 24, layered (10 + 7 + 7), 19 FORS trees of height 9, 126,800,000 signatures, 100 bits. -/
def tab100_h24_Lk19 : PoisT := poisOf 139418074401996804097 220 106 255
    879545402587261381892028828075466427047086761762505087933620714

theorem tab100_h24_Lk19_ok : checkPT tab100_h24_Lk19 = true := checkPT_poisOf (by decide +kernel)

theorem rate100_h24_Lk19_ok : checkRate 24 24 126800000 1267650600228229401496703205376 tab100_h24_Lk19 = true := by decide +kernel

/-- The small-route option at baseline `ρ / 2^128`. -/
def small100_h24_Lk19 : Opt := .F (buildOpt 24 24 19 9 tab100_h24_Lk19
    (19951585 / 383123885216472214589586756787577295904684780545900544) 7699710881601203189184519010499896016896 0
    (3 / 680564733841876926926749214863536422912))

theorem small100_h24_Lk19_ok : checkOpt 24 24 19 9 tab100_h24_Lk19 small100_h24_Lk19 = true :=
    checkOptF_build (by decide +kernel)

/-- The near certificate. -/
def near100_h24_Lk19 : OptN := buildOptN 24 24 19 9 tab100_h24_Lk19

theorem near100_h24_Lk19_ok : checkOptN 24 19 9 tab100_h24_Lk19 near100_h24_Lk19 = true :=
    checkOptN_build (by decide +kernel)

/-- The plain rate `ρ`. -/
def rho100_h24_Lk19 : ℚ := 3 / 2

theorem check100_h24_Lk19_ok : ForsPotential.checkSmallS 24 24 9 126800000 1267650600228229401496703205376 100 rho100_h24_Lk19 small100_h24_Lk19.cthr small100_h24_Lk19.B
    ((2 ^ 24 * near100_h24_Lk19.En : ℚ) / 2) = true := by decide +kernel

end FORS.Security.H0
