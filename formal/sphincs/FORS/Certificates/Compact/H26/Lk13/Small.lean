import FORS.Certificates.Compact.H26.Lk13.Data

/-! The certificate `c26_Lk13` (`Certificates/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c26_Lk13_ok : checkPT tab_c26_Lk13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c26_Lk13_ok : checkRate 26 26 17950000 83076749736557242056487941267521536 tab_c26_Lk13 = true := by decide +kernel

theorem small_c26_Lk13_ok : checkOpt 26 26 13 11 tab_c26_Lk13 small_c26_Lk13 = true :=
    by decide +kernel

theorem near_c26_Lk13_ok : checkOptN 26 13 11 tab_c26_Lk13 near_c26_Lk13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c26_Lk13_ok : ForsPotential.checkSmallF 26 26 11 17950000 83076749736557242056487941267521536 rho_c26_Lk13 small_c26_Lk13.cthr small_c26_Lk13.B
    ((2 ^ 26 * near_c26_Lk13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c26_Lk13_0_ok : checkPT tabc_c26_Lk13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
