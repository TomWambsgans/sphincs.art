import FORS.Certificates.Compact.H28.Lk21.Data

/-! The certificate `c28_Lk21` (`Certificates/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c28_Lk21_ok : checkPT tab_c28_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c28_Lk21_ok : checkRate 28 28 6122000000 41538374868278621028243970633760768 tab_c28_Lk21 = true := by decide +kernel

theorem small_c28_Lk21_ok : checkOpt 28 28 21 11 tab_c28_Lk21 small_c28_Lk21 = true :=
    by decide +kernel

theorem near_c28_Lk21_ok : checkOptN 28 21 11 tab_c28_Lk21 near_c28_Lk21 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c28_Lk21_ok : ForsPotential.checkSmallF 28 28 11 6122000000 41538374868278621028243970633760768 rho_c28_Lk21 small_c28_Lk21.cthr small_c28_Lk21.B
    ((2 ^ 28 * near_c28_Lk21.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c28_Lk21_0_ok : checkPT tabc_c28_Lk21_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
