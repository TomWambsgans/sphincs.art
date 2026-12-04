import FORS.Certificates.Compact.H28.Lk15.Data

/-! The certificate `c28_Lk15` (`Certificates/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c28_Lk15_ok : checkPT tab_c28_Lk15 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c28_Lk15_ok : checkRate 28 28 543300000 58744133097657355467060797016899584 tab_c28_Lk15 = true := by decide +kernel

theorem small_c28_Lk15_ok : checkOpt 28 28 15 11 tab_c28_Lk15 small_c28_Lk15 = true :=
    by decide +kernel

theorem near_c28_Lk15_ok : checkOptN 28 15 11 tab_c28_Lk15 near_c28_Lk15 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c28_Lk15_ok : ForsPotential.checkSmallF 28 28 11 543300000 58744133097657355467060797016899584 rho_c28_Lk15 small_c28_Lk15.cthr small_c28_Lk15.B
    ((2 ^ 28 * near_c28_Lk15.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c28_Lk15_0_ok : checkPT tabc_c28_Lk15_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
