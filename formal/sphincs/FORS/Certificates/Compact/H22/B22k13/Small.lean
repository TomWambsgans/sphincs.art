import FORS.Certificates.Compact.H22.B22k13.Data

/-! The certificate `c22_b22k13` (`Certificates/Compact/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c22_b22k13_ok : checkPT tab_c22_b22k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c22_b22k13_ok : checkRate 22 22 21550000 41538374868278621028243970633760768 tab_c22_b22k13 = true := by decide +kernel

theorem small_c22_b22k13_ok : checkOpt 22 22 13 13 tab_c22_b22k13 small_c22_b22k13 = true :=
    by decide +kernel

theorem near_c22_b22k13_ok : checkOptN 22 13 13 tab_c22_b22k13 near_c22_b22k13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c22_b22k13_ok : ForsPotential.checkSmallF 22 22 13 21550000 41538374868278621028243970633760768 rho_c22_b22k13 small_c22_b22k13.cthr small_c22_b22k13.B
    ((2 ^ 22 * near_c22_b22k13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c22_b22k13_0_ok : checkPT tabc_c22_b22k13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
