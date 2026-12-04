import FORS.Certificates.Compact.H26.B26k13.Data

/-! The certificate `c26_b26k13` (`Certificates/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c26_b26k13_ok : checkPT tab_c26_b26k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c26_b26k13_ok : checkRate 26 26 345500000 41538374868278621028243970633760768 tab_c26_b26k13 = true := by decide +kernel

theorem small_c26_b26k13_ok : checkOpt 26 26 13 13 tab_c26_b26k13 small_c26_b26k13 = true :=
    by decide +kernel

theorem near_c26_b26k13_ok : checkOptN 26 13 13 tab_c26_b26k13 near_c26_b26k13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c26_b26k13_ok : ForsPotential.checkSmallF 26 26 13 345500000 41538374868278621028243970633760768 rho_c26_b26k13 small_c26_b26k13.cthr small_c26_b26k13.B
    ((2 ^ 26 * near_c26_b26k13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c26_b26k13_0_ok : checkPT tabc_c26_b26k13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
