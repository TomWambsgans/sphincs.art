import FORS.Certificates.H28.B28.Data

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b28_ok : checkPT tab_h28_b28 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b28_ok : checkRate 28 28 4731000000 139717882088801910955548427853758464 tab_h28_b28 = true := by decide +kernel

theorem small_h28_b28_ok : checkOpt 28 28 24 10 tab_h28_b28 small_h28_b28 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h28_b28_ok : checkOptN 28 24 10 tab_h28_b28 near_h28_b28 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h28_b28_ok : ForsPotential.checkSmallF 28 28 10 4731000000 139717882088801910955548427853758464 rho_h28_b28 small_h28_b28.cthr small_h28_b28.B
    ((2 ^ 28 * near_h28_b28.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h28_b28_0_ok : checkPT tabc_h28_b28_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
