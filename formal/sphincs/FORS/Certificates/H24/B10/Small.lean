import FORS.Certificates.H24.B10.Data

/-! The certificate `h24_b10` (`Certificates/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h24_b10_ok : checkPT tab_h24_b10 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h24_b10_ok : checkRate 24 10 26860 2658455991569831745807614120560689152 tab_h24_b10 = true := by decide +kernel

theorem small_h24_b10_ok : checkOpt 24 10 24 10 tab_h24_b10 small_h24_b10 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h24_b10_ok : checkOptN 24 24 10 tab_h24_b10 near_h24_b10 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h24_b10_ok : ForsPotential.checkSmallF 24 10 10 26860 2658455991569831745807614120560689152 rho_h24_b10 small_h24_b10.cthr small_h24_b10.B
    ((2 ^ 10 * near_h24_b10.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h24_b10_0_ok : checkPT tabc_h24_b10_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h24_b10_1_ok : checkPT tabc_h24_b10_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h24_b10_0_ok : checkPT tabch_h24_b10_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
