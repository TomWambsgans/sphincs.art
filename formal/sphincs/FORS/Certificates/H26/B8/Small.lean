import FORS.Certificates.H26.B8.Data

/-! The certificate `h26_b8` (`Certificates/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h26_b8_ok : checkPT tab_h26_b8 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h26_b8_ok : checkRate 26 8 7677 2658455991569831745807614120560689152 tab_h26_b8 = true := by decide +kernel

theorem small_h26_b8_ok : checkOpt 26 8 24 10 tab_h26_b8 small_h26_b8 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h26_b8_ok : checkOptN 26 24 10 tab_h26_b8 near_h26_b8 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h26_b8_ok : ForsPotential.checkSmallF 26 8 10 7677 2658455991569831745807614120560689152 rho_h26_b8 small_h26_b8.cthr small_h26_b8.B
    ((2 ^ 8 * near_h26_b8.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h26_b8_0_ok : checkPT tabc_h26_b8_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h26_b8_1_ok : checkPT tabc_h26_b8_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h26_b8_0_ok : checkPT tabch_h26_b8_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
