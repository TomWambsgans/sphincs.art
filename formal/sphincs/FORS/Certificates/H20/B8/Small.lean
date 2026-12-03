import FORS.Certificates.H20.B8.Data

/-! The certificate `h20_b8` (`Certificates/H20.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h20_b8_ok : checkPT tab_h20_b8 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h20_b8_ok : checkRate 20 8 6036 2899066815757186627796221254160089088 tab_h20_b8 = true := by decide +kernel

theorem small_h20_b8_ok : checkOpt 20 8 24 10 tab_h20_b8 small_h20_b8 = true :=
    by decide +kernel

theorem near_h20_b8_ok : checkOptN 20 24 10 tab_h20_b8 near_h20_b8 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h20_b8_ok : ForsPotential.checkSmallF 20 8 10 6036 2899066815757186627796221254160089088 rho_h20_b8 small_h20_b8.cthr small_h20_b8.B
    ((2 ^ 8 * near_h20_b8.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h20_b8_0_ok : checkPT tabc_h20_b8_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h20_b8_1_ok : checkPT tabc_h20_b8_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h20_b8_0_ok : checkPT tabch_h20_b8_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
