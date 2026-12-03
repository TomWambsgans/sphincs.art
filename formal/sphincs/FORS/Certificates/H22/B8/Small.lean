import FORS.Certificates.H22.B8.Data

/-! The certificate `h22_b8` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b8_ok : checkPT tab_h22_b8 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b8_ok : checkRate 22 8 6547 2899066815757186627796221254160089088 tab_h22_b8 = true := by decide +kernel

theorem small_h22_b8_ok : checkOpt 22 8 24 10 tab_h22_b8 small_h22_b8 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h22_b8_ok : checkOptN 22 24 10 tab_h22_b8 near_h22_b8 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b8_ok : ForsPotential.checkSmallF 22 8 10 6547 2899066815757186627796221254160089088 rho_h22_b8 small_h22_b8.cthr small_h22_b8.B
    ((2 ^ 8 * near_h22_b8.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b8_0_ok : checkPT tabc_h22_b8_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h22_b8_1_ok : checkPT tabc_h22_b8_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h22_b8_0_ok : checkPT tabch_h22_b8_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
