import FORS.Certificates.H20.B12.Data

/-! The certificate `h20_b12` (`Certificates/H20.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h20_b12_ok : checkPT tab_h20_b12 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h20_b12_ok : checkRate 20 12 86430 2437814892951219046425945785967312896 tab_h20_b12 = true := by decide +kernel

theorem small_h20_b12_ok : checkOpt 20 12 24 10 tab_h20_b12 small_h20_b12 = true :=
    by decide +kernel

theorem near_h20_b12_ok : checkOptN 20 24 10 tab_h20_b12 near_h20_b12 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h20_b12_ok : ForsPotential.checkSmallF 20 12 10 86430 2437814892951219046425945785967312896 rho_h20_b12 small_h20_b12.cthr small_h20_b12.B
    ((2 ^ 12 * near_h20_b12.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h20_b12_0_ok : checkPT tabc_h20_b12_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h20_b12_1_ok : checkPT tabc_h20_b12_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h20_b12_0_ok : checkPT tabch_h20_b12_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
