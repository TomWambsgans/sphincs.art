import FORS.Certificates.H22.B20.Data

/-! The certificate `h22_b20` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b20_ok : checkPT tab_h22_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b20_ok : checkRate 22 20 19240000 939906129562517687472972752270393344 tab_h22_b20 = true := by decide +kernel

theorem small_h22_b20_ok : checkOpt 22 20 24 10 tab_h22_b20 small_h22_b20 = true :=
    by decide +kernel

theorem near_h22_b20_ok : checkOptN 22 24 10 tab_h22_b20 near_h22_b20 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b20_ok : ForsPotential.checkSmallF 22 20 10 19240000 939906129562517687472972752270393344 rho_h22_b20 small_h22_b20.cthr small_h22_b20.B
    ((2 ^ 20 * near_h22_b20.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b20_0_ok : checkPT tabc_h22_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h22_b20_1_ok : checkPT tabc_h22_b20_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h22_b20_0_ok : checkPT tabch_h22_b20_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
