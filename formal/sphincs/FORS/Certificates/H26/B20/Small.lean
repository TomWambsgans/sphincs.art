import FORS.Certificates.H26.B20.Data

/-! The certificate `h26_b20` (`Certificates/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h26_b20_ok : checkPT tab_h26_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h26_b20_ok : checkRate 26 20 22750000 861897721041682210145346061961527296 tab_h26_b20 = true := by decide +kernel

theorem small_h26_b20_ok : checkOpt 26 20 24 10 tab_h26_b20 small_h26_b20 = true :=
    by decide +kernel

theorem near_h26_b20_ok : checkOptN 26 24 10 tab_h26_b20 near_h26_b20 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h26_b20_ok : ForsPotential.checkSmallF 26 20 10 22750000 861897721041682210145346061961527296 rho_h26_b20 small_h26_b20.cthr small_h26_b20.B
    ((2 ^ 20 * near_h26_b20.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h26_b20_0_ok : checkPT tabc_h26_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h26_b20_1_ok : checkPT tabc_h26_b20_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h26_b20_0_ok : checkPT tabch_h26_b20_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
