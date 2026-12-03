import FORS.Certificates.H28.B20.Data

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b20_ok : checkPT tab_h28_b20 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b20_ok : checkRate 28 20 24710000 790363695024114415431440669675094016 tab_h28_b20 = true := by decide +kernel

theorem small_h28_b20_ok : checkOpt 28 20 24 10 tab_h28_b20 small_h28_b20 = true :=
    by decide +kernel

theorem near_h28_b20_ok : checkOptN 28 24 10 tab_h28_b20 near_h28_b20 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h28_b20_ok : ForsPotential.checkSmallF 28 20 10 24710000 790363695024114415431440669675094016 rho_h28_b20 small_h28_b20.cthr small_h28_b20.B
    ((2 ^ 20 * near_h28_b20.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h28_b20_0_ok : checkPT tabc_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h28_b20_1_ok : checkPT tabc_h28_b20_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h28_b20_0_ok : checkPT tabch_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
