import FORS.Certificates.H26.B14.Data

/-! The certificate `h26_b14` (`Certificates/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h26_b14_ok : checkPT tab_h26_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h26_b14_ok : checkRate 26 14 419700 1723795442083364420290692123923054592 tab_h26_b14 = true := by decide +kernel

theorem small_h26_b14_ok : checkOpt 26 14 24 10 tab_h26_b14 small_h26_b14 = true :=
    by decide +kernel

theorem near_h26_b14_ok : checkOptN 26 24 10 tab_h26_b14 near_h26_b14 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h26_b14_ok : ForsPotential.checkSmallF 26 14 10 419700 1723795442083364420290692123923054592 rho_h26_b14 small_h26_b14.cthr small_h26_b14.B
    ((2 ^ 14 * near_h26_b14.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h26_b14_0_ok : checkPT tabc_h26_b14_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h26_b14_1_ok : checkPT tabc_h26_b14_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h26_b14_0_ok : checkPT tabch_h26_b14_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
