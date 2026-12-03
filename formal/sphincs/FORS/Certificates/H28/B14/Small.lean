import FORS.Certificates.H28.B14.Data

/-! The certificate `h28_b14` (`Certificates/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b14_ok : checkPT tab_h28_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b14_ok : checkRate 28 14 455600 1723795442083364420290692123923054592 tab_h28_b14 = true := by decide +kernel

theorem small_h28_b14_ok : checkOpt 28 14 24 10 tab_h28_b14 small_h28_b14 = true :=
    by decide +kernel

theorem near_h28_b14_ok : checkOptN 28 24 10 tab_h28_b14 near_h28_b14 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h28_b14_ok : ForsPotential.checkSmallF 28 14 10 455600 1723795442083364420290692123923054592 rho_h28_b14 small_h28_b14.cthr small_h28_b14.B
    ((2 ^ 14 * near_h28_b14.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h28_b14_0_ok : checkPT tabc_h28_b14_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h28_b14_1_ok : checkPT tabc_h28_b14_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h28_b14_0_ok : checkPT tabch_h28_b14_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
