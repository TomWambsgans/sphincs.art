import FORS.Certificates.H26.B26.Data

/-! The certificate `h26_b26` (`Certificates/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h26_b26_ok : checkPT tab_h26_b26 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h26_b26_ok : checkRate 26 26 1182000000 512487451133699472151040029945233408 tab_h26_b26 = true := by decide +kernel

theorem small_h26_b26_ok : checkOpt 26 26 24 10 tab_h26_b26 small_h26_b26 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h26_b26_ok : checkOptN 26 24 10 tab_h26_b26 near_h26_b26 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h26_b26_ok : ForsPotential.checkSmallF 26 26 10 1182000000 512487451133699472151040029945233408 rho_h26_b26 small_h26_b26.cthr small_h26_b26.B
    ((2 ^ 26 * near_h26_b26.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h26_b26_0_ok : checkPT tabc_h26_b26_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
