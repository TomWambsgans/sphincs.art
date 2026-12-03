import FORS.Certificates.H22.B22.Data

/-! The certificate `h22_b22` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b22_ok : checkPT tab_h22_b22 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b22_ok : checkRate 22 22 72220000 724766703939296656949055313540022272 tab_h22_b22 = true := by decide +kernel

theorem small_h22_b22_ok : checkOpt 22 22 24 10 tab_h22_b22 small_h22_b22 = true :=
    by decide +kernel

theorem near_h22_b22_ok : checkOptN 22 24 10 tab_h22_b22 near_h22_b22 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b22_ok : ForsPotential.checkSmallF 22 22 10 72220000 724766703939296656949055313540022272 rho_h22_b22 small_h22_b22.cthr small_h22_b22.B
    ((2 ^ 22 * near_h22_b22.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b22_0_ok : checkPT tabc_h22_b22_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
