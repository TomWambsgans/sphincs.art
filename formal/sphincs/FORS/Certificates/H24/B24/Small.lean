import FORS.Certificates.H24.B24.Data

/-! The certificate `h24_b24` (`Certificates/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h24_b24_ok : checkPT tab_h24_b24 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h24_b24_ok : checkRate 24 24 293000000 609453723237804761606486446491828224 tab_h24_b24 = true := by decide +kernel

theorem small_h24_b24_ok : checkOpt 24 24 24 10 tab_h24_b24 small_h24_b24 = true :=
    checkOptF_build (by decide +kernel)

theorem near_h24_b24_ok : checkOptN 24 24 10 tab_h24_b24 near_h24_b24 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h24_b24_ok : ForsPotential.checkSmallF 24 24 10 293000000 609453723237804761606486446491828224 rho_h24_b24 small_h24_b24.cthr small_h24_b24.B
    ((2 ^ 24 * near_h24_b24.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h24_b24_0_ok : checkPT tabc_h24_b24_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
