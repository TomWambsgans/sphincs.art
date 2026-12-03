import FORS.Certificates.H24.Lk23.Data

/-! The certificate `h24_Lk23` (`Certificates/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h24_Lk23_ok : checkPT tab_h24_Lk23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h24_Lk23_ok : checkRate 24 24 73380000 1449533407878593313898110627080044544 tab_h24_Lk23 = true := by decide +kernel

theorem small_h24_Lk23_ok : checkOpt 24 24 23 9 tab_h24_Lk23 small_h24_Lk23 = true :=
    by decide +kernel

theorem near_h24_Lk23_ok : checkOptN 24 23 9 tab_h24_Lk23 near_h24_Lk23 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h24_Lk23_ok : ForsPotential.checkSmallF 24 24 9 73380000 1449533407878593313898110627080044544 rho_h24_Lk23 small_h24_Lk23.cthr small_h24_Lk23.B
    ((2 ^ 24 * near_h24_Lk23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h24_Lk23_0_ok : checkPT tabc_h24_Lk23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
