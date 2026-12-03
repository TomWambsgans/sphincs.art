import FORS.Certificates.H24SW.Lk19.Data

/-! The certificate `h24_Lk19` (`Certificates/H24SW.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h24_Lk19_ok : checkPT tab_h24_Lk19 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h24_Lk19_ok : checkRate 24 24 16777216 790363695024114415431440669675094016 tab_h24_Lk19 = true := by decide +kernel

theorem small_h24_Lk19_ok : checkOpt 24 24 19 9 tab_h24_Lk19 small_h24_Lk19 = true :=
    by decide +kernel

theorem near_h24_Lk19_ok : checkOptN 24 19 9 tab_h24_Lk19 near_h24_Lk19 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h24_Lk19_ok : ForsPotential.checkSmallF 24 24 9 16777216 790363695024114415431440669675094016 rho_h24_Lk19 small_h24_Lk19.cthr small_h24_Lk19.B
    ((2 ^ 24 * near_h24_Lk19.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h24_Lk19_0_ok : checkPT tabc_h24_Lk19_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
