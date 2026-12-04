import FORS.Certificates.L159.H24.Lk26.Data

/-! The certificate `s20h24_Lk26` (`Certificates/L159/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h24_Lk26_ok : checkPT tab_s20h24_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h24_Lk26_ok : checkRateD 160 24 24 23720000 10470335238927226727731742836598624613319049216 tab_s20h24_Lk26 = true := by decide +kernel

theorem small_s20h24_Lk26_ok : checkOptD 160 24 24 26 9 tab_s20h24_Lk26 small_s20h24_Lk26 = true :=
    by decide +kernel

theorem near_s20h24_Lk26_ok : checkOptN 24 26 9 tab_s20h24_Lk26 near_s20h24_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h24_Lk26_ok : ForsPotential.checkSmallFD 160 80 24 24 9 23720000 10470335238927226727731742836598624613319049216 rho_s20h24_Lk26 small_s20h24_Lk26.cthr small_s20h24_Lk26.B
    ((2 ^ 24 * near_s20h24_Lk26.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h24_Lk26_0_ok : checkPT tabc_s20h24_Lk26_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
