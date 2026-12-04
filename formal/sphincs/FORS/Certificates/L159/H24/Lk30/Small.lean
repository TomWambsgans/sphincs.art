import FORS.Certificates.L159.H24.Lk30.Data

/-! The certificate `s20h24_Lk30` (`Certificates/L159/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h24_Lk30_ok : checkPT tab_s20h24_Lk30 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h24_Lk30_ok : checkRateD 160 24 24 71220000 11417981541647679048466287755595961091061972992 tab_s20h24_Lk30 = true := by decide +kernel

theorem small_s20h24_Lk30_ok : checkOptD 160 24 24 30 9 tab_s20h24_Lk30 small_s20h24_Lk30 = true :=
    by decide +kernel

theorem near_s20h24_Lk30_ok : checkOptN 24 30 9 tab_s20h24_Lk30 near_s20h24_Lk30 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h24_Lk30_ok : ForsPotential.checkSmallFD 160 80 24 24 9 71220000 11417981541647679048466287755595961091061972992 rho_s20h24_Lk30 small_s20h24_Lk30.cthr small_s20h24_Lk30.B
    ((2 ^ 24 * near_s20h24_Lk30.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h24_Lk30_0_ok : checkPT tabc_s20h24_Lk30_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
