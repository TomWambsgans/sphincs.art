import FORS.Certificates.L159.H24.B24k32.Data

/-! The certificate `s20h24_b24k32` (`Certificates/L159/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h24_b24k32_ok : checkPT tab_s20h24_b24k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h24_b24k32_ok : checkRateD 160 24 24 342500000 5235167619463613363865871418299312306659524608 tab_s20h24_b24k32 = true := by decide +kernel

theorem small_s20h24_b24k32_ok : checkOptD 160 24 24 32 10 tab_s20h24_b24k32 small_s20h24_b24k32 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s20h24_b24k32_ok : checkOptN 24 32 10 tab_s20h24_b24k32 near_s20h24_b24k32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h24_b24k32_ok : ForsPotential.checkSmallFD 160 80 24 24 10 342500000 5235167619463613363865871418299312306659524608 rho_s20h24_b24k32 small_s20h24_b24k32.cthr small_s20h24_b24k32.B
    ((2 ^ 24 * near_s20h24_b24k32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h24_b24k32_0_ok : checkPT tabc_s20h24_b24k32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
