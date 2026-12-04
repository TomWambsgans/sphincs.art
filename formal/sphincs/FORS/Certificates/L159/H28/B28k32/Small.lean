import FORS.Certificates.L159.H28.B28k32.Data

/-! The certificate `s20h28_b28k32` (`Certificates/L159/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h28_b28k32_ok : checkPT tab_s20h28_b28k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h28_b28k32_ok : checkRateD 160 28 28 5696000000 2854495385411919762116571938898990272765493248 tab_s20h28_b28k32 = true := by decide +kernel

theorem small_s20h28_b28k32_ok : checkOptD 160 28 28 32 10 tab_s20h28_b28k32 small_s20h28_b28k32 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s20h28_b28k32_ok : checkOptN 28 32 10 tab_s20h28_b28k32 near_s20h28_b28k32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h28_b28k32_ok : ForsPotential.checkSmallFD 160 80 28 28 10 5696000000 2854495385411919762116571938898990272765493248 rho_s20h28_b28k32 small_s20h28_b28k32.cthr small_s20h28_b28k32.B
    ((2 ^ 28 * near_s20h28_b28k32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h28_b28k32_0_ok : checkPT tabc_s20h28_b28k32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
