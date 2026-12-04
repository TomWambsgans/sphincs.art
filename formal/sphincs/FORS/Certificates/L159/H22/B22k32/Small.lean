import FORS.Certificates.L159.H22.B22k32.Data

/-! The certificate `s20h22_b22k32` (`Certificates/L159/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h22_b22k32_ok : checkPT tab_s20h22_b22k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h22_b22k32_ok : checkRateD 160 22 22 83930000 6225698581297987021676647419498843290703233024 tab_s20h22_b22k32 = true := by decide +kernel

theorem small_s20h22_b22k32_ok : checkOptD 160 22 22 32 10 tab_s20h22_b22k32 small_s20h22_b22k32 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s20h22_b22k32_ok : checkOptN 22 32 10 tab_s20h22_b22k32 near_s20h22_b22k32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h22_b22k32_ok : ForsPotential.checkSmallFD 160 80 22 22 10 83930000 6225698581297987021676647419498843290703233024 rho_s20h22_b22k32 small_s20h22_b22k32.cthr small_s20h22_b22k32.B
    ((2 ^ 22 * near_s20h22_b22k32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h22_b22k32_0_ok : checkPT tabc_s20h22_b22k32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
