import FORS.Certificates.L159.H28.Lk22.Data

/-! The certificate `s20h28_Lk22` (`Certificates/L159/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h28_Lk22_ok : checkPT tab_s20h28_Lk22 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h28_Lk22_ok : checkRateD 160 28 28 443700000 3394586222074289345640195406418867744445300736 tab_s20h28_Lk22 = true := by decide +kernel

theorem small_s20h28_Lk22_ok : checkOptD 160 28 28 22 10 tab_s20h28_Lk22 small_s20h28_Lk22 = true :=
    by decide +kernel

theorem near_s20h28_Lk22_ok : checkOptN 28 22 10 tab_s20h28_Lk22 near_s20h28_Lk22 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h28_Lk22_ok : ForsPotential.checkSmallFD 160 80 28 28 10 443700000 3394586222074289345640195406418867744445300736 rho_s20h28_Lk22 small_s20h28_Lk22.cthr small_s20h28_Lk22.B
    ((2 ^ 28 * near_s20h28_Lk22.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h28_Lk22_0_ok : checkPT tabc_s20h28_Lk22_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
