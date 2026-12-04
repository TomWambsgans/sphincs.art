import FORS.Certificates.L159.H28.Lk21.Data

/-! The certificate `s20h28_Lk21` (`Certificates/L159/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h28_Lk21_ok : checkPT tab_s20h28_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h28_Lk21_ok : checkRateD 160 28 28 1253000000 848646555518572336410048851604716936111325184 tab_s20h28_Lk21 = true := by decide +kernel

theorem small_s20h28_Lk21_ok : checkOptD 160 28 28 21 11 tab_s20h28_Lk21 small_s20h28_Lk21 = true :=
    by decide +kernel

theorem near_s20h28_Lk21_ok : checkOptN 28 21 11 tab_s20h28_Lk21 near_s20h28_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h28_Lk21_ok : ForsPotential.checkSmallFD 160 80 28 28 11 1253000000 848646555518572336410048851604716936111325184 rho_s20h28_Lk21 small_s20h28_Lk21.cthr small_s20h28_Lk21.B
    ((2 ^ 28 * near_s20h28_Lk21.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h28_Lk21_0_ok : checkPT tabc_s20h28_Lk21_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
