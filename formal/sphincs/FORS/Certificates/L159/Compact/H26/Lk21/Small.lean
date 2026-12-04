import FORS.Certificates.L159.Compact.H26.Lk21.Data

/-! The certificate `c20h26_Lk21` (`Certificates/L159/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h26_Lk21_ok : checkPT tab_c20h26_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h26_Lk21_ok : checkRateD 160 26 26 303900000 1308791904865903340966467854574828076664881152 tab_c20h26_Lk21 = true := by decide +kernel

theorem small_c20h26_Lk21_ok : checkOptD 160 26 26 21 11 tab_c20h26_Lk21 small_c20h26_Lk21 = true :=
    by decide +kernel

theorem near_c20h26_Lk21_ok : checkOptN 26 21 11 tab_c20h26_Lk21 near_c20h26_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h26_Lk21_ok : ForsPotential.checkSmallFD 160 40 26 26 11 303900000 1308791904865903340966467854574828076664881152 rho_c20h26_Lk21 small_c20h26_Lk21.cthr small_c20h26_Lk21.B
    ((2 ^ 26 * near_c20h26_Lk21.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h26_Lk21_0_ok : checkPT tabc_c20h26_Lk21_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
