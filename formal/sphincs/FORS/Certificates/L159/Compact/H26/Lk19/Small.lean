import FORS.Certificates.L159.Compact.H26.Lk19.Data

/-! The certificate `c20h26_Lk19` (`Certificates/L159/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h26_Lk19_ok : checkPT tab_c20h26_Lk19 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h26_Lk19_ok : checkRateD 160 26 26 106700000 1556424645324496755419161854874710822675808256 tab_c20h26_Lk19 = true := by decide +kernel

theorem small_c20h26_Lk19_ok : checkOptD 160 26 26 19 11 tab_c20h26_Lk19 small_c20h26_Lk19 = true :=
    by decide +kernel

theorem near_c20h26_Lk19_ok : checkOptN 26 19 11 tab_c20h26_Lk19 near_c20h26_Lk19 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h26_Lk19_ok : ForsPotential.checkSmallFD 160 40 26 26 11 106700000 1556424645324496755419161854874710822675808256 rho_c20h26_Lk19 small_c20h26_Lk19.cthr small_c20h26_Lk19.B
    ((2 ^ 26 * near_c20h26_Lk19.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h26_Lk19_0_ok : checkPT tabc_c20h26_Lk19_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
