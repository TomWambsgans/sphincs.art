import FORS.Certificates.L191.Compact.H26.Lk21.Data

/-! The certificate `c24h26_Lk21` (`Certificates/L191/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h26_Lk21_ok : checkPT tab_c24h26_Lk21 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h26_Lk21_ok : checkRateD 192 26 26 19250000 20618720107302852476884348635185476381723820814439022592 tab_c24h26_Lk21 = true := by decide +kernel

theorem small_c24h26_Lk21_ok : checkOptD 192 26 26 21 11 tab_c24h26_Lk21 small_c24h26_Lk21 = true :=
    by decide +kernel

theorem near_c24h26_Lk21_ok : checkOptN 26 21 11 tab_c24h26_Lk21 near_c24h26_Lk21 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h26_Lk21_ok : ForsPotential.checkSmallFD 192 48 26 26 11 19250000 20618720107302852476884348635185476381723820814439022592 rho_c24h26_Lk21 small_c24h26_Lk21.cthr small_c24h26_Lk21.B
    ((2 ^ 26 * near_c24h26_Lk21.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h26_Lk21_0_ok : checkPT tabc_c24h26_Lk21_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
