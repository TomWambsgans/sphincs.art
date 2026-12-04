import FORS.Certificates.L191.Compact.H26.Lk26.Data

/-! The certificate `c24h26_Lk26` (`Certificates/L191/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h26_Lk26_ok : checkPT tab_c24h26_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h26_Lk26_ok : checkRateD 192 26 26 316100000 15899206677769419616740045752589776294659754430704910336 tab_c24h26_Lk26 = true := by decide +kernel

theorem small_c24h26_Lk26_ok : checkOptD 192 26 26 26 11 tab_c24h26_Lk26 small_c24h26_Lk26 = true :=
    by decide +kernel

theorem near_c24h26_Lk26_ok : checkOptN 26 26 11 tab_c24h26_Lk26 near_c24h26_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h26_Lk26_ok : ForsPotential.checkSmallFD 192 48 26 26 11 316100000 15899206677769419616740045752589776294659754430704910336 rho_c24h26_Lk26 small_c24h26_Lk26.cthr small_c24h26_Lk26.B
    ((2 ^ 26 * near_c24h26_Lk26.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h26_Lk26_0_ok : checkPT tabc_c24h26_Lk26_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
