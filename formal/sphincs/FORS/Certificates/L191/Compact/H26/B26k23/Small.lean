import FORS.Certificates.L191.Compact.H26.B26k23.Data

/-! The certificate `c24h26_b26k23` (`Certificates/L191/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h26_b26k23_ok : checkPT tab_c24h26_b26k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h26_b26k23_ok : checkRateD 192 26 26 380300000 4334551956337663786867279065952351621127018844547710976 tab_c24h26_b26k23 = true := by decide +kernel

theorem small_c24h26_b26k23_ok : checkOptD 192 26 26 23 12 tab_c24h26_b26k23 small_c24h26_b26k23 = true :=
    by decide +kernel

theorem near_c24h26_b26k23_ok : checkOptN 26 23 12 tab_c24h26_b26k23 near_c24h26_b26k23 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h26_b26k23_ok : ForsPotential.checkSmallFD 192 48 26 26 12 380300000 4334551956337663786867279065952351621127018844547710976 rho_c24h26_b26k23 small_c24h26_b26k23.cthr small_c24h26_b26k23.B
    ((2 ^ 26 * near_c24h26_b26k23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h26_b26k23_0_ok : checkPT tabc_c24h26_b26k23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
