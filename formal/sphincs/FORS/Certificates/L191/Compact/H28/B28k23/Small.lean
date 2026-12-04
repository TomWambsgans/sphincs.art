import FORS.Certificates.L191.Compact.H28.B28k23.Data

/-! The certificate `c24h28_b28k23` (`Certificates/L191/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h28_b28k23_ok : checkPT tab_c24h28_b28k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h28_b28k23_ok : checkRateD 192 28 28 1572000000 2810609214334299057474058234017085287049122649783402496 tab_c24h28_b28k23 = true := by decide +kernel

theorem small_c24h28_b28k23_ok : checkOptD 192 28 28 23 12 tab_c24h28_b28k23 small_c24h28_b28k23 = true :=
    by decide +kernel

theorem near_c24h28_b28k23_ok : checkOptN 28 23 12 tab_c24h28_b28k23 near_c24h28_b28k23 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h28_b28k23_ok : ForsPotential.checkSmallFD 192 48 28 28 12 1572000000 2810609214334299057474058234017085287049122649783402496 rho_c24h28_b28k23 small_c24h28_b28k23.cthr small_c24h28_b28k23.B
    ((2 ^ 28 * near_c24h28_b28k23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h28_b28k23_0_ok : checkPT tabc_c24h28_b28k23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
