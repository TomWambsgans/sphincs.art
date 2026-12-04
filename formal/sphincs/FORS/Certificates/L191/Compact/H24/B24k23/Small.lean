import FORS.Certificates.L191.Compact.H24.B24k23.Data

/-! The certificate `c24h24_b24k23` (`Certificates/L191/Compact/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h24_b24k23_ok : checkPT tab_c24h24_b24k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h24_b24k23_ok : checkRateD 192 24 24 91540000 7289818403630633010982939726809232719870926161002364928 tab_c24h24_b24k23 = true := by decide +kernel

theorem small_c24h24_b24k23_ok : checkOptD 192 24 24 23 12 tab_c24h24_b24k23 small_c24h24_b24k23 = true :=
    by decide +kernel

theorem near_c24h24_b24k23_ok : checkOptN 24 23 12 tab_c24h24_b24k23 near_c24h24_b24k23 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h24_b24k23_ok : ForsPotential.checkSmallFD 192 48 24 24 12 91540000 7289818403630633010982939726809232719870926161002364928 rho_c24h24_b24k23 small_c24h24_b24k23.cthr small_c24h24_b24k23.B
    ((2 ^ 24 * near_c24h24_b24k23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h24_b24k23_0_ok : checkPT tabc_c24h24_b24k23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
