import FORS.Certificates.L191.H24.Lk32.Data

/-! The certificate `s24h24_Lk32` (`Certificates/L191/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s24h24_Lk32_ok : checkPT tab_s24h24_Lk32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s24h24_Lk32_ok : checkRateD 192 24 24 21510000 49039857307708443467467104868809893875799651909875269632 tab_s24h24_Lk32 = true := by decide +kernel

theorem small_s24h24_Lk32_ok : checkOptD 192 24 24 32 9 tab_s24h24_Lk32 small_s24h24_Lk32 = true :=
    by decide +kernel

theorem near_s24h24_Lk32_ok : checkOptN 24 32 9 tab_s24h24_Lk32 near_s24h24_Lk32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s24h24_Lk32_ok : ForsPotential.checkSmallFD 192 96 24 24 9 21510000 49039857307708443467467104868809893875799651909875269632 rho_s24h24_Lk32 small_s24h24_Lk32.cthr small_s24h24_Lk32.B
    ((2 ^ 24 * near_s24h24_Lk32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s24h24_Lk32_0_ok : checkPT tabc_s24h24_Lk32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
