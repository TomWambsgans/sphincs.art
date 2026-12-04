import FORS.Certificates.L191.Compact.H26.Lk23.Data

/-! The certificate `c24h26_Lk23` (`Certificates/L191/Compact/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h26_Lk23_ok : checkPT tab_c24h26_Lk23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h26_Lk23_ok : checkRateD 192 26 26 83280000 18907449704102168335194127451402188665907839080287174656 tab_c24h26_Lk23 = true := by decide +kernel

theorem small_c24h26_Lk23_ok : checkOptD 192 26 26 23 11 tab_c24h26_Lk23 small_c24h26_Lk23 = true :=
    by decide +kernel

theorem near_c24h26_Lk23_ok : checkOptN 26 23 11 tab_c24h26_Lk23 near_c24h26_Lk23 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h26_Lk23_ok : ForsPotential.checkSmallFD 192 48 26 26 11 83280000 18907449704102168335194127451402188665907839080287174656 rho_c24h26_Lk23 small_c24h26_Lk23.cthr small_c24h26_Lk23.B
    ((2 ^ 26 * near_c24h26_Lk23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h26_Lk23_0_ok : checkPT tabc_c24h26_Lk23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
