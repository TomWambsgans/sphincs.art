import FORS.Certificates.L191.Compact.H28.Lk32.Data

/-! The certificate `c24h28_Lk32` (`Certificates/L191/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h28_Lk32_ok : checkPT tab_c24h28_Lk32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h28_Lk32_ok : checkRateD 192 28 28 5615000000 7949603338884709808370022876294888147329877215352455168 tab_c24h28_Lk32 = true := by decide +kernel

theorem small_c24h28_Lk32_ok : checkOptD 192 28 28 32 11 tab_c24h28_Lk32 small_c24h28_Lk32 = true :=
    by decide +kernel

theorem near_c24h28_Lk32_ok : checkOptN 28 32 11 tab_c24h28_Lk32 near_c24h28_Lk32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h28_Lk32_ok : ForsPotential.checkSmallFD 192 48 28 28 11 5615000000 7949603338884709808370022876294888147329877215352455168 rho_c24h28_Lk32 small_c24h28_Lk32.cthr small_c24h28_Lk32.B
    ((2 ^ 28 * near_c24h28_Lk32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h28_Lk32_0_ok : checkPT tabc_c24h28_Lk32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
