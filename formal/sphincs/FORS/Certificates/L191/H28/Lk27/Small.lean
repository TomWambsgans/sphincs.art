import FORS.Certificates.L191.H28.Lk27.Data

/-! The certificate `s24h28_Lk27` (`Certificates/L191/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s24h28_Lk27_ok : checkPT tab_s24h28_Lk27 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s24h28_Lk27_ok : checkRateD 192 28 28 393300000 29159273614522532043931758907236930879483704644009459712 tab_s24h28_Lk27 = true := by decide +kernel

theorem small_s24h28_Lk27_ok : checkOptD 192 28 28 27 10 tab_s24h28_Lk27 small_s24h28_Lk27 = true :=
    by decide +kernel

theorem near_s24h28_Lk27_ok : checkOptN 28 27 10 tab_s24h28_Lk27 near_s24h28_Lk27 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s24h28_Lk27_ok : ForsPotential.checkSmallFD 192 96 28 28 10 393300000 29159273614522532043931758907236930879483704644009459712 rho_s24h28_Lk27 small_s24h28_Lk27.cthr small_s24h28_Lk27.B
    ((2 ^ 28 * near_s24h28_Lk27.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s24h28_Lk27_0_ok : checkPT tabc_s24h28_Lk27_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
