import FORS.Certificates.L191.H26.B26k39.Data

/-! The certificate `s24h26_b26k39` (`Certificates/L191/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s24h26_b26k39_ok : checkPT tab_s24h26_b26k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s24h26_b26k39_ok : checkRateD 192 26 26 1321000000 29159273614522532043931758907236930879483704644009459712 tab_s24h26_b26k39 = true := by decide +kernel

theorem small_s24h26_b26k39_ok : checkOptD 192 26 26 39 10 tab_s24h26_b26k39 small_s24h26_b26k39 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s24h26_b26k39_ok : checkOptN 26 39 10 tab_s24h26_b26k39 near_s24h26_b26k39 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s24h26_b26k39_ok : ForsPotential.checkSmallFD 192 96 26 26 10 1321000000 29159273614522532043931758907236930879483704644009459712 rho_s24h26_b26k39 small_s24h26_b26k39.cthr small_s24h26_b26k39.B
    ((2 ^ 26 * near_s24h26_b26k39.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s24h26_b26k39_0_ok : checkPT tabc_s24h26_b26k39_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
