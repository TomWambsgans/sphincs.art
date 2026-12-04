import FORS.Certificates.L191.H26.B20k39.Data

/-! The certificate `s24h26_b20k39` (`Certificates/L191/H26.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s24h26_b20k39_ok : checkPT tab_s24h26_b20k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s24h26_b20k39_ok : checkRateD 192 26 20 23290000 34676415650701310294938232527618812969016150756381687808 tab_s24h26_b20k39 = true := by decide +kernel

theorem small_s24h26_b20k39_ok : checkOptD 192 26 20 39 10 tab_s24h26_b20k39 small_s24h26_b20k39 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s24h26_b20k39_ok : checkOptN 26 39 10 tab_s24h26_b20k39 near_s24h26_b20k39 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s24h26_b20k39_ok : ForsPotential.checkSmallFD 192 96 26 20 10 23290000 34676415650701310294938232527618812969016150756381687808 rho_s24h26_b20k39 small_s24h26_b20k39.cthr small_s24h26_b20k39.B
    ((2 ^ 20 * near_s24h26_b20k39.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s24h26_b20k39_0_ok : checkPT tabc_s24h26_b20k39_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_s24h26_b20k39_1_ok : checkPT tabc_s24h26_b20k39_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_s24h26_b20k39_0_ok : checkPT tabch_s24h26_b20k39_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
