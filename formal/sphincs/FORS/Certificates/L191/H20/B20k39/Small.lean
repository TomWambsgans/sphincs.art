import FORS.Certificates.L191.H20.B20k39.Data

/-! The certificate `s24h20_b20k39` (`Certificates/L191/H20.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s24h20_b20k39_ok : checkPT tab_s24h20_b20k39 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s24h20_b20k39_ok : checkRateD 192 20 20 19720000 41237440214605704953768697270370952763447641628878045184 tab_s24h20_b20k39 = true := by decide +kernel

theorem small_s24h20_b20k39_ok : checkOptD 192 20 20 39 10 tab_s24h20_b20k39 small_s24h20_b20k39 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s24h20_b20k39_ok : checkOptN 20 39 10 tab_s24h20_b20k39 near_s24h20_b20k39 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s24h20_b20k39_ok : ForsPotential.checkSmallFD 192 96 20 20 10 19720000 41237440214605704953768697270370952763447641628878045184 rho_s24h20_b20k39 small_s24h20_b20k39.cthr small_s24h20_b20k39.B
    ((2 ^ 20 * near_s24h20_b20k39.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s24h20_b20k39_0_ok : checkPT tabc_s24h20_b20k39_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
