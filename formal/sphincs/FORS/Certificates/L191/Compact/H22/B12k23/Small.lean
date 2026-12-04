import FORS.Certificates.L191.Compact.H22.B12k23.Data

/-! The certificate `c24h22_b12k23` (`Certificates/L191/Compact/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h22_b12k23_ok : checkPT tab_c24h22_b12k23 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h22_b12k23_ok : checkRateD 192 22 12 32130 41237440214605704953768697270370952763447641628878045184 tab_c24h22_b12k23 = true := by decide +kernel

theorem small_c24h22_b12k23_ok : checkOptD 192 22 12 23 12 tab_c24h22_b12k23 small_c24h22_b12k23 = true :=
    by decide +kernel

theorem near_c24h22_b12k23_ok : checkOptN 22 23 12 tab_c24h22_b12k23 near_c24h22_b12k23 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h22_b12k23_ok : ForsPotential.checkSmallFD 192 48 22 12 12 32130 41237440214605704953768697270370952763447641628878045184 rho_c24h22_b12k23 small_c24h22_b12k23.cthr small_c24h22_b12k23.B
    ((2 ^ 12 * near_c24h22_b12k23.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h22_b12k23_0_ok : checkPT tabc_c24h22_b12k23_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c24h22_b12k23_1_ok : checkPT tabc_c24h22_b12k23_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c24h22_b12k23_0_ok : checkPT tabch_c24h22_b12k23_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
