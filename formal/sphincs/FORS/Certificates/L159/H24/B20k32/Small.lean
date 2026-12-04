import FORS.Certificates.L159.H24.B20k32.Data

/-! The certificate `s20h24_b20k32` (`Certificates/L159/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_s20h24_b20k32_ok : checkPT tab_s20h24_b20k32 = true := checkPT_poisOf (by decide +kernel)

theorem rate_s20h24_b20k32_ok : checkRateD 160 24 20 23470000 6789172444148578691280390812837735488890601472 tab_s20h24_b20k32 = true := by decide +kernel

theorem small_s20h24_b20k32_ok : checkOptD 160 24 20 32 10 tab_s20h24_b20k32 small_s20h24_b20k32 = true :=
    checkOptF_buildD (by decide +kernel)

theorem near_s20h24_b20k32_ok : checkOptN 24 32 10 tab_s20h24_b20k32 near_s20h24_b20k32 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_s20h24_b20k32_ok : ForsPotential.checkSmallFD 160 80 24 20 10 23470000 6789172444148578691280390812837735488890601472 rho_s20h24_b20k32 small_s20h24_b20k32.cthr small_s20h24_b20k32.B
    ((2 ^ 20 * near_s20h24_b20k32.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_s20h24_b20k32_0_ok : checkPT tabc_s20h24_b20k32_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_s20h24_b20k32_1_ok : checkPT tabc_s20h24_b20k32_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_s20h24_b20k32_0_ok : checkPT tabch_s20h24_b20k32_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
