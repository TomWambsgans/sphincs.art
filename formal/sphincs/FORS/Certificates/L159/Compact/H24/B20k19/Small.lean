import FORS.Certificates.L159.Compact.H24.B20k19.Data

/-! The certificate `c20h24_b20k19` (`Certificates/L159/Compact/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h24_b20k19_ok : checkPT tab_c20h24_b20k19 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h24_b20k19_ok : checkRateD 160 24 20 7834000 1200167468475576750752769214752216147126386688 tab_c20h24_b20k19 = true := by decide +kernel

theorem small_c20h24_b20k19_ok : checkOptD 160 24 20 19 12 tab_c20h24_b20k19 small_c20h24_b20k19 = true :=
    by decide +kernel

theorem near_c20h24_b20k19_ok : checkOptN 24 19 12 tab_c20h24_b20k19 near_c20h24_b20k19 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h24_b20k19_ok : ForsPotential.checkSmallFD 160 40 24 20 12 7834000 1200167468475576750752769214752216147126386688 rho_c20h24_b20k19 small_c20h24_b20k19.cthr small_c20h24_b20k19.B
    ((2 ^ 20 * near_c20h24_b20k19.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h24_b20k19_0_ok : checkPT tabc_c20h24_b20k19_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c20h24_b20k19_1_ok : checkPT tabc_c20h24_b20k19_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c20h24_b20k19_0_ok : checkPT tabch_c20h24_b20k19_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
