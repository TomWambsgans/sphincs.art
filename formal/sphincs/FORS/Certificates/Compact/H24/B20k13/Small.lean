import FORS.Certificates.Compact.H24.B20k13.Data

/-! The certificate `c24_b20k13` (`Certificates/Compact/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24_b20k13_ok : checkPT tab_c24_b20k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24_b20k13_ok : checkRate 24 20 7404000 58744133097657355467060797016899584 tab_c24_b20k13 = true := by decide +kernel

theorem small_c24_b20k13_ok : checkOpt 24 20 13 13 tab_c24_b20k13 small_c24_b20k13 = true :=
    by decide +kernel

theorem near_c24_b20k13_ok : checkOptN 24 13 13 tab_c24_b20k13 near_c24_b20k13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c24_b20k13_ok : ForsPotential.checkSmallF 24 20 13 7404000 58744133097657355467060797016899584 rho_c24_b20k13 small_c24_b20k13.cthr small_c24_b20k13.B
    ((2 ^ 20 * near_c24_b20k13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24_b20k13_0_ok : checkPT tabc_c24_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c24_b20k13_1_ok : checkPT tabc_c24_b20k13_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c24_b20k13_0_ok : checkPT tabch_c24_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
