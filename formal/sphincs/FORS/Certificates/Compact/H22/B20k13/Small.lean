import FORS.Certificates.Compact.H22.B20k13.Data

/-! The certificate `c22_b20k13` (`Certificates/Compact/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c22_b20k13_ok : checkPT tab_c22_b20k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c22_b20k13_ok : checkRate 22 20 6274000 58744133097657355467060797016899584 tab_c22_b20k13 = true := by decide +kernel

theorem small_c22_b20k13_ok : checkOpt 22 20 13 13 tab_c22_b20k13 small_c22_b20k13 = true :=
    by decide +kernel

theorem near_c22_b20k13_ok : checkOptN 22 13 13 tab_c22_b20k13 near_c22_b20k13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c22_b20k13_ok : ForsPotential.checkSmallF 22 20 13 6274000 58744133097657355467060797016899584 rho_c22_b20k13 small_c22_b20k13.cthr small_c22_b20k13.B
    ((2 ^ 20 * near_c22_b20k13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c22_b20k13_0_ok : checkPT tabc_c22_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c22_b20k13_1_ok : checkPT tabc_c22_b20k13_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c22_b20k13_0_ok : checkPT tabch_c22_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
