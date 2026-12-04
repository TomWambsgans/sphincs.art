import FORS.Certificates.Compact.H28.B20k13.Data

/-! The certificate `c28_b20k13` (`Certificates/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c28_b20k13_ok : checkPT tab_c28_b20k13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c28_b20k13_ok : checkRate 28 20 9997000 41538374868278621028243970633760768 tab_c28_b20k13 = true := by decide +kernel

theorem small_c28_b20k13_ok : checkOpt 28 20 13 13 tab_c28_b20k13 small_c28_b20k13 = true :=
    by decide +kernel

theorem near_c28_b20k13_ok : checkOptN 28 13 13 tab_c28_b20k13 near_c28_b20k13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c28_b20k13_ok : ForsPotential.checkSmallF 28 20 13 9997000 41538374868278621028243970633760768 rho_c28_b20k13 small_c28_b20k13.cthr small_c28_b20k13.B
    ((2 ^ 20 * near_c28_b20k13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c28_b20k13_0_ok : checkPT tabc_c28_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c28_b20k13_1_ok : checkPT tabc_c28_b20k13_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c28_b20k13_0_ok : checkPT tabch_c28_b20k13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
