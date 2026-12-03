import FORS.Certificates.H28.B13.Data

/-! The certificate `h28_b13` (`Certificates/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h28_b13_ok : checkPT tab_h28_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h28_b13_ok : checkRate 28 13 233500 1879812259125035374945945504540786688 tab_h28_b13 = true := by decide +kernel

theorem small_h28_b13_ok : checkOpt 28 13 24 10 tab_h28_b13 small_h28_b13 = true :=
    by decide +kernel

theorem near_h28_b13_ok : checkOptN 28 24 10 tab_h28_b13 near_h28_b13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h28_b13_ok : ForsPotential.checkSmallF 28 13 10 233500 1879812259125035374945945504540786688 rho_h28_b13 small_h28_b13.cthr small_h28_b13.B
    ((2 ^ 13 * near_h28_b13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h28_b13_0_ok : checkPT tabc_h28_b13_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h28_b13_1_ok : checkPT tabc_h28_b13_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h28_b13_0_ok : checkPT tabch_h28_b13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
