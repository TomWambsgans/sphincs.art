import FORS.Certificates.H24.B12.Data

/-! The certificate `h24_b12` (`Certificates/H24.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h24_b12_ok : checkPT tab_h24_b12 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h24_b12_ok : checkRate 24 12 101900 2235486113420830575288774845660135424 tab_h24_b12 = true := by decide +kernel

theorem small_h24_b12_ok : checkOpt 24 12 24 10 tab_h24_b12 small_h24_b12 = true :=
    by decide +kernel

theorem near_h24_b12_ok : checkOptN 24 24 10 tab_h24_b12 near_h24_b12 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h24_b12_ok : ForsPotential.checkSmallF 24 12 10 101900 2235486113420830575288774845660135424 rho_h24_b12 small_h24_b12.cthr small_h24_b12.B
    ((2 ^ 12 * near_h24_b12.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h24_b12_0_ok : checkPT tabc_h24_b12_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h24_b12_1_ok : checkPT tabc_h24_b12_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h24_b12_0_ok : checkPT tabch_h24_b12_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
