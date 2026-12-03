import FORS.Certificates.H22.B12.Data

/-! The certificate `h22_b12` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b12_ok : checkPT tab_h22_b12 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b12_ok : checkRate 22 12 93890 2235486113420830575288774845660135424 tab_h22_b12 = true := by decide +kernel

theorem small_h22_b12_ok : checkOpt 22 12 24 10 tab_h22_b12 small_h22_b12 = true :=
    by decide +kernel

theorem near_h22_b12_ok : checkOptN 22 24 10 tab_h22_b12 near_h22_b12 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b12_ok : ForsPotential.checkSmallF 22 12 10 93890 2235486113420830575288774845660135424 rho_h22_b12 small_h22_b12.cthr small_h22_b12.B
    ((2 ^ 12 * near_h22_b12.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b12_0_ok : checkPT tabc_h22_b12_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h22_b12_1_ok : checkPT tabc_h22_b12_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h22_b12_0_ok : checkPT tabch_h22_b12_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
