import FORS.Certificates.H22.B13.Data

/-! The certificate `h22_b13` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b13_ok : checkPT tab_h22_b13 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b13_ok : checkRate 22 13 182800 2049949804534797888604160119780933632 tab_h22_b13 = true := by decide +kernel

theorem small_h22_b13_ok : checkOpt 22 13 24 10 tab_h22_b13 small_h22_b13 = true :=
    by decide +kernel

theorem near_h22_b13_ok : checkOptN 22 24 10 tab_h22_b13 near_h22_b13 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b13_ok : ForsPotential.checkSmallF 22 13 10 182800 2049949804534797888604160119780933632 rho_h22_b13 small_h22_b13.cthr small_h22_b13.B
    ((2 ^ 13 * near_h22_b13.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b13_0_ok : checkPT tabc_h22_b13_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h22_b13_1_ok : checkPT tabc_h22_b13_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h22_b13_0_ok : checkPT tabch_h22_b13_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
