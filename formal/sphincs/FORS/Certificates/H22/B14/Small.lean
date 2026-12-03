import FORS.Certificates.H22.B14.Data

/-! The certificate `h22_b14` (`Certificates/H22.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_h22_b14_ok : checkPT tab_h22_b14 = true := checkPT_poisOf (by decide +kernel)

theorem rate_h22_b14_ok : checkRate 22 14 356000 1879812259125035374945945504540786688 tab_h22_b14 = true := by decide +kernel

theorem small_h22_b14_ok : checkOpt 22 14 24 10 tab_h22_b14 small_h22_b14 = true :=
    by decide +kernel

theorem near_h22_b14_ok : checkOptN 22 24 10 tab_h22_b14 near_h22_b14 = true :=
    checkOptN_build (by decide +kernel)

theorem check_h22_b14_ok : ForsPotential.checkSmallF 22 14 10 356000 1879812259125035374945945504540786688 rho_h22_b14 small_h22_b14.cthr small_h22_b14.B
    ((2 ^ 14 * near_h22_b14.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_h22_b14_0_ok : checkPT tabc_h22_b14_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_h22_b14_1_ok : checkPT tabc_h22_b14_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_h22_b14_0_ok : checkPT tabch_h22_b14_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
