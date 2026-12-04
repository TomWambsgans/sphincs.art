import FORS.Certificates.L159.Compact.H28.Lk26.Data

/-! The certificate `c20h28_Lk26` (`Certificates/L159/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h28_Lk26_ok : checkPT tab_c20h28_Lk26 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h28_Lk26_ok : checkRateD 160 28 28 5376000000 1200167468475576750752769214752216147126386688 tab_c20h28_Lk26 = true := by decide +kernel

theorem small_c20h28_Lk26_ok : checkOptD 160 28 28 26 11 tab_c20h28_Lk26 small_c20h28_Lk26 = true :=
    by decide +kernel

theorem near_c20h28_Lk26_ok : checkOptN 28 26 11 tab_c20h28_Lk26 near_c20h28_Lk26 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h28_Lk26_ok : ForsPotential.checkSmallFD 160 40 28 28 11 5376000000 1200167468475576750752769214752216147126386688 rho_c20h28_Lk26 small_c20h28_Lk26.cthr small_c20h28_Lk26.B
    ((2 ^ 28 * near_c20h28_Lk26.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h28_Lk26_0_ok : checkPT tabc_c20h28_Lk26_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
