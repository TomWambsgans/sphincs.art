import FORS.Certificates.L159.Compact.H28.B28k22.Data

/-! The certificate `c20h28_b28k22` (`Certificates/L159/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h28_b28k22_ok : checkPT tab_c20h28_b28k22 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h28_b28k22_ok : checkRateD 160 28 28 5096000000 654395952432951670483233927287414038332440576 tab_c20h28_b28k22 = true := by decide +kernel

theorem small_c20h28_b28k22_ok : checkOptD 160 28 28 22 12 tab_c20h28_b28k22 small_c20h28_b28k22 = true :=
    by decide +kernel

theorem near_c20h28_b28k22_ok : checkOptN 28 22 12 tab_c20h28_b28k22 near_c20h28_b28k22 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h28_b28k22_ok : ForsPotential.checkSmallFD 160 40 28 28 12 5096000000 654395952432951670483233927287414038332440576 rho_c20h28_b28k22 small_c20h28_b28k22.cthr small_c20h28_b28k22.B
    ((2 ^ 28 * near_c20h28_b28k22.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h28_b28k22_0_ok : checkPT tabc_c20h28_b28k22_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
