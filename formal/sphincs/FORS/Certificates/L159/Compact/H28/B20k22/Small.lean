import FORS.Certificates.L159.Compact.H28.B20k22.Data

/-! The certificate `c20h28_b20k22` (`Certificates/L159/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c20h28_b20k22_ok : checkPT tab_c20h28_b20k22 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c20h28_b20k22_ok : checkRateD 160 28 20 27270000 1100558421114818678190589850500819079223312384 tab_c20h28_b20k22 = true := by decide +kernel

theorem small_c20h28_b20k22_ok : checkOptD 160 28 20 22 12 tab_c20h28_b20k22 small_c20h28_b20k22 = true :=
    by decide +kernel

theorem near_c20h28_b20k22_ok : checkOptN 28 22 12 tab_c20h28_b20k22 near_c20h28_b20k22 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c20h28_b20k22_ok : ForsPotential.checkSmallFD 160 40 28 20 12 27270000 1100558421114818678190589850500819079223312384 rho_c20h28_b20k22 small_c20h28_b20k22.cthr small_c20h28_b20k22.B
    ((2 ^ 20 * near_c20h28_b20k22.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c20h28_b20k22_0_ok : checkPT tabc_c20h28_b20k22_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c20h28_b20k22_1_ok : checkPT tabc_c20h28_b20k22_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c20h28_b20k22_0_ok : checkPT tabch_c20h28_b20k22_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
