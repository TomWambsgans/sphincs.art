import FORS.Certificates.Compact.H28.B20k16.Data

/-! The certificate `c28_b20k16` (`Certificates/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c28_b20k16_ok : checkPT tab_c28_b20k16 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c28_b20k16_ok : checkRate 28 20 41810000 166153499473114484112975882535043072 tab_c28_b20k16 = true := by decide +kernel

theorem small_c28_b20k16_ok : checkOpt 28 20 16 13 tab_c28_b20k16 small_c28_b20k16 = true :=
    by decide +kernel

theorem near_c28_b20k16_ok : checkOptN 28 16 13 tab_c28_b20k16 near_c28_b20k16 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c28_b20k16_ok : ForsPotential.checkSmallF 28 20 13 41810000 166153499473114484112975882535043072 rho_c28_b20k16 small_c28_b20k16.cthr small_c28_b20k16.B
    ((2 ^ 20 * near_c28_b20k16.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c28_b20k16_0_ok : checkPT tabc_c28_b20k16_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c28_b20k16_1_ok : checkPT tabc_c28_b20k16_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c28_b20k16_0_ok : checkPT tabch_c28_b20k16_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
