import FORS.Certificates.Compact.H28.Lk17.Data

/-! The certificate `c28_Lk17` (`Certificates/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c28_Lk17_ok : checkPT tab_c28_Lk17 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c28_Lk17_ok : checkRate 28 28 1648000000 166153499473114484112975882535043072 tab_c28_Lk17 = true := by decide +kernel

theorem small_c28_Lk17_ok : checkOpt 28 28 17 11 tab_c28_Lk17 small_c28_Lk17 = true :=
    by decide +kernel

theorem near_c28_Lk17_ok : checkOptN 28 17 11 tab_c28_Lk17 near_c28_Lk17 = true :=
    checkOptN_build (by decide +kernel)

theorem check_c28_Lk17_ok : ForsPotential.checkSmallF 28 28 11 1648000000 166153499473114484112975882535043072 rho_c28_Lk17 small_c28_Lk17.cthr small_c28_Lk17.B
    ((2 ^ 28 * near_c28_Lk17.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c28_Lk17_0_ok : checkPT tabc_c28_Lk17_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
