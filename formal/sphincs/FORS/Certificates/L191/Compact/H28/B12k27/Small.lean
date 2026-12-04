import FORS.Certificates.L191.Compact.H28.B12k27.Data

/-! The certificate `c24h28_b12k27` (`Certificates/L191/Compact/H28.lean`): the checks of its Poisson tables and of its small route. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem tab_c24h28_b12k27_ok : checkPT tab_c24h28_b12k27 = true := checkPT_poisOf (by decide +kernel)

theorem rate_c24h28_b12k27_ok : checkRateD 192 28 12 122000 53478343602856902977467287507340649286798813359094366208 tab_c24h28_b12k27 = true := by decide +kernel

theorem small_c24h28_b12k27_ok : checkOptD 192 28 12 27 12 tab_c24h28_b12k27 small_c24h28_b12k27 = true :=
    by decide +kernel

theorem near_c24h28_b12k27_ok : checkOptN 28 27 12 tab_c24h28_b12k27 near_c24h28_b12k27 = true :=
    checkOptN_buildD (by decide +kernel)

theorem check_c24h28_b12k27_ok : ForsPotential.checkSmallFD 192 48 28 12 12 122000 53478343602856902977467287507340649286798813359094366208 rho_c24h28_b12k27 small_c24h28_b12k27.cthr small_c24h28_b12k27.B
    ((2 ^ 12 * near_c24h28_b12k27.En : ℚ) / 2) = true := by decide +kernel

theorem tabc_c24h28_b12k27_0_ok : checkPT tabc_c24h28_b12k27_0 = true := checkPT_poisOf (by decide +kernel)

theorem tabc_c24h28_b12k27_1_ok : checkPT tabc_c24h28_b12k27_1 = true := checkPT_poisOf (by decide +kernel)

theorem tabch_c24h28_b12k27_0_ok : checkPT tabch_c24h28_b12k27_0 = true := checkPT_poisOf (by decide +kernel)

end FORS.Security.H0
