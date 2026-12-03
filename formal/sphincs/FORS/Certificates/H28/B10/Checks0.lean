import FORS.Certificates.H28.B10.Data

/-! The certificate `h28_b10` (`Certificates/H28.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b10_0_0_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_0 large_h28_b10_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_1_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_1 large_h28_b10_0_1_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_2_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_2 large_h28_b10_0_2_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_3_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_3 large_h28_b10_0_3_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_4_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_4 large_h28_b10_0_4_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_5_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_5 large_h28_b10_0_5_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_6_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_6 large_h28_b10_0_6_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_7_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_7 large_h28_b10_0_7_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_0_8_ok : checkOptB 28 10 24 10 tabc_h28_b10_0 large_h28_b10_0_8 large_h28_b10_0_8_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b10_1_0_ok : checkOptB 28 10 24 10 tabc_h28_b10_1 large_h28_b10_1_0 large_h28_b10_1_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem largeh_h28_b10_0_0_ok : checkOptB 28 10 24 10 tabch_h28_b10_0 largeh_h28_b10_0_0 largeh_h28_b10_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
