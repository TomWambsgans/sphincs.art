import FORS.Certificates.H24.B10.Data

/-! The certificate `h24_b10` (`Certificates/H24.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h24_b10_0_0_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_0 large_h24_b10_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_0_1_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_1 large_h24_b10_0_1_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_0_2_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_2 large_h24_b10_0_2_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_0_3_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_3 large_h24_b10_0_3_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_0_4_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_4 large_h24_b10_0_4_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_0_5_ok : checkOptB 24 10 24 10 tabc_h24_b10_0 large_h24_b10_0_5 large_h24_b10_0_5_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b10_1_0_ok : checkOptB 24 10 24 10 tabc_h24_b10_1 large_h24_b10_1_0 large_h24_b10_1_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem largeh_h24_b10_0_0_ok : checkOptB 24 10 24 10 tabch_h24_b10_0 largeh_h24_b10_0_0 largeh_h24_b10_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
