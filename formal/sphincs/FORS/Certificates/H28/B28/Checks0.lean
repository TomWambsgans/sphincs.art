import FORS.Certificates.H28.B28.Data

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b28_0_0_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_0 large_h28_b28_0_0_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_1_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_1 large_h28_b28_0_1_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_2_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_2 large_h28_b28_0_2_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_3_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_3 large_h28_b28_0_3_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h28_b28_0_4_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_4 large_h28_b28_0_4_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
