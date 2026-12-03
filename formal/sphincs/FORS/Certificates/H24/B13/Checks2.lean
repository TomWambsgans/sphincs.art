import FORS.Certificates.H24.B13.Data

/-! The certificate `h24_b13` (`Certificates/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h24_b13_0_8_ok : checkOptB 24 13 24 10 tabc_h24_b13_0 large_h24_b13_0_8 large_h24_b13_0_8_cB = true :=
    by decide +kernel

theorem large_h24_b13_0_9_ok : checkOptB 24 13 24 10 tabc_h24_b13_0 large_h24_b13_0_9 large_h24_b13_0_9_cB = true :=
    by decide +kernel

theorem large_h24_b13_1_0_ok : checkOptB 24 13 24 10 tabc_h24_b13_1 large_h24_b13_1_0 large_h24_b13_1_0_cB = true :=
    by decide +kernel

theorem largeh_h24_b13_0_0_ok : checkOptB 24 13 24 10 tabch_h24_b13_0 largeh_h24_b13_0_0 largeh_h24_b13_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
