import FORS.Certificates.H20.B8.Data

/-! The certificate `h20_b8` (`Certificates/H20.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h20_b8_0_8_ok : checkOptB 20 8 24 10 tabc_h20_b8_0 large_h20_b8_0_8 large_h20_b8_0_8_cB = true :=
    by decide +kernel

theorem large_h20_b8_1_0_ok : checkOptB 20 8 24 10 tabc_h20_b8_1 large_h20_b8_1_0 large_h20_b8_1_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem largeh_h20_b8_0_0_ok : checkOptB 20 8 24 10 tabch_h20_b8_0 largeh_h20_b8_0_0 largeh_h20_b8_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
