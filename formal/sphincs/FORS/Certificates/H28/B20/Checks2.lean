import FORS.Certificates.H28.B20.Data

/-! The certificate `h28_b20` (`Certificates/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b20_0_8_ok : checkOptB 28 20 24 10 tabc_h28_b20_0 large_h28_b20_0_8 large_h28_b20_0_8_cB = true :=
    by decide +kernel

theorem large_h28_b20_0_9_ok : checkOptB 28 20 24 10 tabc_h28_b20_0 large_h28_b20_0_9 large_h28_b20_0_9_cB = true :=
    by decide +kernel

theorem large_h28_b20_1_0_ok : checkOptB 28 20 24 10 tabc_h28_b20_1 large_h28_b20_1_0 large_h28_b20_1_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem largeh_h28_b20_0_0_ok : checkOptB 28 20 24 10 tabch_h28_b20_0 largeh_h28_b20_0_0 largeh_h28_b20_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
