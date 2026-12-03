import FORS.Certificates.H26.B14.Data

/-! The certificate `h26_b14` (`Certificates/H26.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h26_b14_0_8_ok : checkOptB 26 14 24 10 tabc_h26_b14_0 large_h26_b14_0_8 large_h26_b14_0_8_cB = true :=
    by decide +kernel

theorem large_h26_b14_1_0_ok : checkOptB 26 14 24 10 tabc_h26_b14_1 large_h26_b14_1_0 large_h26_b14_1_0_cB = true :=
    by decide +kernel

theorem largeh_h26_b14_0_0_ok : checkOptB 26 14 24 10 tabch_h26_b14_0 largeh_h26_b14_0_0 largeh_h26_b14_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
