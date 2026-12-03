import FORS.Certificates.H26.B26.Data

/-! The certificate `h26_b26` (`Certificates/H26.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h26_b26_0_7_ok : checkOptB 26 26 24 10 tabc_h26_b26_0 large_h26_b26_0_7 large_h26_b26_0_7_cB = true :=
    by decide +kernel

theorem large_h26_b26_0_8_ok : checkOptB 26 26 24 10 tabc_h26_b26_0 large_h26_b26_0_8 large_h26_b26_0_8_cB = true :=
    by decide +kernel

theorem large_h26_b26_0_9_ok : checkOptB 26 26 24 10 tabc_h26_b26_0 large_h26_b26_0_9 large_h26_b26_0_9_cB = true :=
    by decide +kernel

theorem large_h26_b26_0_10_ok : checkOptB 26 26 24 10 tabc_h26_b26_0 large_h26_b26_0_10 large_h26_b26_0_10_cB = true :=
    by decide +kernel

end FORS.Security.H0
