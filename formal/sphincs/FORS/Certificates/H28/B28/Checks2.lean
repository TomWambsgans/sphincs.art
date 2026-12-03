import FORS.Certificates.H28.B28.Data

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b28_0_9_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_9 large_h28_b28_0_9_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_10_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_10 large_h28_b28_0_10_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_11_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_11 large_h28_b28_0_11_cB = true :=
    by decide +kernel

theorem large_h28_b28_0_12_ok : checkOptB 28 28 24 10 tabc_h28_b28_0 large_h28_b28_0_12 large_h28_b28_0_12_cB = true :=
    by decide +kernel

end FORS.Security.H0
