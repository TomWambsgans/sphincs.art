import FORS.Certificates.Compact.H28.B28k16.Data

/-! The certificate `c28_b28k16` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_b28k16_0_8_ok : checkOptB 28 28 16 13 tabc_c28_b28k16_0 large_c28_b28k16_0_8 large_c28_b28k16_0_8_cB = true :=
    by decide +kernel

theorem large_c28_b28k16_0_9_ok : checkOptB 28 28 16 13 tabc_c28_b28k16_0 large_c28_b28k16_0_9 large_c28_b28k16_0_9_cB = true :=
    by decide +kernel

end FORS.Security.H0
