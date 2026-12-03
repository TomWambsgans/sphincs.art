import FORS.Certificates.H24.B14.Data

/-! The certificate `h24_b14` (`Certificates/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h24_b14_0_8_ok : checkOptB 24 14 24 10 tabc_h24_b14_0 large_h24_b14_0_8 large_h24_b14_0_8_cB = true :=
    by decide +kernel

theorem large_h24_b14_1_0_ok : checkOptB 24 14 24 10 tabc_h24_b14_1 large_h24_b14_1_0 large_h24_b14_1_0_cB = true :=
    by decide +kernel

theorem largeh_h24_b14_0_0_ok : checkOptB 24 14 24 10 tabch_h24_b14_0 largeh_h24_b14_0_0 largeh_h24_b14_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
