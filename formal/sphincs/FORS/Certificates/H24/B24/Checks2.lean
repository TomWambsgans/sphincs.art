import FORS.Certificates.H24.B24.Data

/-! The certificate `h24_b24` (`Certificates/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h24_b24_0_8_ok : checkOptB 24 24 24 10 tabc_h24_b24_0 large_h24_b24_0_8 large_h24_b24_0_8_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b24_0_9_ok : checkOptB 24 24 24 10 tabc_h24_b24_0 large_h24_b24_0_9 large_h24_b24_0_9_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b24_0_10_ok : checkOptB 24 24 24 10 tabc_h24_b24_0 large_h24_b24_0_10 large_h24_b24_0_10_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h24_b24_0_11_ok : checkOptB 24 24 24 10 tabc_h24_b24_0 large_h24_b24_0_11 large_h24_b24_0_11_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
