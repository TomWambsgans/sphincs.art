import FORS.Certificates.H22.B22.Data

/-! The certificate `h22_b22` (`Certificates/H22.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h22_b22_0_8_ok : checkOptB 22 22 24 10 tabc_h22_b22_0 large_h22_b22_0_8 large_h22_b22_0_8_cB = true :=
    by decide +kernel

theorem large_h22_b22_0_9_ok : checkOptB 22 22 24 10 tabc_h22_b22_0 large_h22_b22_0_9 large_h22_b22_0_9_cB = true :=
    checkOptB_build (by decide +kernel)

theorem large_h22_b22_0_10_ok : checkOptB 22 22 24 10 tabc_h22_b22_0 large_h22_b22_0_10 large_h22_b22_0_10_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
