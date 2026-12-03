import FORS.Certificates.H20.B20.Data

/-! The certificate `h20_b20` (`Certificates/H20.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h20_b20_0_8_ok : checkOptB 20 20 24 10 tabc_h20_b20_0 large_h20_b20_0_8 large_h20_b20_0_8_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
