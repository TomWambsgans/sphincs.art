import FORS.Certificates.H22.B20.Data

/-! The certificate `h22_b20` (`Certificates/H22.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h22_b20_1_0_ok : checkOptB 22 20 24 10 tabc_h22_b20_1 large_h22_b20_1_0 large_h22_b20_1_0_cB = true :=
    by decide +kernel

theorem largeh_h22_b20_0_0_ok : checkOptB 22 20 24 10 tabch_h22_b20_0 largeh_h22_b20_0_0 largeh_h22_b20_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
