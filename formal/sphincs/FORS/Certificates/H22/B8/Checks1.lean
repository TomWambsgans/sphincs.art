import FORS.Certificates.H22.B8.Data

/-! The certificate `h22_b8` (`Certificates/H22.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_h22_b8_0_0_ok : checkOptB 22 8 24 10 tabch_h22_b8_0 largeh_h22_b8_0_0 largeh_h22_b8_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
