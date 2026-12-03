import FORS.Certificates.H24.B12.Data

/-! The certificate `h24_b12` (`Certificates/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_h24_b12_0_0_ok : checkOptB 24 12 24 10 tabch_h24_b12_0 largeh_h24_b12_0_0 largeh_h24_b12_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
