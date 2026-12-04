import FORS.Certificates.Compact.H22.B20k13.Data

/-! The certificate `c22_b20k13` (`Certificates/Compact/H22.lean`): the checks of its cover options, part 3. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c22_b20k13_0_2_ok : checkOptB 22 20 13 13 tabch_c22_b20k13_0 largeh_c22_b20k13_0_2 largeh_c22_b20k13_0_2_cB = true :=
    by decide +kernel

end FORS.Security.H0
