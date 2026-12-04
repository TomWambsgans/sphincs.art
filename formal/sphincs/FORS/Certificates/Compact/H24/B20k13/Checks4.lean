import FORS.Certificates.Compact.H24.B20k13.Data

/-! The certificate `c24_b20k13` (`Certificates/Compact/H24.lean`): the checks of its cover options, part 4. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c24_b20k13_0_5_ok : checkOptB 24 20 13 13 tabch_c24_b20k13_0 largeh_c24_b20k13_0_5 largeh_c24_b20k13_0_5_cB = true :=
    by decide +kernel

end FORS.Security.H0
