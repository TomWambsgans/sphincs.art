import FORS.Certificates.Compact.H26.B20k13.Data

/-! The certificate `c26_b20k13` (`Certificates/Compact/H26.lean`): the checks of its cover options, part 4. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c26_b20k13_0_7_ok : checkOptB 26 20 13 13 tabch_c26_b20k13_0 largeh_c26_b20k13_0_7 largeh_c26_b20k13_0_7_cB = true :=
    by decide +kernel

theorem largeh_c26_b20k13_0_8_ok : checkOptB 26 20 13 13 tabch_c26_b20k13_0 largeh_c26_b20k13_0_8 largeh_c26_b20k13_0_8_cB = true :=
    by decide +kernel

end FORS.Security.H0
