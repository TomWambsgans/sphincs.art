import FORS.Certificates.Compact.H28.B20k16.Data

/-! The certificate `c28_b20k16` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c28_b20k16_0_5_ok : checkOptB 28 20 16 13 tabch_c28_b20k16_0 largeh_c28_b20k16_0_5 largeh_c28_b20k16_0_5_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k16_0_6_ok : checkOptB 28 20 16 13 tabch_c28_b20k16_0 largeh_c28_b20k16_0_6 largeh_c28_b20k16_0_6_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k16_0_7_ok : checkOptB 28 20 16 13 tabch_c28_b20k16_0 largeh_c28_b20k16_0_7 largeh_c28_b20k16_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
