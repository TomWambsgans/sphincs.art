import FORS.Certificates.Compact.H28.B20k13.Data

/-! The certificate `c28_b20k13` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c28_b20k13_0_2_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_2 largeh_c28_b20k13_0_2_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k13_0_3_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_3 largeh_c28_b20k13_0_3_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k13_0_4_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_4 largeh_c28_b20k13_0_4_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k13_0_5_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_5 largeh_c28_b20k13_0_5_cB = true :=
    by decide +kernel

end FORS.Security.H0
