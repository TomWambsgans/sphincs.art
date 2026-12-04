import FORS.Certificates.Compact.H28.B20k13.Data

/-! The certificate `c28_b20k13` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_b20k13_1_0_ok : checkOptB 28 20 13 13 tabc_c28_b20k13_1 large_c28_b20k13_1_0 large_c28_b20k13_1_0_cB = true :=
    by decide +kernel

theorem large_c28_b20k13_1_1_ok : checkOptB 28 20 13 13 tabc_c28_b20k13_1 large_c28_b20k13_1_1 large_c28_b20k13_1_1_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k13_0_0_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_0 largeh_c28_b20k13_0_0_cB = true :=
    by decide +kernel

theorem largeh_c28_b20k13_0_1_ok : checkOptB 28 20 13 13 tabch_c28_b20k13_0 largeh_c28_b20k13_0_1 largeh_c28_b20k13_0_1_cB = true :=
    by decide +kernel

end FORS.Security.H0
