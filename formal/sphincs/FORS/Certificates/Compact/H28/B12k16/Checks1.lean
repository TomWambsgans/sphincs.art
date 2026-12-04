import FORS.Certificates.Compact.H28.B12k16.Data

/-! The certificate `c28_b12k16` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_b12k16_0_4_ok : checkOptB 28 12 16 13 tabc_c28_b12k16_0 large_c28_b12k16_0_4 large_c28_b12k16_0_4_cB = true :=
    by decide +kernel

theorem large_c28_b12k16_1_0_ok : checkOptB 28 12 16 13 tabc_c28_b12k16_1 large_c28_b12k16_1_0 large_c28_b12k16_1_0_cB = true :=
    by decide +kernel

theorem largeh_c28_b12k16_0_0_ok : checkOptB 28 12 16 13 tabch_c28_b12k16_0 largeh_c28_b12k16_0_0 largeh_c28_b12k16_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
