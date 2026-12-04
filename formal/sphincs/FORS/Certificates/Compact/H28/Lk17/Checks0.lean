import FORS.Certificates.Compact.H28.Lk17.Data

/-! The certificate `c28_Lk17` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_Lk17_0_0_ok : checkOptB 28 28 17 11 tabc_c28_Lk17_0 large_c28_Lk17_0_0 large_c28_Lk17_0_0_cB = true :=
    by decide +kernel

theorem large_c28_Lk17_0_1_ok : checkOptB 28 28 17 11 tabc_c28_Lk17_0 large_c28_Lk17_0_1 large_c28_Lk17_0_1_cB = true :=
    by decide +kernel

theorem large_c28_Lk17_0_2_ok : checkOptB 28 28 17 11 tabc_c28_Lk17_0 large_c28_Lk17_0_2 large_c28_Lk17_0_2_cB = true :=
    by decide +kernel

theorem large_c28_Lk17_0_3_ok : checkOptB 28 28 17 11 tabc_c28_Lk17_0 large_c28_Lk17_0_3 large_c28_Lk17_0_3_cB = true :=
    by decide +kernel

end FORS.Security.H0
