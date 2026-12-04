import FORS.Certificates.Compact.H28.Lk21.Data

/-! The certificate `c28_Lk21` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_Lk21_0_8_ok : checkOptB 28 28 21 11 tabc_c28_Lk21_0 large_c28_Lk21_0_8 large_c28_Lk21_0_8_cB = true :=
    by decide +kernel

theorem large_c28_Lk21_0_9_ok : checkOptB 28 28 21 11 tabc_c28_Lk21_0 large_c28_Lk21_0_9 large_c28_Lk21_0_9_cB = true :=
    by decide +kernel

theorem large_c28_Lk21_0_10_ok : checkOptB 28 28 21 11 tabc_c28_Lk21_0 large_c28_Lk21_0_10 large_c28_Lk21_0_10_cB = true :=
    by decide +kernel

end FORS.Security.H0
