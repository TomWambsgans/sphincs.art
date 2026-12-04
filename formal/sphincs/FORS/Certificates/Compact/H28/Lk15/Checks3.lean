import FORS.Certificates.Compact.H28.Lk15.Data

/-! The certificate `c28_Lk15` (`Certificates/Compact/H28.lean`): the checks of its cover options, part 3. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c28_Lk15_0_12_ok : checkOptB 28 28 15 11 tabc_c28_Lk15_0 large_c28_Lk15_0_12 large_c28_Lk15_0_12_cB = true :=
    by decide +kernel

theorem large_c28_Lk15_0_13_ok : checkOptB 28 28 15 11 tabc_c28_Lk15_0 large_c28_Lk15_0_13 large_c28_Lk15_0_13_cB = true :=
    by decide +kernel

theorem large_c28_Lk15_0_14_ok : checkOptB 28 28 15 11 tabc_c28_Lk15_0 large_c28_Lk15_0_14 large_c28_Lk15_0_14_cB = true :=
    by decide +kernel

end FORS.Security.H0
