import FORS.Certificates.L159.H28.Lk21.Data

/-! The certificate `s20h28_Lk21` (`Certificates/L159/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s20h28_Lk21_0_8_ok : checkOptBD 160 28 28 21 11 tabc_s20h28_Lk21_0 large_s20h28_Lk21_0_8 large_s20h28_Lk21_0_8_cB = true :=
    by decide +kernel

theorem large_s20h28_Lk21_0_9_ok : checkOptBD 160 28 28 21 11 tabc_s20h28_Lk21_0 large_s20h28_Lk21_0_9 large_s20h28_Lk21_0_9_cB = true :=
    by decide +kernel

end FORS.Security.H0
