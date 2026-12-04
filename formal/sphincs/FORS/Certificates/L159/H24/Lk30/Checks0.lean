import FORS.Certificates.L159.H24.Lk30.Data

/-! The certificate `s20h24_Lk30` (`Certificates/L159/H24.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s20h24_Lk30_0_0_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_0 large_s20h24_Lk30_0_0_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk30_0_1_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_1 large_s20h24_Lk30_0_1_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk30_0_2_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_2 large_s20h24_Lk30_0_2_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk30_0_3_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_3 large_s20h24_Lk30_0_3_cB = true :=
    by decide +kernel

end FORS.Security.H0
