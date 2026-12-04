import FORS.Certificates.L159.H24.Lk30.Data

/-! The certificate `s20h24_Lk30` (`Certificates/L159/H24.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s20h24_Lk30_0_4_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_4 large_s20h24_Lk30_0_4_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk30_0_5_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_5 large_s20h24_Lk30_0_5_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk30_0_6_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_6 large_s20h24_Lk30_0_6_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h24_Lk30_0_7_ok : checkOptBD 160 24 24 30 9 tabc_s20h24_Lk30_0 large_s20h24_Lk30_0_7 large_s20h24_Lk30_0_7_cB = true :=
    checkOptBD_build (by decide +kernel)

end FORS.Security.H0
