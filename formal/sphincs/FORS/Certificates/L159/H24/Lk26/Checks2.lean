import FORS.Certificates.L159.H24.Lk26.Data

/-! The certificate `s20h24_Lk26` (`Certificates/L159/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s20h24_Lk26_0_8_ok : checkOptBD 160 24 24 26 9 tabc_s20h24_Lk26_0 large_s20h24_Lk26_0_8 large_s20h24_Lk26_0_8_cB = true :=
    by decide +kernel

theorem large_s20h24_Lk26_0_9_ok : checkOptBD 160 24 24 26 9 tabc_s20h24_Lk26_0 large_s20h24_Lk26_0_9 large_s20h24_Lk26_0_9_cB = true :=
    by decide +kernel

end FORS.Security.H0
