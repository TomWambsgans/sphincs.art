import FORS.Certificates.H24SW.Lk19.Data

/-! The certificate `h24_Lk19` (`Certificates/H24SW.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h24_Lk19_0_8_ok : checkOptB 24 24 19 9 tabc_h24_Lk19_0 large_h24_Lk19_0_8 large_h24_Lk19_0_8_cB = true :=
    by decide +kernel

theorem large_h24_Lk19_0_9_ok : checkOptB 24 24 19 9 tabc_h24_Lk19_0 large_h24_Lk19_0_9 large_h24_Lk19_0_9_cB = true :=
    by decide +kernel

theorem large_h24_Lk19_0_10_ok : checkOptB 24 24 19 9 tabc_h24_Lk19_0 large_h24_Lk19_0_10 large_h24_Lk19_0_10_cB = true :=
    by decide +kernel

end FORS.Security.H0
