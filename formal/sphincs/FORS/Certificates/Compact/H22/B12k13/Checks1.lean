import FORS.Certificates.Compact.H22.B12k13.Data

/-! The certificate `c22_b12k13` (`Certificates/Compact/H22.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c22_b12k13_0_4_ok : checkOptB 22 12 13 13 tabc_c22_b12k13_0 large_c22_b12k13_0_4 large_c22_b12k13_0_4_cB = true :=
    by decide +kernel

theorem large_c22_b12k13_0_5_ok : checkOptB 22 12 13 13 tabc_c22_b12k13_0 large_c22_b12k13_0_5 large_c22_b12k13_0_5_cB = true :=
    by decide +kernel

theorem large_c22_b12k13_0_6_ok : checkOptB 22 12 13 13 tabc_c22_b12k13_0 large_c22_b12k13_0_6 large_c22_b12k13_0_6_cB = true :=
    by decide +kernel

theorem large_c22_b12k13_0_7_ok : checkOptB 22 12 13 13 tabc_c22_b12k13_0 large_c22_b12k13_0_7 large_c22_b12k13_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
