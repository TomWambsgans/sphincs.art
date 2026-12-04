import FORS.Certificates.Compact.H22.B22k13.Data

/-! The certificate `c22_b22k13` (`Certificates/Compact/H22.lean`): the checks of its cover options, part 3. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c22_b22k13_0_12_ok : checkOptB 22 22 13 13 tabc_c22_b22k13_0 large_c22_b22k13_0_12 large_c22_b22k13_0_12_cB = true :=
    by decide +kernel

theorem large_c22_b22k13_0_13_ok : checkOptB 22 22 13 13 tabc_c22_b22k13_0 large_c22_b22k13_0_13 large_c22_b22k13_0_13_cB = true :=
    by decide +kernel

theorem large_c22_b22k13_0_14_ok : checkOptB 22 22 13 13 tabc_c22_b22k13_0 large_c22_b22k13_0_14 large_c22_b22k13_0_14_cB = true :=
    by decide +kernel

end FORS.Security.H0
