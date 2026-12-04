import FORS.Certificates.L159.Compact.H22.B22k19.Data

/-! The certificate `c20h22_b22k19` (`Certificates/L159/Compact/H22.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h22_b22k19_0_0_ok : checkOptBD 160 22 22 19 12 tabc_c20h22_b22k19_0 large_c20h22_b22k19_0_0 large_c20h22_b22k19_0_0_cB = true :=
    by decide +kernel

theorem large_c20h22_b22k19_0_1_ok : checkOptBD 160 22 22 19 12 tabc_c20h22_b22k19_0 large_c20h22_b22k19_0_1 large_c20h22_b22k19_0_1_cB = true :=
    by decide +kernel

theorem large_c20h22_b22k19_0_2_ok : checkOptBD 160 22 22 19 12 tabc_c20h22_b22k19_0 large_c20h22_b22k19_0_2 large_c20h22_b22k19_0_2_cB = true :=
    by decide +kernel

theorem large_c20h22_b22k19_0_3_ok : checkOptBD 160 22 22 19 12 tabc_c20h22_b22k19_0 large_c20h22_b22k19_0_3 large_c20h22_b22k19_0_3_cB = true :=
    by decide +kernel

end FORS.Security.H0
