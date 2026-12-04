import FORS.Certificates.L159.Compact.H28.B28k22.Data

/-! The certificate `c20h28_b28k22` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h28_b28k22_0_4_ok : checkOptBD 160 28 28 22 12 tabc_c20h28_b28k22_0 large_c20h28_b28k22_0_4 large_c20h28_b28k22_0_4_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k22_0_5_ok : checkOptBD 160 28 28 22 12 tabc_c20h28_b28k22_0 large_c20h28_b28k22_0_5 large_c20h28_b28k22_0_5_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k22_0_6_ok : checkOptBD 160 28 28 22 12 tabc_c20h28_b28k22_0 large_c20h28_b28k22_0_6 large_c20h28_b28k22_0_6_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k22_0_7_ok : checkOptBD 160 28 28 22 12 tabc_c20h28_b28k22_0 large_c20h28_b28k22_0_7 large_c20h28_b28k22_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
