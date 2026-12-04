import FORS.Certificates.L159.Compact.H28.B28k19.Data

/-! The certificate `c20h28_b28k19` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h28_b28k19_0_8_ok : checkOptBD 160 28 28 19 12 tabc_c20h28_b28k19_0 large_c20h28_b28k19_0_8 large_c20h28_b28k19_0_8_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k19_0_9_ok : checkOptBD 160 28 28 19 12 tabc_c20h28_b28k19_0 large_c20h28_b28k19_0_9 large_c20h28_b28k19_0_9_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k19_0_10_ok : checkOptBD 160 28 28 19 12 tabc_c20h28_b28k19_0 large_c20h28_b28k19_0_10 large_c20h28_b28k19_0_10_cB = true :=
    by decide +kernel

theorem large_c20h28_b28k19_0_11_ok : checkOptBD 160 28 28 19 12 tabc_c20h28_b28k19_0 large_c20h28_b28k19_0_11 large_c20h28_b28k19_0_11_cB = true :=
    by decide +kernel

end FORS.Security.H0
