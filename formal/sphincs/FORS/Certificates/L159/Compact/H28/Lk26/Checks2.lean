import FORS.Certificates.L159.Compact.H28.Lk26.Data

/-! The certificate `c20h28_Lk26` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h28_Lk26_0_12_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_12 large_c20h28_Lk26_0_12_cB = true :=
    by decide +kernel

theorem large_c20h28_Lk26_0_13_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_13 large_c20h28_Lk26_0_13_cB = true :=
    by decide +kernel

theorem large_c20h28_Lk26_0_14_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_14 large_c20h28_Lk26_0_14_cB = true :=
    by decide +kernel

theorem large_c20h28_Lk26_0_15_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_15 large_c20h28_Lk26_0_15_cB = true :=
    by decide +kernel

end FORS.Security.H0
