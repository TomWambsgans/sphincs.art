import FORS.Certificates.L159.Compact.H28.Lk26.Data

/-! The certificate `c20h28_Lk26` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h28_Lk26_0_0_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_0 large_c20h28_Lk26_0_0_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_1_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_1 large_c20h28_Lk26_0_1_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_2_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_2 large_c20h28_Lk26_0_2_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_3_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_3 large_c20h28_Lk26_0_3_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_4_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_4 large_c20h28_Lk26_0_4_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_5_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_5 large_c20h28_Lk26_0_5_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c20h28_Lk26_0_6_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_6 large_c20h28_Lk26_0_6_cB = true :=
    by decide +kernel

theorem large_c20h28_Lk26_0_7_ok : checkOptBD 160 28 28 26 11 tabc_c20h28_Lk26_0 large_c20h28_Lk26_0_7 large_c20h28_Lk26_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
