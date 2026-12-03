import FORS.Certificates.H28.B13.Data

/-! The certificate `h28_b13` (`Certificates/H28.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h28_b13_0_4_ok : checkOptB 28 13 24 10 tabc_h28_b13_0 large_h28_b13_0_4 large_h28_b13_0_4_cB = true :=
    by decide +kernel

theorem large_h28_b13_0_5_ok : checkOptB 28 13 24 10 tabc_h28_b13_0 large_h28_b13_0_5 large_h28_b13_0_5_cB = true :=
    by decide +kernel

theorem large_h28_b13_0_6_ok : checkOptB 28 13 24 10 tabc_h28_b13_0 large_h28_b13_0_6 large_h28_b13_0_6_cB = true :=
    by decide +kernel

theorem large_h28_b13_0_7_ok : checkOptB 28 13 24 10 tabc_h28_b13_0 large_h28_b13_0_7 large_h28_b13_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
