import FORS.Certificates.Compact.H26.B20k13.Data

/-! The certificate `c26_b20k13` (`Certificates/Compact/H26.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c26_b20k13_0_4_ok : checkOptB 26 20 13 13 tabc_c26_b20k13_0 large_c26_b20k13_0_4 large_c26_b20k13_0_4_cB = true :=
    by decide +kernel

theorem large_c26_b20k13_0_5_ok : checkOptB 26 20 13 13 tabc_c26_b20k13_0 large_c26_b20k13_0_5 large_c26_b20k13_0_5_cB = true :=
    by decide +kernel

theorem large_c26_b20k13_0_6_ok : checkOptB 26 20 13 13 tabc_c26_b20k13_0 large_c26_b20k13_0_6 large_c26_b20k13_0_6_cB = true :=
    by decide +kernel

theorem large_c26_b20k13_1_0_ok : checkOptB 26 20 13 13 tabc_c26_b20k13_1 large_c26_b20k13_1_0 large_c26_b20k13_1_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
