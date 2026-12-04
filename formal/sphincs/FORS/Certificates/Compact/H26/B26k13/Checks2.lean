import FORS.Certificates.Compact.H26.B26k13.Data

/-! The certificate `c26_b26k13` (`Certificates/Compact/H26.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c26_b26k13_0_8_ok : checkOptB 26 26 13 13 tabc_c26_b26k13_0 large_c26_b26k13_0_8 large_c26_b26k13_0_8_cB = true :=
    by decide +kernel

theorem large_c26_b26k13_0_9_ok : checkOptB 26 26 13 13 tabc_c26_b26k13_0 large_c26_b26k13_0_9 large_c26_b26k13_0_9_cB = true :=
    by decide +kernel

theorem large_c26_b26k13_0_10_ok : checkOptB 26 26 13 13 tabc_c26_b26k13_0 large_c26_b26k13_0_10 large_c26_b26k13_0_10_cB = true :=
    by decide +kernel

end FORS.Security.H0
