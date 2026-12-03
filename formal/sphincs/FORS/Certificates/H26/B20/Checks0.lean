import FORS.Certificates.H26.B20.Data

/-! The certificate `h26_b20` (`Certificates/H26.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h26_b20_0_0_ok : checkOptB 26 20 24 10 tabc_h26_b20_0 large_h26_b20_0_0 large_h26_b20_0_0_cB = true :=
    by decide +kernel

theorem large_h26_b20_0_1_ok : checkOptB 26 20 24 10 tabc_h26_b20_0 large_h26_b20_0_1 large_h26_b20_0_1_cB = true :=
    by decide +kernel

theorem large_h26_b20_0_2_ok : checkOptB 26 20 24 10 tabc_h26_b20_0 large_h26_b20_0_2 large_h26_b20_0_2_cB = true :=
    by decide +kernel

theorem large_h26_b20_0_3_ok : checkOptB 26 20 24 10 tabc_h26_b20_0 large_h26_b20_0_3 large_h26_b20_0_3_cB = true :=
    by decide +kernel

end FORS.Security.H0
