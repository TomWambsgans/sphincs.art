import FORS.Certificates.H26.B12.Data

/-! The certificate `h26_b12` (`Certificates/H26.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_h26_b12_0_4_ok : checkOptB 26 12 24 10 tabc_h26_b12_0 large_h26_b12_0_4 large_h26_b12_0_4_cB = true :=
    by decide +kernel

theorem large_h26_b12_0_5_ok : checkOptB 26 12 24 10 tabc_h26_b12_0 large_h26_b12_0_5 large_h26_b12_0_5_cB = true :=
    by decide +kernel

theorem large_h26_b12_1_0_ok : checkOptB 26 12 24 10 tabc_h26_b12_1 large_h26_b12_1_0 large_h26_b12_1_0_cB = true :=
    checkOptB_build (by decide +kernel)

theorem largeh_h26_b12_0_0_ok : checkOptB 26 12 24 10 tabch_h26_b12_0 largeh_h26_b12_0_0 largeh_h26_b12_0_0_cB = true :=
    checkOptB_build (by decide +kernel)

end FORS.Security.H0
