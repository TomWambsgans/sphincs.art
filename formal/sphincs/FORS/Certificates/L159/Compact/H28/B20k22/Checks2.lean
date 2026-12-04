import FORS.Certificates.L159.Compact.H28.B20k22.Data

/-! The certificate `c20h28_b20k22` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h28_b20k22_0_8_ok : checkOptBD 160 28 20 22 12 tabc_c20h28_b20k22_0 large_c20h28_b20k22_0_8 large_c20h28_b20k22_0_8_cB = true :=
    by decide +kernel

theorem large_c20h28_b20k22_0_9_ok : checkOptBD 160 28 20 22 12 tabc_c20h28_b20k22_0 large_c20h28_b20k22_0_9 large_c20h28_b20k22_0_9_cB = true :=
    by decide +kernel

theorem large_c20h28_b20k22_1_0_ok : checkOptBD 160 28 20 22 12 tabc_c20h28_b20k22_1 large_c20h28_b20k22_1_0 large_c20h28_b20k22_1_0_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem largeh_c20h28_b20k22_0_0_ok : checkOptBD 160 28 20 22 12 tabch_c20h28_b20k22_0 largeh_c20h28_b20k22_0_0 largeh_c20h28_b20k22_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
