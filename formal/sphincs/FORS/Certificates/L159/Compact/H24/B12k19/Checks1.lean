import FORS.Certificates.L159.Compact.H24.B12k19.Data

/-! The certificate `c20h24_b12k19` (`Certificates/L159/Compact/H24.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h24_b12k19_0_4_ok : checkOptBD 160 24 12 19 12 tabc_c20h24_b12k19_0 large_c20h24_b12k19_0_4 large_c20h24_b12k19_0_4_cB = true :=
    by decide +kernel

theorem large_c20h24_b12k19_0_5_ok : checkOptBD 160 24 12 19 12 tabc_c20h24_b12k19_0 large_c20h24_b12k19_0_5 large_c20h24_b12k19_0_5_cB = true :=
    by decide +kernel

theorem large_c20h24_b12k19_1_0_ok : checkOptBD 160 24 12 19 12 tabc_c20h24_b12k19_1 large_c20h24_b12k19_1_0 large_c20h24_b12k19_1_0_cB = true :=
    by decide +kernel

theorem largeh_c20h24_b12k19_0_0_ok : checkOptBD 160 24 12 19 12 tabch_c20h24_b12k19_0 largeh_c20h24_b12k19_0_0 largeh_c20h24_b12k19_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
