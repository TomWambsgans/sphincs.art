import FORS.Certificates.L159.H20.B12k32.Data

/-! The certificate `s20h20_b12k32` (`Certificates/L159/H20.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s20h20_b12k32_0_0_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_0 large_s20h20_b12k32_0_0_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_1_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_1 large_s20h20_b12k32_0_1_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_2_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_2 large_s20h20_b12k32_0_2_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_3_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_3 large_s20h20_b12k32_0_3_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_4_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_4 large_s20h20_b12k32_0_4_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_5_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_5 large_s20h20_b12k32_0_5_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_6_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_6 large_s20h20_b12k32_0_6_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_7_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_7 large_s20h20_b12k32_0_7_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_0_8_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_0 large_s20h20_b12k32_0_8 large_s20h20_b12k32_0_8_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_s20h20_b12k32_1_0_ok : checkOptBD 160 20 12 32 10 tabc_s20h20_b12k32_1 large_s20h20_b12k32_1_0 large_s20h20_b12k32_1_0_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem largeh_s20h20_b12k32_0_0_ok : checkOptBD 160 20 12 32 10 tabch_s20h20_b12k32_0 largeh_s20h20_b12k32_0_0 largeh_s20h20_b12k32_0_0_cB = true :=
    checkOptBD_build (by decide +kernel)

end FORS.Security.H0
