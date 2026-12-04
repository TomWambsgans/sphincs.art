import FORS.Certificates.L191.Compact.H28.Lk32.Data

/-! The certificate `c24h28_Lk32` (`Certificates/L191/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c24h28_Lk32_0_8_ok : checkOptBD 192 28 28 32 11 tabc_c24h28_Lk32_0 large_c24h28_Lk32_0_8 large_c24h28_Lk32_0_8_cB = true :=
    by decide +kernel

theorem large_c24h28_Lk32_0_9_ok : checkOptBD 192 28 28 32 11 tabc_c24h28_Lk32_0 large_c24h28_Lk32_0_9 large_c24h28_Lk32_0_9_cB = true :=
    by decide +kernel

theorem large_c24h28_Lk32_0_10_ok : checkOptBD 192 28 28 32 11 tabc_c24h28_Lk32_0 large_c24h28_Lk32_0_10 large_c24h28_Lk32_0_10_cB = true :=
    checkOptBD_build (by decide +kernel)

theorem large_c24h28_Lk32_0_11_ok : checkOptBD 192 28 28 32 11 tabc_c24h28_Lk32_0 large_c24h28_Lk32_0_11 large_c24h28_Lk32_0_11_cB = true :=
    checkOptBD_build (by decide +kernel)

end FORS.Security.H0
