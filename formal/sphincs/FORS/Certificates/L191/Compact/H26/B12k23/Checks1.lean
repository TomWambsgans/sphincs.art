import FORS.Certificates.L191.Compact.H26.B12k23.Data

/-! The certificate `c24h26_b12k23` (`Certificates/L191/Compact/H26.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c24h26_b12k23_0_4_ok : checkOptBD 192 26 12 23 12 tabc_c24h26_b12k23_0 large_c24h26_b12k23_0_4 large_c24h26_b12k23_0_4_cB = true :=
    by decide +kernel

theorem large_c24h26_b12k23_0_5_ok : checkOptBD 192 26 12 23 12 tabc_c24h26_b12k23_0 large_c24h26_b12k23_0_5 large_c24h26_b12k23_0_5_cB = true :=
    by decide +kernel

theorem large_c24h26_b12k23_0_6_ok : checkOptBD 192 26 12 23 12 tabc_c24h26_b12k23_0 large_c24h26_b12k23_0_6 large_c24h26_b12k23_0_6_cB = true :=
    by decide +kernel

theorem large_c24h26_b12k23_0_7_ok : checkOptBD 192 26 12 23 12 tabc_c24h26_b12k23_0 large_c24h26_b12k23_0_7 large_c24h26_b12k23_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
