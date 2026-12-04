import FORS.Certificates.L191.Compact.H26.B20k23.Data

/-! The certificate `c24h26_b20k23` (`Certificates/L191/Compact/H26.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c24h26_b20k23_0_4_ok : checkOptBD 192 26 20 23 12 tabc_c24h26_b20k23_0 large_c24h26_b20k23_0_4 large_c24h26_b20k23_0_4_cB = true :=
    by decide +kernel

theorem large_c24h26_b20k23_0_5_ok : checkOptBD 192 26 20 23 12 tabc_c24h26_b20k23_0 large_c24h26_b20k23_0_5 large_c24h26_b20k23_0_5_cB = true :=
    by decide +kernel

theorem large_c24h26_b20k23_1_0_ok : checkOptBD 192 26 20 23 12 tabc_c24h26_b20k23_1 large_c24h26_b20k23_1_0 large_c24h26_b20k23_1_0_cB = true :=
    by decide +kernel

theorem largeh_c24h26_b20k23_0_0_ok : checkOptBD 192 26 20 23 12 tabch_c24h26_b20k23_0 largeh_c24h26_b20k23_0_0 largeh_c24h26_b20k23_0_0_cB = true :=
    by decide +kernel

end FORS.Security.H0
