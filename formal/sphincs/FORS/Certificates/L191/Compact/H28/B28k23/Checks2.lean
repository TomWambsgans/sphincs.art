import FORS.Certificates.L191.Compact.H28.B28k23.Data

/-! The certificate `c24h28_b28k23` (`Certificates/L191/Compact/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c24h28_b28k23_0_8_ok : checkOptBD 192 28 28 23 12 tabc_c24h28_b28k23_0 large_c24h28_b28k23_0_8 large_c24h28_b28k23_0_8_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k23_0_9_ok : checkOptBD 192 28 28 23 12 tabc_c24h28_b28k23_0 large_c24h28_b28k23_0_9 large_c24h28_b28k23_0_9_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k23_0_10_ok : checkOptBD 192 28 28 23 12 tabc_c24h28_b28k23_0 large_c24h28_b28k23_0_10 large_c24h28_b28k23_0_10_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k23_0_11_ok : checkOptBD 192 28 28 23 12 tabc_c24h28_b28k23_0 large_c24h28_b28k23_0_11 large_c24h28_b28k23_0_11_cB = true :=
    by decide +kernel

end FORS.Security.H0
