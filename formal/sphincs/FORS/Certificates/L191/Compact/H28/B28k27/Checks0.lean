import FORS.Certificates.L191.Compact.H28.B28k27.Data

/-! The certificate `c24h28_b28k27` (`Certificates/L191/Compact/H28.lean`): the checks of its cover options, part 0. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c24h28_b28k27_0_0_ok : checkOptBD 192 28 28 27 12 tabc_c24h28_b28k27_0 large_c24h28_b28k27_0_0 large_c24h28_b28k27_0_0_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k27_0_1_ok : checkOptBD 192 28 28 27 12 tabc_c24h28_b28k27_0 large_c24h28_b28k27_0_1 large_c24h28_b28k27_0_1_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k27_0_2_ok : checkOptBD 192 28 28 27 12 tabc_c24h28_b28k27_0 large_c24h28_b28k27_0_2 large_c24h28_b28k27_0_2_cB = true :=
    by decide +kernel

theorem large_c24h28_b28k27_0_3_ok : checkOptBD 192 28 28 27 12 tabc_c24h28_b28k27_0 large_c24h28_b28k27_0_3 large_c24h28_b28k27_0_3_cB = true :=
    by decide +kernel

end FORS.Security.H0
