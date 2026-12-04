import FORS.Certificates.L191.H28.Lk27.Data

/-! The certificate `s24h28_Lk27` (`Certificates/L191/H28.lean`): the checks of its cover options, part 1. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s24h28_Lk27_0_4_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_4 large_s24h28_Lk27_0_4_cB = true :=
    by decide +kernel

theorem large_s24h28_Lk27_0_5_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_5 large_s24h28_Lk27_0_5_cB = true :=
    by decide +kernel

theorem large_s24h28_Lk27_0_6_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_6 large_s24h28_Lk27_0_6_cB = true :=
    by decide +kernel

theorem large_s24h28_Lk27_0_7_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_7 large_s24h28_Lk27_0_7_cB = true :=
    by decide +kernel

end FORS.Security.H0
