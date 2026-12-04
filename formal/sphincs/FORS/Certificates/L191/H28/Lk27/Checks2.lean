import FORS.Certificates.L191.H28.Lk27.Data

/-! The certificate `s24h28_Lk27` (`Certificates/L191/H28.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_s24h28_Lk27_0_8_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_8 large_s24h28_Lk27_0_8_cB = true :=
    by decide +kernel

theorem large_s24h28_Lk27_0_9_ok : checkOptBD 192 28 28 27 10 tabc_s24h28_Lk27_0 large_s24h28_Lk27_0_9 large_s24h28_Lk27_0_9_cB = true :=
    by decide +kernel

end FORS.Security.H0
