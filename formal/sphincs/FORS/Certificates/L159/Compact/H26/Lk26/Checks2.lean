import FORS.Certificates.L159.Compact.H26.Lk26.Data

/-! The certificate `c20h26_Lk26` (`Certificates/L159/Compact/H26.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h26_Lk26_0_8_ok : checkOptBD 160 26 26 26 11 tabc_c20h26_Lk26_0 large_c20h26_Lk26_0_8 large_c20h26_Lk26_0_8_cB = true :=
    by decide +kernel

end FORS.Security.H0
