import FORS.Certificates.L159.Compact.H24.B24k19.Data

/-! The certificate `c20h24_b24k19` (`Certificates/L159/Compact/H24.lean`): the checks of its cover options, part 2. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h24_b24k19_0_8_ok : checkOptBD 160 24 24 19 12 tabc_c20h24_b24k19_0 large_c20h24_b24k19_0_8 large_c20h24_b24k19_0_8_cB = true :=
    by decide +kernel

end FORS.Security.H0
