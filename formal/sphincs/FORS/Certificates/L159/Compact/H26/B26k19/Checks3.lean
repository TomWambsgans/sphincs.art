import FORS.Certificates.L159.Compact.H26.B26k19.Data

/-! The certificate `c20h26_b26k19` (`Certificates/L159/Compact/H26.lean`): the checks of its cover options, part 3. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem large_c20h26_b26k19_0_12_ok : checkOptBD 160 26 26 19 12 tabc_c20h26_b26k19_0 large_c20h26_b26k19_0_12 large_c20h26_b26k19_0_12_cB = true :=
    by decide +kernel

theorem large_c20h26_b26k19_0_13_ok : checkOptBD 160 26 26 19 12 tabc_c20h26_b26k19_0 large_c20h26_b26k19_0_13 large_c20h26_b26k19_0_13_cB = true :=
    by decide +kernel

theorem large_c20h26_b26k19_0_14_ok : checkOptBD 160 26 26 19 12 tabc_c20h26_b26k19_0 large_c20h26_b26k19_0_14 large_c20h26_b26k19_0_14_cB = true :=
    by decide +kernel

end FORS.Security.H0
