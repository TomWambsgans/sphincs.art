import FORS.Certificates.L159.Compact.H28.B20k22.Data

/-! The certificate `c20h28_b20k22` (`Certificates/L159/Compact/H28.lean`): the checks of its cover options, part 3. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem largeh_c20h28_b20k22_0_1_ok : checkOptBD 160 28 20 22 12 tabch_c20h28_b20k22_0 largeh_c20h28_b20k22_0_1 largeh_c20h28_b20k22_0_1_cB = true :=
    by decide +kernel

end FORS.Security.H0
