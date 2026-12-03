import FORS.Certificates.H24SW.Lk19.Data

/-! The certificate `h24_Lk19` (`Certificates/H24SW.lean`): the check of its SW cover. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem sw_h24_Lk19_ok : SWRoute.checkCoverSW 24 24 19 9 231425 16777216 790363695024114415431440669675094017 sw_h24_Lk19 = true := by decide +kernel

end FORS.Security.H0
