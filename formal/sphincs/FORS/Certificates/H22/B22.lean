import FORS.Certificates.H22.B22.Checks0
import FORS.Certificates.H22.B22.Checks1
import FORS.Certificates.H22.B22.Checks2
import FORS.Certificates.H22.B22.Data
import FORS.Certificates.H22.B22.Small

/-! The certificate `h22_b22` (`Certificates/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h22_b22_0_ok : checkCoverW 22 22 24 10 947912705 72220000 724766703939296656949055313540022273 cover_h22_b22_0 = true :=
  checkCoverW_of_pt [large_h22_b22_0_0_cB, large_h22_b22_0_1_cB, large_h22_b22_0_2_cB, large_h22_b22_0_3_cB, large_h22_b22_0_4_cB, large_h22_b22_0_5_cB, large_h22_b22_0_6_cB, large_h22_b22_0_7_cB, large_h22_b22_0_8_cB, large_h22_b22_0_9_cB, large_h22_b22_0_10_cB]
    (.cons large_h22_b22_0_0_ok <| .cons large_h22_b22_0_1_ok <| .cons large_h22_b22_0_2_ok <| .cons large_h22_b22_0_3_ok <| .cons large_h22_b22_0_4_ok <| .cons large_h22_b22_0_5_ok <| .cons large_h22_b22_0_6_ok <| .cons large_h22_b22_0_7_ok <| .cons large_h22_b22_0_8_ok <| .cons large_h22_b22_0_9_ok <| .cons large_h22_b22_0_10_ok <| .nil)
    tabc_h22_b22_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h22_b22_ok : ForsPotential.checkCoversH 22 22 24 10 947912705 72220000 724766703939296656949055313540022273 [cover_h22_b22_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h22_b22_0_ok, by decide +kernel⟩

end FORS.Security.H0
