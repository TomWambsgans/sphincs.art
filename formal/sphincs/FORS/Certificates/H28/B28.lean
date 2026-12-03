import FORS.Certificates.H28.B28.Checks0
import FORS.Certificates.H28.B28.Checks1
import FORS.Certificates.H28.B28.Checks2
import FORS.Certificates.H28.B28.Checks3
import FORS.Certificates.H28.B28.Data
import FORS.Certificates.H28.B28.Small

/-! The certificate `h28_b28` (`Certificates/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h28_b28_0_ok : checkCoverW 28 28 24 10 60666413057 4731000000 139717882088801910955548427853758465 cover_h28_b28_0 = true :=
  checkCoverW_of_pt [large_h28_b28_0_0_cB, large_h28_b28_0_1_cB, large_h28_b28_0_2_cB, large_h28_b28_0_3_cB, large_h28_b28_0_4_cB, large_h28_b28_0_5_cB, large_h28_b28_0_6_cB, large_h28_b28_0_7_cB, large_h28_b28_0_8_cB, large_h28_b28_0_9_cB, large_h28_b28_0_10_cB, large_h28_b28_0_11_cB, large_h28_b28_0_12_cB, large_h28_b28_0_13_cB]
    (.cons large_h28_b28_0_0_ok <| .cons large_h28_b28_0_1_ok <| .cons large_h28_b28_0_2_ok <| .cons large_h28_b28_0_3_ok <| .cons large_h28_b28_0_4_ok <| .cons large_h28_b28_0_5_ok <| .cons large_h28_b28_0_6_ok <| .cons large_h28_b28_0_7_ok <| .cons large_h28_b28_0_8_ok <| .cons large_h28_b28_0_9_ok <| .cons large_h28_b28_0_10_ok <| .cons large_h28_b28_0_11_ok <| .cons large_h28_b28_0_12_ok <| .cons large_h28_b28_0_13_ok <| .nil)
    tabc_h28_b28_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h28_b28_ok : ForsPotential.checkCoversH 28 28 24 10 60666413057 4731000000 139717882088801910955548427853758465 [cover_h28_b28_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h28_b28_0_ok, by decide +kernel⟩

end FORS.Security.H0
