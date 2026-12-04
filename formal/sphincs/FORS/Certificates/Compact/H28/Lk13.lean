import FORS.Certificates.Compact.H28.Lk13.Checks0
import FORS.Certificates.Compact.H28.Lk13.Checks1
import FORS.Certificates.Compact.H28.Lk13.Checks2
import FORS.Certificates.Compact.H28.Lk13.Checks3
import FORS.Certificates.Compact.H28.Lk13.Data
import FORS.Certificates.Compact.H28.Lk13.Small

/-! The certificate `c28_Lk13` (`Certificates/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c28_Lk13_0_ok : checkCoverW 28 28 13 11 2039809 78380000 58744133097657355467060797016899585 cover_c28_Lk13_0 = true :=
  checkCoverW_of_pt [large_c28_Lk13_0_0_cB, large_c28_Lk13_0_1_cB, large_c28_Lk13_0_2_cB, large_c28_Lk13_0_3_cB, large_c28_Lk13_0_4_cB, large_c28_Lk13_0_5_cB, large_c28_Lk13_0_6_cB, large_c28_Lk13_0_7_cB, large_c28_Lk13_0_8_cB, large_c28_Lk13_0_9_cB, large_c28_Lk13_0_10_cB, large_c28_Lk13_0_11_cB, large_c28_Lk13_0_12_cB, large_c28_Lk13_0_13_cB, large_c28_Lk13_0_14_cB, large_c28_Lk13_0_15_cB]
    (.cons large_c28_Lk13_0_0_ok <| .cons large_c28_Lk13_0_1_ok <| .cons large_c28_Lk13_0_2_ok <| .cons large_c28_Lk13_0_3_ok <| .cons large_c28_Lk13_0_4_ok <| .cons large_c28_Lk13_0_5_ok <| .cons large_c28_Lk13_0_6_ok <| .cons large_c28_Lk13_0_7_ok <| .cons large_c28_Lk13_0_8_ok <| .cons large_c28_Lk13_0_9_ok <| .cons large_c28_Lk13_0_10_ok <| .cons large_c28_Lk13_0_11_ok <| .cons large_c28_Lk13_0_12_ok <| .cons large_c28_Lk13_0_13_ok <| .cons large_c28_Lk13_0_14_ok <| .cons large_c28_Lk13_0_15_ok <| .nil)
    tabc_c28_Lk13_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_c28_Lk13_ok : ForsPotential.checkCoversH 28 28 13 11 2039809 78380000 58744133097657355467060797016899585 [cover_c28_Lk13_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_c28_Lk13_0_ok, by decide +kernel⟩

end FORS.Security.H0
