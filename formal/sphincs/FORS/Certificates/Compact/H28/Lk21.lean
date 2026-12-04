import FORS.Certificates.Compact.H28.Lk21.Checks0
import FORS.Certificates.Compact.H28.Lk21.Checks1
import FORS.Certificates.Compact.H28.Lk21.Checks2
import FORS.Certificates.Compact.H28.Lk21.Data
import FORS.Certificates.Compact.H28.Lk21.Small

/-! The certificate `c28_Lk21` (`Certificates/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c28_Lk21_0_ok : checkCoverW 28 28 21 11 2039809 6122000000 41538374868278621028243970633760769 cover_c28_Lk21_0 = true :=
  checkCoverW_of_pt [large_c28_Lk21_0_0_cB, large_c28_Lk21_0_1_cB, large_c28_Lk21_0_2_cB, large_c28_Lk21_0_3_cB, large_c28_Lk21_0_4_cB, large_c28_Lk21_0_5_cB, large_c28_Lk21_0_6_cB, large_c28_Lk21_0_7_cB, large_c28_Lk21_0_8_cB, large_c28_Lk21_0_9_cB, large_c28_Lk21_0_10_cB]
    (.cons large_c28_Lk21_0_0_ok <| .cons large_c28_Lk21_0_1_ok <| .cons large_c28_Lk21_0_2_ok <| .cons large_c28_Lk21_0_3_ok <| .cons large_c28_Lk21_0_4_ok <| .cons large_c28_Lk21_0_5_ok <| .cons large_c28_Lk21_0_6_ok <| .cons large_c28_Lk21_0_7_ok <| .cons large_c28_Lk21_0_8_ok <| .cons large_c28_Lk21_0_9_ok <| .cons large_c28_Lk21_0_10_ok <| .nil)
    tabc_c28_Lk21_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_c28_Lk21_ok : ForsPotential.checkCoversH 28 28 21 11 2039809 6122000000 41538374868278621028243970633760769 [cover_c28_Lk21_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_c28_Lk21_0_ok, by decide +kernel⟩

end FORS.Security.H0
