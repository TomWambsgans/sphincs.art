import FORS.Certificates.L159.H28.Lk22.Checks0
import FORS.Certificates.L159.H28.Lk22.Checks1
import FORS.Certificates.L159.H28.Lk22.Data
import FORS.Certificates.L159.H28.Lk22.Small

/-! The certificate `s20h28_Lk22` (`Certificates/L159/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s20h28_Lk22_0_ok : checkCoverWD 160 28 28 22 10 329729 443700000 3394586222074289345640195406418867744445300737 cover_s20h28_Lk22_0 = true :=
  checkCoverWD_of_pt [large_s20h28_Lk22_0_0_cB, large_s20h28_Lk22_0_1_cB, large_s20h28_Lk22_0_2_cB, large_s20h28_Lk22_0_3_cB, large_s20h28_Lk22_0_4_cB, large_s20h28_Lk22_0_5_cB, large_s20h28_Lk22_0_6_cB]
    (.cons large_s20h28_Lk22_0_0_ok <| .cons large_s20h28_Lk22_0_1_ok <| .cons large_s20h28_Lk22_0_2_ok <| .cons large_s20h28_Lk22_0_3_ok <| .cons large_s20h28_Lk22_0_4_ok <| .cons large_s20h28_Lk22_0_5_ok <| .cons large_s20h28_Lk22_0_6_ok <| .nil)
    tabc_s20h28_Lk22_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_s20h28_Lk22_ok : ForsPotential.checkCoversHD 160 28 28 22 10 329729 443700000 3394586222074289345640195406418867744445300737 [cover_s20h28_Lk22_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s20h28_Lk22_0_ok, by decide +kernel⟩

end FORS.Security.H0
