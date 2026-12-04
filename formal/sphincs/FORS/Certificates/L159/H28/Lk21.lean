import FORS.Certificates.L159.H28.Lk21.Checks0
import FORS.Certificates.L159.H28.Lk21.Checks1
import FORS.Certificates.L159.H28.Lk21.Checks2
import FORS.Certificates.L159.H28.Lk21.Data
import FORS.Certificates.L159.H28.Lk21.Small

/-! The certificate `s20h28_Lk21` (`Certificates/L159/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s20h28_Lk21_0_ok : checkCoverWD 160 28 28 21 11 329729 1253000000 848646555518572336410048851604716936111325185 cover_s20h28_Lk21_0 = true :=
  checkCoverWD_of_pt [large_s20h28_Lk21_0_0_cB, large_s20h28_Lk21_0_1_cB, large_s20h28_Lk21_0_2_cB, large_s20h28_Lk21_0_3_cB, large_s20h28_Lk21_0_4_cB, large_s20h28_Lk21_0_5_cB, large_s20h28_Lk21_0_6_cB, large_s20h28_Lk21_0_7_cB, large_s20h28_Lk21_0_8_cB, large_s20h28_Lk21_0_9_cB]
    (.cons large_s20h28_Lk21_0_0_ok <| .cons large_s20h28_Lk21_0_1_ok <| .cons large_s20h28_Lk21_0_2_ok <| .cons large_s20h28_Lk21_0_3_ok <| .cons large_s20h28_Lk21_0_4_ok <| .cons large_s20h28_Lk21_0_5_ok <| .cons large_s20h28_Lk21_0_6_ok <| .cons large_s20h28_Lk21_0_7_ok <| .cons large_s20h28_Lk21_0_8_ok <| .cons large_s20h28_Lk21_0_9_ok <| .nil)
    tabc_s20h28_Lk21_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_s20h28_Lk21_ok : ForsPotential.checkCoversHD 160 28 28 21 11 329729 1253000000 848646555518572336410048851604716936111325185 [cover_s20h28_Lk21_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s20h28_Lk21_0_ok, by decide +kernel⟩

end FORS.Security.H0
