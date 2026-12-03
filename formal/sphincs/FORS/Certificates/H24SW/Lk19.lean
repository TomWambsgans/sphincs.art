import FORS.Certificates.H24SW.Lk19.Checks0
import FORS.Certificates.H24SW.Lk19.Checks1
import FORS.Certificates.H24SW.Lk19.Checks2
import FORS.Certificates.H24SW.Lk19.Data
import FORS.Certificates.H24SW.Lk19.SW
import FORS.Certificates.H24SW.Lk19.Small

/-! The certificate `h24_Lk19` (`Certificates/H24SW.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h24_Lk19_0_ok : checkCoverW 24 24 19 9 231425 16777216 5206504621764653281337426508368576512 cover_h24_Lk19_0 = true :=
  checkCoverW_of_pt [large_h24_Lk19_0_0_cB, large_h24_Lk19_0_1_cB, large_h24_Lk19_0_2_cB, large_h24_Lk19_0_3_cB, large_h24_Lk19_0_4_cB, large_h24_Lk19_0_5_cB, large_h24_Lk19_0_6_cB, large_h24_Lk19_0_7_cB, large_h24_Lk19_0_8_cB, large_h24_Lk19_0_9_cB, large_h24_Lk19_0_10_cB]
    (.cons large_h24_Lk19_0_0_ok <| .cons large_h24_Lk19_0_1_ok <| .cons large_h24_Lk19_0_2_ok <| .cons large_h24_Lk19_0_3_ok <| .cons large_h24_Lk19_0_4_ok <| .cons large_h24_Lk19_0_5_ok <| .cons large_h24_Lk19_0_6_ok <| .cons large_h24_Lk19_0_7_ok <| .cons large_h24_Lk19_0_8_ok <| .cons large_h24_Lk19_0_9_ok <| .cons large_h24_Lk19_0_10_ok <| .nil)
    tabc_h24_Lk19_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h24_Lk19_ok : ForsPotential.checkCoversH 24 24 19 9 231425 16777216 5206504621764653281337426508368576512 [cover_h24_Lk19_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h24_Lk19_0_ok, by decide +kernel⟩

end FORS.Security.H0
