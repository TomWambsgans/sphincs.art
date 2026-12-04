import FORS.Certificates.L159.Compact.H26.B26k19.Checks0
import FORS.Certificates.L159.Compact.H26.B26k19.Checks1
import FORS.Certificates.L159.Compact.H26.B26k19.Checks2
import FORS.Certificates.L159.Compact.H26.B26k19.Checks3
import FORS.Certificates.L159.Compact.H26.B26k19.Data
import FORS.Certificates.L159.Compact.H26.B26k19.Small

/-! The certificate `c20h26_b26k19` (`Certificates/L159/Compact/H26.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c20h26_b26k19_0_ok : checkCoverWD 160 26 26 19 12 43083890689 429800000 389106161331124188854790463718677705668952065 cover_c20h26_b26k19_0 = true :=
  checkCoverWD_of_pt [large_c20h26_b26k19_0_0_cB, large_c20h26_b26k19_0_1_cB, large_c20h26_b26k19_0_2_cB, large_c20h26_b26k19_0_3_cB, large_c20h26_b26k19_0_4_cB, large_c20h26_b26k19_0_5_cB, large_c20h26_b26k19_0_6_cB, large_c20h26_b26k19_0_7_cB, large_c20h26_b26k19_0_8_cB, large_c20h26_b26k19_0_9_cB, large_c20h26_b26k19_0_10_cB, large_c20h26_b26k19_0_11_cB, large_c20h26_b26k19_0_12_cB, large_c20h26_b26k19_0_13_cB, large_c20h26_b26k19_0_14_cB]
    (.cons large_c20h26_b26k19_0_0_ok <| .cons large_c20h26_b26k19_0_1_ok <| .cons large_c20h26_b26k19_0_2_ok <| .cons large_c20h26_b26k19_0_3_ok <| .cons large_c20h26_b26k19_0_4_ok <| .cons large_c20h26_b26k19_0_5_ok <| .cons large_c20h26_b26k19_0_6_ok <| .cons large_c20h26_b26k19_0_7_ok <| .cons large_c20h26_b26k19_0_8_ok <| .cons large_c20h26_b26k19_0_9_ok <| .cons large_c20h26_b26k19_0_10_ok <| .cons large_c20h26_b26k19_0_11_ok <| .cons large_c20h26_b26k19_0_12_ok <| .cons large_c20h26_b26k19_0_13_ok <| .cons large_c20h26_b26k19_0_14_ok <| .nil)
    tabc_c20h26_b26k19_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_c20h26_b26k19_ok : ForsPotential.checkCoversHD 160 26 26 19 12 43083890689 429800000 389106161331124188854790463718677705668952065 [cover_c20h26_b26k19_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c20h26_b26k19_0_ok, by decide +kernel⟩

end FORS.Security.H0
