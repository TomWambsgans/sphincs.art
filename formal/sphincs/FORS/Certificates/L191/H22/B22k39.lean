import FORS.Certificates.L191.H22.B22k39.Checks0
import FORS.Certificates.L191.H22.B22k39.Data
import FORS.Certificates.L191.H22.B22k39.Small

/-! The certificate `s24h22_b22k39` (`Certificates/L191/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s24h22_b22k39_0_ok : checkCoverWD 192 22 22 39 10 1619001345 80070000 37814899408204336670388254902804377331815678160574349313 cover_s24h22_b22k39_0 = true :=
  checkCoverWD_of_pt [large_s24h22_b22k39_0_0_cB, large_s24h22_b22k39_0_1_cB, large_s24h22_b22k39_0_2_cB, large_s24h22_b22k39_0_3_cB, large_s24h22_b22k39_0_4_cB, large_s24h22_b22k39_0_5_cB, large_s24h22_b22k39_0_6_cB, large_s24h22_b22k39_0_7_cB, large_s24h22_b22k39_0_8_cB, large_s24h22_b22k39_0_9_cB]
    (.cons large_s24h22_b22k39_0_0_ok <| .cons large_s24h22_b22k39_0_1_ok <| .cons large_s24h22_b22k39_0_2_ok <| .cons large_s24h22_b22k39_0_3_ok <| .cons large_s24h22_b22k39_0_4_ok <| .cons large_s24h22_b22k39_0_5_ok <| .cons large_s24h22_b22k39_0_6_ok <| .cons large_s24h22_b22k39_0_7_ok <| .cons large_s24h22_b22k39_0_8_ok <| .cons large_s24h22_b22k39_0_9_ok <| .nil)
    tabc_s24h22_b22k39_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_s24h22_b22k39_ok : ForsPotential.checkCoversHD 192 22 22 39 10 1619001345 80070000 37814899408204336670388254902804377331815678160574349313 [cover_s24h22_b22k39_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s24h22_b22k39_0_ok, by decide +kernel⟩

end FORS.Security.H0
