import FORS.Certificates.L191.Compact.H22.B22k23.Checks0
import FORS.Certificates.L191.Compact.H22.B22k23.Checks1
import FORS.Certificates.L191.Compact.H22.B22k23.Data
import FORS.Certificates.L191.Compact.H22.B22k23.Small

/-! The certificate `c24h22_b22k23` (`Certificates/L191/Compact/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c24h22_b22k23_0_ok : checkCoverWD 192 22 22 23 12 3229614081 22100000 11242436857337196229896232936068341148196490599133609985 cover_c24h22_b22k23_0 = true :=
  checkCoverWD_of_pt [large_c24h22_b22k23_0_0_cB, large_c24h22_b22k23_0_1_cB, large_c24h22_b22k23_0_2_cB, large_c24h22_b22k23_0_3_cB, large_c24h22_b22k23_0_4_cB, large_c24h22_b22k23_0_5_cB, large_c24h22_b22k23_0_6_cB]
    (.cons large_c24h22_b22k23_0_0_ok <| .cons large_c24h22_b22k23_0_1_ok <| .cons large_c24h22_b22k23_0_2_ok <| .cons large_c24h22_b22k23_0_3_ok <| .cons large_c24h22_b22k23_0_4_ok <| .cons large_c24h22_b22k23_0_5_ok <| .cons large_c24h22_b22k23_0_6_ok <| .nil)
    tabc_c24h22_b22k23_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_c24h22_b22k23_ok : ForsPotential.checkCoversHD 192 22 22 23 12 3229614081 22100000 11242436857337196229896232936068341148196490599133609985 [cover_c24h22_b22k23_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c24h22_b22k23_0_ok, by decide +kernel⟩

end FORS.Security.H0
