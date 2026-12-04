import FORS.Certificates.L191.Compact.H28.B28k23.Checks0
import FORS.Certificates.L191.Compact.H28.B28k23.Checks1
import FORS.Certificates.L191.Compact.H28.B28k23.Checks2
import FORS.Certificates.L191.Compact.H28.B28k23.Data
import FORS.Certificates.L191.Compact.H28.B28k23.Small

/-! The certificate `c24h28_b28k23` (`Certificates/L191/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c24h28_b28k23_0_ok : checkCoverWD 192 28 28 23 12 206695301121 1572000000 2810609214334299057474058234017085287049122649783402497 cover_c24h28_b28k23_0 = true :=
  checkCoverWD_of_pt [large_c24h28_b28k23_0_0_cB, large_c24h28_b28k23_0_1_cB, large_c24h28_b28k23_0_2_cB, large_c24h28_b28k23_0_3_cB, large_c24h28_b28k23_0_4_cB, large_c24h28_b28k23_0_5_cB, large_c24h28_b28k23_0_6_cB, large_c24h28_b28k23_0_7_cB, large_c24h28_b28k23_0_8_cB, large_c24h28_b28k23_0_9_cB, large_c24h28_b28k23_0_10_cB, large_c24h28_b28k23_0_11_cB]
    (.cons large_c24h28_b28k23_0_0_ok <| .cons large_c24h28_b28k23_0_1_ok <| .cons large_c24h28_b28k23_0_2_ok <| .cons large_c24h28_b28k23_0_3_ok <| .cons large_c24h28_b28k23_0_4_ok <| .cons large_c24h28_b28k23_0_5_ok <| .cons large_c24h28_b28k23_0_6_ok <| .cons large_c24h28_b28k23_0_7_ok <| .cons large_c24h28_b28k23_0_8_ok <| .cons large_c24h28_b28k23_0_9_ok <| .cons large_c24h28_b28k23_0_10_ok <| .cons large_c24h28_b28k23_0_11_ok <| .nil)
    tabc_c24h28_b28k23_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_c24h28_b28k23_ok : ForsPotential.checkCoversHD 192 28 28 23 12 206695301121 1572000000 2810609214334299057474058234017085287049122649783402497 [cover_c24h28_b28k23_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c24h28_b28k23_0_ok, by decide +kernel⟩

end FORS.Security.H0
