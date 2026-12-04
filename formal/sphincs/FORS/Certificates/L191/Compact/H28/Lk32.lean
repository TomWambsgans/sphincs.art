import FORS.Certificates.L191.Compact.H28.Lk32.Checks0
import FORS.Certificates.L191.Compact.H28.Lk32.Checks1
import FORS.Certificates.L191.Compact.H28.Lk32.Checks2
import FORS.Certificates.L191.Compact.H28.Lk32.Data
import FORS.Certificates.L191.Compact.H28.Lk32.Small

/-! The certificate `c24h28_Lk32` (`Certificates/L191/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c24h28_Lk32_0_ok : checkCoverWD 192 28 28 32 11 788481 5615000000 7949603338884709808370022876294888147329877215352455169 cover_c24h28_Lk32_0 = true :=
  checkCoverWD_of_pt [large_c24h28_Lk32_0_0_cB, large_c24h28_Lk32_0_1_cB, large_c24h28_Lk32_0_2_cB, large_c24h28_Lk32_0_3_cB, large_c24h28_Lk32_0_4_cB, large_c24h28_Lk32_0_5_cB, large_c24h28_Lk32_0_6_cB, large_c24h28_Lk32_0_7_cB, large_c24h28_Lk32_0_8_cB, large_c24h28_Lk32_0_9_cB, large_c24h28_Lk32_0_10_cB, large_c24h28_Lk32_0_11_cB]
    (.cons large_c24h28_Lk32_0_0_ok <| .cons large_c24h28_Lk32_0_1_ok <| .cons large_c24h28_Lk32_0_2_ok <| .cons large_c24h28_Lk32_0_3_ok <| .cons large_c24h28_Lk32_0_4_ok <| .cons large_c24h28_Lk32_0_5_ok <| .cons large_c24h28_Lk32_0_6_ok <| .cons large_c24h28_Lk32_0_7_ok <| .cons large_c24h28_Lk32_0_8_ok <| .cons large_c24h28_Lk32_0_9_ok <| .cons large_c24h28_Lk32_0_10_ok <| .cons large_c24h28_Lk32_0_11_ok <| .nil)
    tabc_c24h28_Lk32_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_c24h28_Lk32_ok : ForsPotential.checkCoversHD 192 28 28 32 11 788481 5615000000 7949603338884709808370022876294888147329877215352455169 [cover_c24h28_Lk32_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c24h28_Lk32_0_ok, by decide +kernel⟩

end FORS.Security.H0
