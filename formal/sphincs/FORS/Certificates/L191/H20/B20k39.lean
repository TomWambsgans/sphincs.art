import FORS.Certificates.L191.H20.B20k39.Checks0
import FORS.Certificates.L191.H20.B20k39.Data
import FORS.Certificates.L191.H20.B20k39.Small

/-! The certificate `s24h20_b20k39` (`Certificates/L191/H20.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s24h20_b20k39_0_ok : checkCoverWD 192 20 20 39 10 404750337 19720000 41237440214605704953768697270370952763447641628878045185 cover_s24h20_b20k39_0 = true :=
  checkCoverWD_of_pt [large_s24h20_b20k39_0_0_cB, large_s24h20_b20k39_0_1_cB, large_s24h20_b20k39_0_2_cB, large_s24h20_b20k39_0_3_cB, large_s24h20_b20k39_0_4_cB, large_s24h20_b20k39_0_5_cB, large_s24h20_b20k39_0_6_cB, large_s24h20_b20k39_0_7_cB, large_s24h20_b20k39_0_8_cB]
    (.cons large_s24h20_b20k39_0_0_ok <| .cons large_s24h20_b20k39_0_1_ok <| .cons large_s24h20_b20k39_0_2_ok <| .cons large_s24h20_b20k39_0_3_ok <| .cons large_s24h20_b20k39_0_4_ok <| .cons large_s24h20_b20k39_0_5_ok <| .cons large_s24h20_b20k39_0_6_ok <| .cons large_s24h20_b20k39_0_7_ok <| .cons large_s24h20_b20k39_0_8_ok <| .nil)
    tabc_s24h20_b20k39_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_s24h20_b20k39_ok : ForsPotential.checkCoversHD 192 20 20 39 10 404750337 19720000 41237440214605704953768697270370952763447641628878045185 [cover_s24h20_b20k39_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s24h20_b20k39_0_ok, by decide +kernel⟩

end FORS.Security.H0
