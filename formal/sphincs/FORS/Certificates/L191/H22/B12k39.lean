import FORS.Certificates.L191.H22.B12k39.Checks0
import FORS.Certificates.L191.H22.B12k39.Data
import FORS.Certificates.L191.H22.B12k39.Small

/-! The certificate `s24h22_b12k39` (`Certificates/L191/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s24h22_b12k39_0_ok : checkCoverWD 192 22 12 39 10 1581077 96460 41237440214605704953768697270370952763447641628878045185 cover_s24h22_b12k39_0 = true :=
  checkCoverWD_of_pt [large_s24h22_b12k39_0_0_cB, large_s24h22_b12k39_0_1_cB, large_s24h22_b12k39_0_2_cB, large_s24h22_b12k39_0_3_cB, large_s24h22_b12k39_0_4_cB, large_s24h22_b12k39_0_5_cB, large_s24h22_b12k39_0_6_cB, large_s24h22_b12k39_0_7_cB, large_s24h22_b12k39_0_8_cB, large_s24h22_b12k39_0_9_cB]
    (.cons large_s24h22_b12k39_0_0_ok <| .cons large_s24h22_b12k39_0_1_ok <| .cons large_s24h22_b12k39_0_2_ok <| .cons large_s24h22_b12k39_0_3_ok <| .cons large_s24h22_b12k39_0_4_ok <| .cons large_s24h22_b12k39_0_5_ok <| .cons large_s24h22_b12k39_0_6_ok <| .cons large_s24h22_b12k39_0_7_ok <| .cons large_s24h22_b12k39_0_8_ok <| .cons large_s24h22_b12k39_0_9_ok <| .nil)
    tabc_s24h22_b12k39_0_ok
    (by decide +kernel)

theorem cover_s24h22_b12k39_1_ok : checkCoverWD 192 22 12 39 10 1581077 96460 392318858461667547739736838950479151006397215279002157057 cover_s24h22_b12k39_1 = true :=
  checkCoverWD_of_pt [large_s24h22_b12k39_1_0_cB]
    (.cons large_s24h22_b12k39_1_0_ok <| .nil)
    tabc_s24h22_b12k39_1_ok
    (by decide +kernel)

theorem coverh_s24h22_b12k39_0_ok : checkCoverHD 192 22 12 39 10 1581077 96460 1563169303753881590994043795476101525200717072111804370865 coverh_s24h22_b12k39_0 = true :=
  checkCoverHD_of_pt [largeh_s24h22_b12k39_0_0_cB]
    (.cons largeh_s24h22_b12k39_0_0_ok <| .nil)
    tabch_s24h22_b12k39_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_s24h22_b12k39_ok : ForsPotential.checkCoversHD 192 22 12 39 10 1581077 96460 41237440214605704953768697270370952763447641628878045185 [cover_s24h22_b12k39_0, cover_s24h22_b12k39_1] [coverh_s24h22_b12k39_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s24h22_b12k39_0_ok, cover_s24h22_b12k39_1_ok, coverh_s24h22_b12k39_0_ok, by decide +kernel⟩

end FORS.Security.H0
