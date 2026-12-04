import FORS.Certificates.L191.H28.B20k39.Checks0
import FORS.Certificates.L191.H28.B20k39.Data
import FORS.Certificates.L191.H28.B20k39.Small

/-! The certificate `s24h28_b20k39` (`Certificates/L191/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s24h28_b20k39_0_ok : checkCoverWD 192 28 20 39 10 404750353 24630000 34676415650701310294938232527618812969016150756381687809 cover_s24h28_b20k39_0 = true :=
  checkCoverWD_of_pt [large_s24h28_b20k39_0_0_cB, large_s24h28_b20k39_0_1_cB, large_s24h28_b20k39_0_2_cB, large_s24h28_b20k39_0_3_cB, large_s24h28_b20k39_0_4_cB, large_s24h28_b20k39_0_5_cB, large_s24h28_b20k39_0_6_cB, large_s24h28_b20k39_0_7_cB, large_s24h28_b20k39_0_8_cB]
    (.cons large_s24h28_b20k39_0_0_ok <| .cons large_s24h28_b20k39_0_1_ok <| .cons large_s24h28_b20k39_0_2_ok <| .cons large_s24h28_b20k39_0_3_ok <| .cons large_s24h28_b20k39_0_4_ok <| .cons large_s24h28_b20k39_0_5_ok <| .cons large_s24h28_b20k39_0_6_ok <| .cons large_s24h28_b20k39_0_7_ok <| .cons large_s24h28_b20k39_0_8_ok <| .nil)
    tabc_s24h28_b20k39_0_ok
    (by decide +kernel)

theorem cover_s24h28_b20k39_1_ok : checkCoverWD 192 28 20 39 10 404750353 24630000 392318858461667547739736838950479151006397215279002157057 cover_s24h28_b20k39_1 = true :=
  checkCoverWD_of_pt [large_s24h28_b20k39_1_0_cB]
    (.cons large_s24h28_b20k39_1_0_ok <| .nil)
    tabc_s24h28_b20k39_1_ok
    (by decide +kernel)

theorem coverh_s24h28_b20k39_0_ok : checkCoverHD 192 28 20 39 10 404750353 24630000 1563169303753881590994043795476101525200717072111804370865 coverh_s24h28_b20k39_0 = true :=
  checkCoverHD_of_pt [largeh_s24h28_b20k39_0_0_cB]
    (.cons largeh_s24h28_b20k39_0_0_ok <| .nil)
    tabch_s24h28_b20k39_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_s24h28_b20k39_ok : ForsPotential.checkCoversHD 192 28 20 39 10 404750353 24630000 34676415650701310294938232527618812969016150756381687809 [cover_s24h28_b20k39_0, cover_s24h28_b20k39_1] [coverh_s24h28_b20k39_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s24h28_b20k39_0_ok, cover_s24h28_b20k39_1_ok, coverh_s24h28_b20k39_0_ok, by decide +kernel⟩

end FORS.Security.H0
