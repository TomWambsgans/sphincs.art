import FORS.Certificates.L191.Compact.H22.B20k23.Checks0
import FORS.Certificates.L191.Compact.H22.B20k23.Checks1
import FORS.Certificates.L191.Compact.H22.B20k23.Checks2
import FORS.Certificates.L191.Compact.H22.B20k23.Data
import FORS.Certificates.L191.Compact.H22.B20k23.Small

/-! The certificate `c24h22_b20k23` (`Certificates/L191/Compact/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c24h22_b20k23_0_ok : checkCoverWD 192 22 20 23 12 807403525 5988000 14579636807261266021965879453618465439741852322004729857 cover_c24h22_b20k23_0 = true :=
  checkCoverWD_of_pt [large_c24h22_b20k23_0_0_cB, large_c24h22_b20k23_0_1_cB, large_c24h22_b20k23_0_2_cB, large_c24h22_b20k23_0_3_cB, large_c24h22_b20k23_0_4_cB, large_c24h22_b20k23_0_5_cB, large_c24h22_b20k23_0_6_cB, large_c24h22_b20k23_0_7_cB, large_c24h22_b20k23_0_8_cB, large_c24h22_b20k23_0_9_cB]
    (.cons large_c24h22_b20k23_0_0_ok <| .cons large_c24h22_b20k23_0_1_ok <| .cons large_c24h22_b20k23_0_2_ok <| .cons large_c24h22_b20k23_0_3_ok <| .cons large_c24h22_b20k23_0_4_ok <| .cons large_c24h22_b20k23_0_5_ok <| .cons large_c24h22_b20k23_0_6_ok <| .cons large_c24h22_b20k23_0_7_ok <| .cons large_c24h22_b20k23_0_8_ok <| .cons large_c24h22_b20k23_0_9_ok <| .nil)
    tabc_c24h22_b20k23_0_ok
    (by decide +kernel)

theorem cover_c24h22_b20k23_1_ok : checkCoverWD 192 22 20 23 12 807403525 5988000 392318858461667547739736838950479151006397215279002157057 cover_c24h22_b20k23_1 = true :=
  checkCoverWD_of_pt [large_c24h22_b20k23_1_0_cB]
    (.cons large_c24h22_b20k23_1_0_ok <| .nil)
    tabc_c24h22_b20k23_1_ok
    (by decide +kernel)

theorem coverh_c24h22_b20k23_0_ok : checkCoverHD 192 22 20 23 12 807403525 5988000 1563169303753881590994043795476101525200717072111804370865 coverh_c24h22_b20k23_0 = true :=
  checkCoverHD_of_pt [largeh_c24h22_b20k23_0_0_cB]
    (.cons largeh_c24h22_b20k23_0_0_ok <| .nil)
    tabch_c24h22_b20k23_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_c24h22_b20k23_ok : ForsPotential.checkCoversHD 192 22 20 23 12 807403525 5988000 14579636807261266021965879453618465439741852322004729857 [cover_c24h22_b20k23_0, cover_c24h22_b20k23_1] [coverh_c24h22_b20k23_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c24h22_b20k23_0_ok, cover_c24h22_b20k23_1_ok, coverh_c24h22_b20k23_0_ok, by decide +kernel⟩

end FORS.Security.H0
