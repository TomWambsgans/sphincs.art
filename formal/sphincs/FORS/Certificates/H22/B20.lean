import FORS.Certificates.H22.B20.Checks0
import FORS.Certificates.H22.B20.Checks1
import FORS.Certificates.H22.B20.Checks2
import FORS.Certificates.H22.B20.Data
import FORS.Certificates.H22.B20.Small

/-! The certificate `h22_b20` (`Certificates/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h22_b20_0_ok : checkCoverW 22 20 24 10 236978181 19240000 939906129562517687472972752270393345 cover_h22_b20_0 = true :=
  checkCoverW_of_pt [large_h22_b20_0_0_cB, large_h22_b20_0_1_cB, large_h22_b20_0_2_cB, large_h22_b20_0_3_cB, large_h22_b20_0_4_cB, large_h22_b20_0_5_cB, large_h22_b20_0_6_cB, large_h22_b20_0_7_cB]
    (.cons large_h22_b20_0_0_ok <| .cons large_h22_b20_0_1_ok <| .cons large_h22_b20_0_2_ok <| .cons large_h22_b20_0_3_ok <| .cons large_h22_b20_0_4_ok <| .cons large_h22_b20_0_5_ok <| .cons large_h22_b20_0_6_ok <| .cons large_h22_b20_0_7_ok <| .nil)
    tabc_h22_b20_0_ok
    (by decide +kernel)

theorem cover_h22_b20_1_ok : checkCoverW 22 20 24 10 236978181 19240000 21267647932558653966460912964485513217 cover_h22_b20_1 = true :=
  checkCoverW_of_pt [large_h22_b20_1_0_cB]
    (.cons large_h22_b20_1_0_ok <| .nil)
    tabc_h22_b20_1_ok
    (by decide +kernel)

theorem coverh_h22_b20_0_ok : checkCoverH 22 20 24 10 236978181 19240000 84739577754630590123170513440188944305 coverh_h22_b20_0 = true :=
  checkCoverH_of_pt [largeh_h22_b20_0_0_cB]
    (.cons largeh_h22_b20_0_0_ok <| .nil)
    tabch_h22_b20_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h22_b20_ok : ForsPotential.checkCoversH 22 20 24 10 236978181 19240000 939906129562517687472972752270393345 [cover_h22_b20_0, cover_h22_b20_1] [coverh_h22_b20_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h22_b20_0_ok, cover_h22_b20_1_ok, coverh_h22_b20_0_ok, by decide +kernel⟩

end FORS.Security.H0
