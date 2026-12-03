import FORS.Certificates.H22.B14.Checks0
import FORS.Certificates.H22.B14.Checks1
import FORS.Certificates.H22.B14.Checks2
import FORS.Certificates.H22.B14.Data
import FORS.Certificates.H22.B14.Small

/-! The certificate `h22_b14` (`Certificates/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h22_b14_0_ok : checkCoverW 22 14 24 10 3702801 356000 1879812259125035374945945504540786689 cover_h22_b14_0 = true :=
  checkCoverW_of_pt [large_h22_b14_0_0_cB, large_h22_b14_0_1_cB, large_h22_b14_0_2_cB, large_h22_b14_0_3_cB, large_h22_b14_0_4_cB, large_h22_b14_0_5_cB, large_h22_b14_0_6_cB, large_h22_b14_0_7_cB, large_h22_b14_0_8_cB, large_h22_b14_0_9_cB]
    (.cons large_h22_b14_0_0_ok <| .cons large_h22_b14_0_1_ok <| .cons large_h22_b14_0_2_ok <| .cons large_h22_b14_0_3_ok <| .cons large_h22_b14_0_4_ok <| .cons large_h22_b14_0_5_ok <| .cons large_h22_b14_0_6_ok <| .cons large_h22_b14_0_7_ok <| .cons large_h22_b14_0_8_ok <| .cons large_h22_b14_0_9_ok <| .nil)
    tabc_h22_b14_0_ok
    (by decide +kernel)

theorem cover_h22_b14_1_ok : checkCoverW 22 14 24 10 3702801 356000 21267647932558653966460912964485513217 cover_h22_b14_1 = true :=
  checkCoverW_of_pt [large_h22_b14_1_0_cB]
    (.cons large_h22_b14_1_0_ok <| .nil)
    tabc_h22_b14_1_ok
    (by decide +kernel)

theorem coverh_h22_b14_0_ok : checkCoverH 22 14 24 10 3702801 356000 84739577754630590123170513440188944305 coverh_h22_b14_0 = true :=
  checkCoverH_of_pt [largeh_h22_b14_0_0_cB]
    (.cons largeh_h22_b14_0_0_ok <| .nil)
    tabch_h22_b14_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h22_b14_ok : ForsPotential.checkCoversH 22 14 24 10 3702801 356000 1879812259125035374945945504540786689 [cover_h22_b14_0, cover_h22_b14_1] [coverh_h22_b14_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h22_b14_0_ok, cover_h22_b14_1_ok, coverh_h22_b14_0_ok, by decide +kernel⟩

end FORS.Security.H0
