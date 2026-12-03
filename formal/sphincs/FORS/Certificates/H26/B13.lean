import FORS.Certificates.H26.B13.Checks0
import FORS.Certificates.H26.B13.Checks1
import FORS.Certificates.H26.B13.Data
import FORS.Certificates.H26.B13.Small

/-! The certificate `h26_b13` (`Certificates/H26.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h26_b13_0_ok : checkCoverW 26 13 24 10 1851419 215400 2049949804534797888604160119780933633 cover_h26_b13_0 = true :=
  checkCoverW_of_pt [large_h26_b13_0_0_cB, large_h26_b13_0_1_cB, large_h26_b13_0_2_cB, large_h26_b13_0_3_cB, large_h26_b13_0_4_cB, large_h26_b13_0_5_cB]
    (.cons large_h26_b13_0_0_ok <| .cons large_h26_b13_0_1_ok <| .cons large_h26_b13_0_2_ok <| .cons large_h26_b13_0_3_ok <| .cons large_h26_b13_0_4_ok <| .cons large_h26_b13_0_5_ok <| .nil)
    tabc_h26_b13_0_ok
    (by decide +kernel)

theorem cover_h26_b13_1_ok : checkCoverW 26 13 24 10 1851419 215400 21267647932558653966460912964485513217 cover_h26_b13_1 = true :=
  checkCoverW_of_pt [large_h26_b13_1_0_cB]
    (.cons large_h26_b13_1_0_ok <| .nil)
    tabc_h26_b13_1_ok
    (by decide +kernel)

theorem coverh_h26_b13_0_ok : checkCoverH 26 13 24 10 1851419 215400 84739577754630590123170513440188944305 coverh_h26_b13_0 = true :=
  checkCoverH_of_pt [largeh_h26_b13_0_0_cB]
    (.cons largeh_h26_b13_0_0_ok <| .nil)
    tabch_h26_b13_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h26_b13_ok : ForsPotential.checkCoversH 26 13 24 10 1851419 215400 2049949804534797888604160119780933633 [cover_h26_b13_0, cover_h26_b13_1] [coverh_h26_b13_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h26_b13_0_ok, cover_h26_b13_1_ok, coverh_h26_b13_0_ok, by decide +kernel⟩

end FORS.Security.H0
