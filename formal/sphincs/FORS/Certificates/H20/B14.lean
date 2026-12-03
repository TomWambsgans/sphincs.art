import FORS.Certificates.H20.B14.Checks0
import FORS.Certificates.H20.B14.Checks1
import FORS.Certificates.H20.B14.Data
import FORS.Certificates.H20.B14.Small

/-! The certificate `h20_b14` (`Certificates/H20.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h20_b14_0_ok : checkCoverW 20 14 24 10 3702797 327400 2049949804534797888604160119780933633 cover_h20_b14_0 = true :=
  checkCoverW_of_pt [large_h20_b14_0_0_cB, large_h20_b14_0_1_cB, large_h20_b14_0_2_cB, large_h20_b14_0_3_cB, large_h20_b14_0_4_cB, large_h20_b14_0_5_cB]
    (.cons large_h20_b14_0_0_ok <| .cons large_h20_b14_0_1_ok <| .cons large_h20_b14_0_2_ok <| .cons large_h20_b14_0_3_ok <| .cons large_h20_b14_0_4_ok <| .cons large_h20_b14_0_5_ok <| .nil)
    tabc_h20_b14_0_ok
    (by decide +kernel)

theorem cover_h20_b14_1_ok : checkCoverW 20 14 24 10 3702797 327400 21267647932558653966460912964485513217 cover_h20_b14_1 = true :=
  checkCoverW_of_pt [large_h20_b14_1_0_cB]
    (.cons large_h20_b14_1_0_ok <| .nil)
    tabc_h20_b14_1_ok
    (by decide +kernel)

theorem coverh_h20_b14_0_ok : checkCoverH 20 14 24 10 3702797 327400 84739577754630590123170513440188944305 coverh_h20_b14_0 = true :=
  checkCoverH_of_pt [largeh_h20_b14_0_0_cB]
    (.cons largeh_h20_b14_0_0_ok <| .nil)
    tabch_h20_b14_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h20_b14_ok : ForsPotential.checkCoversH 20 14 24 10 3702797 327400 2049949804534797888604160119780933633 [cover_h20_b14_0, cover_h20_b14_1] [coverh_h20_b14_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h20_b14_0_ok, cover_h20_b14_1_ok, coverh_h20_b14_0_ok, by decide +kernel⟩

end FORS.Security.H0
