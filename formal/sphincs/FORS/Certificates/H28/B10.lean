import FORS.Certificates.H28.B10.Checks0
import FORS.Certificates.H28.B10.Data
import FORS.Certificates.H28.B10.Small

/-! The certificate `h28_b10` (`Certificates/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_h28_b10_0_ok : checkCoverW 28 10 24 10 231461 31600 2437814892951219046425945785967312897 cover_h28_b10_0 = true :=
  checkCoverW_of_pt [large_h28_b10_0_0_cB, large_h28_b10_0_1_cB, large_h28_b10_0_2_cB, large_h28_b10_0_3_cB, large_h28_b10_0_4_cB, large_h28_b10_0_5_cB, large_h28_b10_0_6_cB, large_h28_b10_0_7_cB, large_h28_b10_0_8_cB]
    (.cons large_h28_b10_0_0_ok <| .cons large_h28_b10_0_1_ok <| .cons large_h28_b10_0_2_ok <| .cons large_h28_b10_0_3_ok <| .cons large_h28_b10_0_4_ok <| .cons large_h28_b10_0_5_ok <| .cons large_h28_b10_0_6_ok <| .cons large_h28_b10_0_7_ok <| .cons large_h28_b10_0_8_ok <| .nil)
    tabc_h28_b10_0_ok
    (by decide +kernel)

theorem cover_h28_b10_1_ok : checkCoverW 28 10 24 10 231461 31600 21267647932558653966460912964485513217 cover_h28_b10_1 = true :=
  checkCoverW_of_pt [large_h28_b10_1_0_cB]
    (.cons large_h28_b10_1_0_ok <| .nil)
    tabc_h28_b10_1_ok
    (by decide +kernel)

theorem coverh_h28_b10_0_ok : checkCoverH 28 10 24 10 231461 31600 84739577754630590123170513440188944305 coverh_h28_b10_0 = true :=
  checkCoverH_of_pt [largeh_h28_b10_0_0_cB]
    (.cons largeh_h28_b10_0_0_ok <| .nil)
    tabch_h28_b10_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h28_b10_ok : ForsPotential.checkCoversH 28 10 24 10 231461 31600 2437814892951219046425945785967312897 [cover_h28_b10_0, cover_h28_b10_1] [coverh_h28_b10_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h28_b10_0_ok, cover_h28_b10_1_ok, coverh_h28_b10_0_ok, by decide +kernel⟩

end FORS.Security.H0
