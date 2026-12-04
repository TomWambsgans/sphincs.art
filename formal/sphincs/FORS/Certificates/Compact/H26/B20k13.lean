import FORS.Certificates.Compact.H26.B20k13.Checks0
import FORS.Certificates.Compact.H26.B20k13.Checks1
import FORS.Certificates.Compact.H26.B20k13.Checks2
import FORS.Certificates.Compact.H26.B20k13.Checks3
import FORS.Certificates.Compact.H26.B20k13.Checks4
import FORS.Certificates.Compact.H26.B20k13.Data
import FORS.Certificates.Compact.H26.B20k13.Small

/-! The certificate `c26_b20k13` (`Certificates/Compact/H26.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c26_b20k13_0_ok : checkCoverW 26 20 13 13 522190861 8626000 58744133097657355467060797016899585 cover_c26_b20k13_0 = true :=
  checkCoverW_of_pt [large_c26_b20k13_0_0_cB, large_c26_b20k13_0_1_cB, large_c26_b20k13_0_2_cB, large_c26_b20k13_0_3_cB, large_c26_b20k13_0_4_cB, large_c26_b20k13_0_5_cB, large_c26_b20k13_0_6_cB]
    (.cons large_c26_b20k13_0_0_ok <| .cons large_c26_b20k13_0_1_ok <| .cons large_c26_b20k13_0_2_ok <| .cons large_c26_b20k13_0_3_ok <| .cons large_c26_b20k13_0_4_ok <| .cons large_c26_b20k13_0_5_ok <| .cons large_c26_b20k13_0_6_ok <| .nil)
    tabc_c26_b20k13_0_ok
    (by decide +kernel)

theorem cover_c26_b20k13_1_ok : checkCoverW 26 20 13 13 522190861 8626000 21267647932558653966460912964485513217 cover_c26_b20k13_1 = true :=
  checkCoverW_of_pt [large_c26_b20k13_1_0_cB, large_c26_b20k13_1_1_cB]
    (.cons large_c26_b20k13_1_0_ok <| .cons large_c26_b20k13_1_1_ok <| .nil)
    tabc_c26_b20k13_1_ok
    (by decide +kernel)

theorem coverh_c26_b20k13_0_ok : checkCoverH 26 20 13 13 522190861 8626000 84739577754630590123170513440188944305 coverh_c26_b20k13_0 = true :=
  checkCoverH_of_pt [largeh_c26_b20k13_0_0_cB, largeh_c26_b20k13_0_1_cB, largeh_c26_b20k13_0_2_cB, largeh_c26_b20k13_0_3_cB, largeh_c26_b20k13_0_4_cB, largeh_c26_b20k13_0_5_cB, largeh_c26_b20k13_0_6_cB, largeh_c26_b20k13_0_7_cB, largeh_c26_b20k13_0_8_cB]
    (.cons largeh_c26_b20k13_0_0_ok <| .cons largeh_c26_b20k13_0_1_ok <| .cons largeh_c26_b20k13_0_2_ok <| .cons largeh_c26_b20k13_0_3_ok <| .cons largeh_c26_b20k13_0_4_ok <| .cons largeh_c26_b20k13_0_5_ok <| .cons largeh_c26_b20k13_0_6_ok <| .cons largeh_c26_b20k13_0_7_ok <| .cons largeh_c26_b20k13_0_8_ok <| .nil)
    tabch_c26_b20k13_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_c26_b20k13_ok : ForsPotential.checkCoversH 26 20 13 13 522190861 8626000 58744133097657355467060797016899585 [cover_c26_b20k13_0, cover_c26_b20k13_1] [coverh_c26_b20k13_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_c26_b20k13_0_ok, cover_c26_b20k13_1_ok, coverh_c26_b20k13_0_ok, by decide +kernel⟩

end FORS.Security.H0
