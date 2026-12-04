import FORS.Certificates.Compact.H28.B12k16.Checks0
import FORS.Certificates.Compact.H28.B12k16.Checks1
import FORS.Certificates.Compact.H28.B12k16.Data
import FORS.Certificates.Compact.H28.B12k16.Small

/-! The certificate `c28_b12k16` (`Certificates/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c28_b12k16_0_ok : checkCoverW 28 12 16 13 2039841 179200 2658455991569831745807614120560689153 cover_c28_b12k16_0 = true :=
  checkCoverW_of_pt [large_c28_b12k16_0_0_cB, large_c28_b12k16_0_1_cB, large_c28_b12k16_0_2_cB, large_c28_b12k16_0_3_cB, large_c28_b12k16_0_4_cB]
    (.cons large_c28_b12k16_0_0_ok <| .cons large_c28_b12k16_0_1_ok <| .cons large_c28_b12k16_0_2_ok <| .cons large_c28_b12k16_0_3_ok <| .cons large_c28_b12k16_0_4_ok <| .nil)
    tabc_c28_b12k16_0_ok
    (by decide +kernel)

theorem cover_c28_b12k16_1_ok : checkCoverW 28 12 16 13 2039841 179200 21267647932558653966460912964485513217 cover_c28_b12k16_1 = true :=
  checkCoverW_of_pt [large_c28_b12k16_1_0_cB]
    (.cons large_c28_b12k16_1_0_ok <| .nil)
    tabc_c28_b12k16_1_ok
    (by decide +kernel)

theorem coverh_c28_b12k16_0_ok : checkCoverH 28 12 16 13 2039841 179200 84739577754630590123170513440188944305 coverh_c28_b12k16_0 = true :=
  checkCoverH_of_pt [largeh_c28_b12k16_0_0_cB]
    (.cons largeh_c28_b12k16_0_0_ok <| .nil)
    tabch_c28_b12k16_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_c28_b12k16_ok : ForsPotential.checkCoversH 28 12 16 13 2039841 179200 2658455991569831745807614120560689153 [cover_c28_b12k16_0, cover_c28_b12k16_1] [coverh_c28_b12k16_0] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_c28_b12k16_0_ok, cover_c28_b12k16_1_ok, coverh_c28_b12k16_0_ok, by decide +kernel⟩

end FORS.Security.H0
