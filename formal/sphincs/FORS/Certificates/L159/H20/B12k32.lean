import FORS.Certificates.L159.H20.B12k32.Checks0
import FORS.Certificates.L159.H20.B12k32.Data
import FORS.Certificates.L159.H20.B12k32.Small

/-! The certificate `s20h20_b12k32` (`Certificates/L159/H20.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_s20h20_b12k32_0_ok : checkCoverWD 160 20 12 32 10 1318929 96830 10470335238927226727731742836598624613319049217 cover_s20h20_b12k32_0 = true :=
  checkCoverWD_of_pt [large_s20h20_b12k32_0_0_cB, large_s20h20_b12k32_0_1_cB, large_s20h20_b12k32_0_2_cB, large_s20h20_b12k32_0_3_cB, large_s20h20_b12k32_0_4_cB, large_s20h20_b12k32_0_5_cB, large_s20h20_b12k32_0_6_cB, large_s20h20_b12k32_0_7_cB, large_s20h20_b12k32_0_8_cB]
    (.cons large_s20h20_b12k32_0_0_ok <| .cons large_s20h20_b12k32_0_1_ok <| .cons large_s20h20_b12k32_0_2_ok <| .cons large_s20h20_b12k32_0_3_ok <| .cons large_s20h20_b12k32_0_4_ok <| .cons large_s20h20_b12k32_0_5_ok <| .cons large_s20h20_b12k32_0_6_ok <| .cons large_s20h20_b12k32_0_7_ok <| .cons large_s20h20_b12k32_0_8_ok <| .nil)
    tabc_s20h20_b12k32_0_ok
    (by decide +kernel)

theorem cover_s20h20_b12k32_1_ok : checkCoverWD 160 20 12 32 10 1318929 96830 91343852333181432387730302044767688728495783937 cover_s20h20_b12k32_1 = true :=
  checkCoverWD_of_pt [large_s20h20_b12k32_1_0_cB]
    (.cons large_s20h20_b12k32_1_0_ok <| .nil)
    tabc_s20h20_b12k32_1_ok
    (by decide +kernel)

theorem coverh_s20h20_b12k32_0_ok : checkCoverHD 160 20 12 32 10 1318929 96830 363953715132987497140197967057139967847782436785 coverh_s20h20_b12k32_0 = true :=
  checkCoverHD_of_pt [largeh_s20h20_b12k32_0_0_cB]
    (.cons largeh_s20h20_b12k32_0_0_ok <| .nil)
    tabch_s20h20_b12k32_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_s20h20_b12k32_ok : ForsPotential.checkCoversHD 160 20 12 32 10 1318929 96830 10470335238927226727731742836598624613319049217 [cover_s20h20_b12k32_0, cover_s20h20_b12k32_1] [coverh_s20h20_b12k32_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s20h20_b12k32_0_ok, cover_s20h20_b12k32_1_ok, coverh_s20h20_b12k32_0_ok, by decide +kernel⟩

end FORS.Security.H0
