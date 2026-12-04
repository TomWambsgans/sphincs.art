import FORS.Certificates.L159.Compact.H22.B20k19.Checks0
import FORS.Certificates.L159.Compact.H22.B20k19.Checks1
import FORS.Certificates.L159.Compact.H22.B20k19.Checks2
import FORS.Certificates.L159.Compact.H22.B20k19.Data
import FORS.Certificates.L159.Compact.H22.B20k19.Small

/-! The certificate `c20h22_b20k19` (`Certificates/L159/Compact/H22.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c20h22_b20k19_0_ok : checkCoverWD 160 22 20 19 12 673185797 6883000 1308791904865903340966467854574828076664881153 cover_c20h22_b20k19_0 = true :=
  checkCoverWD_of_pt [large_c20h22_b20k19_0_0_cB, large_c20h22_b20k19_0_1_cB, large_c20h22_b20k19_0_2_cB, large_c20h22_b20k19_0_3_cB, large_c20h22_b20k19_0_4_cB, large_c20h22_b20k19_0_5_cB, large_c20h22_b20k19_0_6_cB, large_c20h22_b20k19_0_7_cB, large_c20h22_b20k19_0_8_cB, large_c20h22_b20k19_0_9_cB]
    (.cons large_c20h22_b20k19_0_0_ok <| .cons large_c20h22_b20k19_0_1_ok <| .cons large_c20h22_b20k19_0_2_ok <| .cons large_c20h22_b20k19_0_3_ok <| .cons large_c20h22_b20k19_0_4_ok <| .cons large_c20h22_b20k19_0_5_ok <| .cons large_c20h22_b20k19_0_6_ok <| .cons large_c20h22_b20k19_0_7_ok <| .cons large_c20h22_b20k19_0_8_ok <| .cons large_c20h22_b20k19_0_9_ok <| .nil)
    tabc_c20h22_b20k19_0_ok
    (by decide +kernel)

theorem cover_c20h22_b20k19_1_ok : checkCoverWD 160 22 20 19 12 673185797 6883000 91343852333181432387730302044767688728495783937 cover_c20h22_b20k19_1 = true :=
  checkCoverWD_of_pt [large_c20h22_b20k19_1_0_cB]
    (.cons large_c20h22_b20k19_1_0_ok <| .nil)
    tabc_c20h22_b20k19_1_ok
    (by decide +kernel)

theorem coverh_c20h22_b20k19_0_ok : checkCoverHD 160 22 20 19 12 673185797 6883000 363953715132987497140197967057139967847782436785 coverh_c20h22_b20k19_0 = true :=
  checkCoverHD_of_pt [largeh_c20h22_b20k19_0_0_cB]
    (.cons largeh_c20h22_b20k19_0_0_ok <| .nil)
    tabch_c20h22_b20k19_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_c20h22_b20k19_ok : ForsPotential.checkCoversHD 160 22 20 19 12 673185797 6883000 1308791904865903340966467854574828076664881153 [cover_c20h22_b20k19_0, cover_c20h22_b20k19_1] [coverh_c20h22_b20k19_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c20h22_b20k19_0_ok, cover_c20h22_b20k19_1_ok, coverh_c20h22_b20k19_0_ok, by decide +kernel⟩

end FORS.Security.H0
