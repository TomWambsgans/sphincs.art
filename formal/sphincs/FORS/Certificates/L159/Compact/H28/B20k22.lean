import FORS.Certificates.L159.Compact.H28.B20k22.Checks0
import FORS.Certificates.L159.Compact.H28.B20k22.Checks1
import FORS.Certificates.L159.Compact.H28.B20k22.Checks2
import FORS.Certificates.L159.Compact.H28.B20k22.Checks3
import FORS.Certificates.L159.Compact.H28.B20k22.Data
import FORS.Certificates.L159.Compact.H28.B20k22.Small

/-! The certificate `c20h28_b20k22` (`Certificates/L159/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c20h28_b20k22_0_ok : checkCoverWD 160 28 20 22 12 673185809 27270000 1100558421114818678190589850500819079223312385 cover_c20h28_b20k22_0 = true :=
  checkCoverWD_of_pt [large_c20h28_b20k22_0_0_cB, large_c20h28_b20k22_0_1_cB, large_c20h28_b20k22_0_2_cB, large_c20h28_b20k22_0_3_cB, large_c20h28_b20k22_0_4_cB, large_c20h28_b20k22_0_5_cB, large_c20h28_b20k22_0_6_cB, large_c20h28_b20k22_0_7_cB, large_c20h28_b20k22_0_8_cB, large_c20h28_b20k22_0_9_cB]
    (.cons large_c20h28_b20k22_0_0_ok <| .cons large_c20h28_b20k22_0_1_ok <| .cons large_c20h28_b20k22_0_2_ok <| .cons large_c20h28_b20k22_0_3_ok <| .cons large_c20h28_b20k22_0_4_ok <| .cons large_c20h28_b20k22_0_5_ok <| .cons large_c20h28_b20k22_0_6_ok <| .cons large_c20h28_b20k22_0_7_ok <| .cons large_c20h28_b20k22_0_8_ok <| .cons large_c20h28_b20k22_0_9_ok <| .nil)
    tabc_c20h28_b20k22_0_ok
    (by decide +kernel)

theorem cover_c20h28_b20k22_1_ok : checkCoverWD 160 28 20 22 12 673185809 27270000 91343852333181432387730302044767688728495783937 cover_c20h28_b20k22_1 = true :=
  checkCoverWD_of_pt [large_c20h28_b20k22_1_0_cB]
    (.cons large_c20h28_b20k22_1_0_ok <| .nil)
    tabc_c20h28_b20k22_1_ok
    (by decide +kernel)

theorem coverh_c20h28_b20k22_0_ok : checkCoverHD 160 28 20 22 12 673185809 27270000 363953715132987497140197967057139967847782436785 coverh_c20h28_b20k22_0 = true :=
  checkCoverHD_of_pt [largeh_c20h28_b20k22_0_0_cB, largeh_c20h28_b20k22_0_1_cB]
    (.cons largeh_c20h28_b20k22_0_0_ok <| .cons largeh_c20h28_b20k22_0_1_ok <| .nil)
    tabch_c20h28_b20k22_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_c20h28_b20k22_ok : ForsPotential.checkCoversHD 160 28 20 22 12 673185809 27270000 1100558421114818678190589850500819079223312385 [cover_c20h28_b20k22_0, cover_c20h28_b20k22_1] [coverh_c20h28_b20k22_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c20h28_b20k22_0_ok, cover_c20h28_b20k22_1_ok, coverh_c20h28_b20k22_0_ok, by decide +kernel⟩

end FORS.Security.H0
