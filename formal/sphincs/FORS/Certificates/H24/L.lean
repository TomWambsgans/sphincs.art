import FORS.Certificates.H24.B24.Checks0
import FORS.Certificates.H24.B24.Checks1
import FORS.Certificates.H24.B24.Checks2
import FORS.Certificates.H24.B24.Data
import FORS.Certificates.H24.B24.Small

/-! The certificate `h24_L` (`Certificates/H24.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-! Height 24, layered (10 + 7 + 7), 293,000,000 signatures: the certificate of the height 24, full key, 293,000,000 signatures (table, small-route option, near certificate, cover tables and options), checked again only where the keygen credit `K = 231425` enters: the cover chains. -/

theorem cover_h24_L_0_ok : checkCoverW 24 24 24 10 231425 293000000 609453723237804761606486446491828225 cover_h24_b24_0 = true :=
  checkCoverW_of_pt [large_h24_b24_0_0_cB, large_h24_b24_0_1_cB, large_h24_b24_0_2_cB, large_h24_b24_0_3_cB, large_h24_b24_0_4_cB, large_h24_b24_0_5_cB, large_h24_b24_0_6_cB, large_h24_b24_0_7_cB, large_h24_b24_0_8_cB, large_h24_b24_0_9_cB, large_h24_b24_0_10_cB, large_h24_b24_0_11_cB]
    (.cons large_h24_b24_0_0_ok <| .cons large_h24_b24_0_1_ok <| .cons large_h24_b24_0_2_ok <| .cons large_h24_b24_0_3_ok <| .cons large_h24_b24_0_4_ok <| .cons large_h24_b24_0_5_ok <| .cons large_h24_b24_0_6_ok <| .cons large_h24_b24_0_7_ok <| .cons large_h24_b24_0_8_ok <| .cons large_h24_b24_0_9_ok <| .cons large_h24_b24_0_10_ok <| .cons large_h24_b24_0_11_ok <| .nil)
    tabc_h24_b24_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^127`. -/
theorem covers_h24_L_ok : ForsPotential.checkCoversH 24 24 24 10 231425 293000000 609453723237804761606486446491828225 [cover_h24_b24_0] [] = true := by
  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]
  exact ⟨cover_h24_L_0_ok, by decide +kernel⟩

end FORS.Security.H0
