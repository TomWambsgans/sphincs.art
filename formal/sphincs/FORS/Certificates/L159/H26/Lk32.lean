import FORS.Certificates.L159.H26.B26k32.Checks0
import FORS.Certificates.L159.H26.B26k32.Data
import FORS.Certificates.L159.H26.B26k32.Small

/-! The certificate `s20h26_Lk32` (`Certificates/L159/H26.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-! Signer-friendly at 159 bits, height 26, layered (10 + 8 + 8), 32 FORS trees of height 10, 1,397,000,000 signatures: the certificate of the signer-friendly at 159 bits, height 26, full key, 32 FORS trees of height 10, 1,397,000,000 signatures (table, small-route option, near certificate, cover tables and options), checked again only where the keygen credit `K = 329729` enters: the cover chains. -/

theorem cover_s20h26_Lk32_0_ok : checkCoverWD 160 26 26 32 10 329729 1397000000 3701822524370956145399260742727149346531311617 cover_s20h26_b26k32_0 = true :=
  checkCoverWD_of_pt [large_s20h26_b26k32_0_0_cB, large_s20h26_b26k32_0_1_cB, large_s20h26_b26k32_0_2_cB, large_s20h26_b26k32_0_3_cB, large_s20h26_b26k32_0_4_cB, large_s20h26_b26k32_0_5_cB, large_s20h26_b26k32_0_6_cB, large_s20h26_b26k32_0_7_cB]
    (.cons large_s20h26_b26k32_0_0_ok <| .cons large_s20h26_b26k32_0_1_ok <| .cons large_s20h26_b26k32_0_2_ok <| .cons large_s20h26_b26k32_0_3_ok <| .cons large_s20h26_b26k32_0_4_ok <| .cons large_s20h26_b26k32_0_5_ok <| .cons large_s20h26_b26k32_0_6_ok <| .cons large_s20h26_b26k32_0_7_ok <| .nil)
    tabc_s20h26_b26k32_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_s20h26_Lk32_ok : ForsPotential.checkCoversHD 160 26 26 32 10 329729 1397000000 3701822524370956145399260742727149346531311617 [cover_s20h26_b26k32_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s20h26_Lk32_0_ok, by decide +kernel⟩

end FORS.Security.H0
