import FORS.Certificates.L159.H28.B28k32.Checks0
import FORS.Certificates.L159.H28.B28k32.Data
import FORS.Certificates.L159.H28.B28k32.Small

/-! The certificate `s20h28_Lk32` (`Certificates/L159/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-! Signer-friendly at 159 bits, height 28, layered (12 + 8 + 8), 32 FORS trees of height 10, 5,696,000,000 signatures: the certificate of the signer-friendly at 159 bits, height 28, full key, 32 FORS trees of height 10, 5,696,000,000 signatures (table, small-route option, near certificate, cover tables and options), checked again only where the keygen credit `K = 1318913` enters: the cover chains. -/

theorem cover_s20h28_Lk32_0_ok : checkCoverWD 160 28 28 32 10 1318913 5696000000 2854495385411919762116571938898990272765493249 cover_s20h28_b28k32_0 = true :=
  checkCoverWD_of_pt [large_s20h28_b28k32_0_0_cB, large_s20h28_b28k32_0_1_cB, large_s20h28_b28k32_0_2_cB, large_s20h28_b28k32_0_3_cB, large_s20h28_b28k32_0_4_cB, large_s20h28_b28k32_0_5_cB, large_s20h28_b28k32_0_6_cB, large_s20h28_b28k32_0_7_cB, large_s20h28_b28k32_0_8_cB, large_s20h28_b28k32_0_9_cB, large_s20h28_b28k32_0_10_cB]
    (.cons large_s20h28_b28k32_0_0_ok <| .cons large_s20h28_b28k32_0_1_ok <| .cons large_s20h28_b28k32_0_2_ok <| .cons large_s20h28_b28k32_0_3_ok <| .cons large_s20h28_b28k32_0_4_ok <| .cons large_s20h28_b28k32_0_5_ok <| .cons large_s20h28_b28k32_0_6_ok <| .cons large_s20h28_b28k32_0_7_ok <| .cons large_s20h28_b28k32_0_8_ok <| .cons large_s20h28_b28k32_0_9_ok <| .cons large_s20h28_b28k32_0_10_ok <| .nil)
    tabc_s20h28_b28k32_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^159`. -/
theorem covers_s20h28_Lk32_ok : ForsPotential.checkCoversHD 160 28 28 32 10 1318913 5696000000 2854495385411919762116571938898990272765493249 [cover_s20h28_b28k32_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s20h28_Lk32_0_ok, by decide +kernel⟩

end FORS.Security.H0
