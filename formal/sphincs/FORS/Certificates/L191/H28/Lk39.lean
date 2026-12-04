import FORS.Certificates.L191.H28.B28k39.Checks0
import FORS.Certificates.L191.H28.B28k39.Data
import FORS.Certificates.L191.H28.B28k39.Small

/-! The certificate `s24h28_Lk39` (`Certificates/L191/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

/-! Signer-friendly at 191 bits, height 28, layered (12 + 8 + 8), 39 FORS trees of height 10, 5,368,000,000 signatures: the certificate of the signer-friendly at 191 bits, height 28, full key, 39 FORS trees of height 10, 5,368,000,000 signatures (table, small-route option, near certificate, cover tables and options), checked again only where the keygen credit `K = 1581057` enters: the cover chains. -/

theorem cover_s24h28_Lk39_0_ok : checkCoverWD 192 28 28 39 10 1581057 5368000000 22484873714674392459792465872136682296392981198267219969 cover_s24h28_b28k39_0 = true :=
  checkCoverWD_of_pt [large_s24h28_b28k39_0_0_cB, large_s24h28_b28k39_0_1_cB, large_s24h28_b28k39_0_2_cB, large_s24h28_b28k39_0_3_cB, large_s24h28_b28k39_0_4_cB, large_s24h28_b28k39_0_5_cB, large_s24h28_b28k39_0_6_cB, large_s24h28_b28k39_0_7_cB, large_s24h28_b28k39_0_8_cB, large_s24h28_b28k39_0_9_cB, large_s24h28_b28k39_0_10_cB]
    (.cons large_s24h28_b28k39_0_0_ok <| .cons large_s24h28_b28k39_0_1_ok <| .cons large_s24h28_b28k39_0_2_ok <| .cons large_s24h28_b28k39_0_3_ok <| .cons large_s24h28_b28k39_0_4_ok <| .cons large_s24h28_b28k39_0_5_ok <| .cons large_s24h28_b28k39_0_6_ok <| .cons large_s24h28_b28k39_0_7_ok <| .cons large_s24h28_b28k39_0_8_ok <| .cons large_s24h28_b28k39_0_9_ok <| .cons large_s24h28_b28k39_0_10_ok <| .nil)
    tabc_s24h28_b28k39_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_s24h28_Lk39_ok : ForsPotential.checkCoversHD 192 28 28 39 10 1581057 5368000000 22484873714674392459792465872136682296392981198267219969 [cover_s24h28_b28k39_0] [] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_s24h28_Lk39_0_ok, by decide +kernel⟩

end FORS.Security.H0
