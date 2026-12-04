import FORS.Certificates.L191.Compact.H28.B12k27.Checks0
import FORS.Certificates.L191.Compact.H28.B12k27.Checks1
import FORS.Certificates.L191.Compact.H28.B12k27.Data
import FORS.Certificates.L191.Compact.H28.B12k27.Small

/-! The certificate `c24h28_b12k27` (`Certificates/L191/Compact/H28.lean`): the checks of its covers. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false

theorem cover_c24h28_b12k27_0_ok : checkCoverWD 192 28 12 27 12 3153953 122000 53478343602856902977467287507340649286798813359094366209 cover_c24h28_b12k27_0 = true :=
  checkCoverWD_of_pt [large_c24h28_b12k27_0_0_cB, large_c24h28_b12k27_0_1_cB, large_c24h28_b12k27_0_2_cB, large_c24h28_b12k27_0_3_cB, large_c24h28_b12k27_0_4_cB, large_c24h28_b12k27_0_5_cB]
    (.cons large_c24h28_b12k27_0_0_ok <| .cons large_c24h28_b12k27_0_1_ok <| .cons large_c24h28_b12k27_0_2_ok <| .cons large_c24h28_b12k27_0_3_ok <| .cons large_c24h28_b12k27_0_4_ok <| .cons large_c24h28_b12k27_0_5_ok <| .nil)
    tabc_c24h28_b12k27_0_ok
    (by decide +kernel)

theorem cover_c24h28_b12k27_1_ok : checkCoverWD 192 28 12 27 12 3153953 122000 392318858461667547739736838950479151006397215279002157057 cover_c24h28_b12k27_1 = true :=
  checkCoverWD_of_pt [large_c24h28_b12k27_1_0_cB]
    (.cons large_c24h28_b12k27_1_0_ok <| .nil)
    tabc_c24h28_b12k27_1_ok
    (by decide +kernel)

theorem coverh_c24h28_b12k27_0_ok : checkCoverHD 192 28 12 27 12 3153953 122000 1563169303753881590994043795476101525200717072111804370865 coverh_c24h28_b12k27_0 = true :=
  checkCoverHD_of_pt [largeh_c24h28_b12k27_0_0_cB]
    (.cons largeh_c24h28_b12k27_0_0_ok <| .nil)
    tabch_c24h28_b12k27_0_ok
    (by decide +kernel)

/-- The covers reach every budget below `2^191`. -/
theorem covers_c24h28_b12k27_ok : ForsPotential.checkCoversHD 192 28 12 27 12 3153953 122000 53478343602856902977467287507340649286798813359094366209 [cover_c24h28_b12k27_0, cover_c24h28_b12k27_1] [coverh_c24h28_b12k27_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨cover_c24h28_b12k27_0_ok, cover_c24h28_b12k27_1_ok, coverh_c24h28_b12k27_0_ok, by decide +kernel⟩

end FORS.Security.H0
