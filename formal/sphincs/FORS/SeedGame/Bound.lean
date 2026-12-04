import FORS.SeedGame.Transfer
import FORS.SeedGame.Wald

/-!
# Proof of seed: the bound

`seedAdvantage_le`: the advantage against the seed is at most `(h + c + 3) q / 2^256`, where
`h ≤ 28` is the height of the top layer and `c = 2^w ≤ 16` the length of a WOTS+C chain, hence
`seedSecure_250`. The two terms:

* `2 q / 2^256` for a query on the hidden seed or on `SK.prf` (`seedAdvantage_le_seedFree`);
* `q · 2^-D · (h + c + 1) 2^-D` for any other seed: a run queries at most `q` seeds
  (`Wald.probEvent_win_le`), each with the public `P` with probability `2^-D` and the public root
  with probability at most `(h + c + 1) / 2^D` (`Collision.probEvent_root_collision`).

In the comments of this file `D` is `digestBits`, the bits of a hash value (128, 160 or 192). -/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame

variable [Params]

open Security Det Stop HiddenCost GraphView Reduce SeedModel Graph Assembly Eager Concrete
  Completeness Tree Resample Collision Short Wald Transfer

attribute [local instance] Classical.propDecidable

private theorem probEvent_bind_le_mul {α β γ : Type} (p : ProbComp α) (k : α → ProbComp β)
    (k' : α → ProbComp γ) (event : β → Prop) (event' : γ → Prop) (c : ℝ≥0∞)
    (h : ∀ a, Pr[event | k a] ≤ c * Pr[event' | k' a]) :
    Pr[event | p >>= k] ≤ c * Pr[event' | p >>= k'] := by
  simp only [probEvent_bind_eq_tsum]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (h a)

noncomputable local instance mainLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

/-- The seed-free win is at most `q · 2^-D` times the root collision. -/
theorem probEvent_seedFree_le (adversary : Adversary) (q : Nat) :
    Pr[Win | FORS.SeedGame.seedFreeExperiment adversary q] ≤
      q * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (probEvent_root_le (fun _ => 0)))
  unfold FORS.SeedGame.seedFreeExperiment
  refine probEvent_bind_le_mul _ _ _ _ _ _ fun material => ?_
  refine probEvent_bind_le_mul _ _ _ _ _ _ fun answers => ?_
  refine probEvent_bind_le _ _ _ _ fun rnd => ?_
  refine le_trans (probEvent_win_le adversary q material answers rnd) (le_of_eq ?_)
  congr 1
  have hmap : (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
      ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
        (pure (material, answers, table, v) :
          ProbComp (Material × CanonicalGraphLabels × Eager.Table × Outputs))) =
      (fun x : Eager.Table × Outputs => (material, answers, x.1, x.2)) <$>
        (($ᵗ Eager.Table : ProbComp Eager.Table) >>= fun table =>
          ($ᵗ Outputs : ProbComp Outputs) >>= fun v =>
            (pure (table, v) : ProbComp (Eager.Table × Outputs))) := by
    simp [map_bind]
  rw [hmap, probEvent_map]
  rfl

/-- The advantage against the seed is at most `(h + c + 3) q / 2^256`, `h` the height of the top
layer and `c` the length of a chain. -/
theorem seedAdvantage_le (adversary : Adversary) (q : Nat) (hbound : QueryBound adversary q) :
    advantage adversary ≤ ((maxLayerHeight + chainLength + 3 : ℕ) : ℝ≥0∞) * q / 2 ^ 256 := by
  have hinv : eps * eps ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    have hD : 256 ≤ digestBits + digestBits := by
      have h := output_le_two_digestBits
      unfold hashOutputBits at h
      omega
    rw [eps, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
    exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) hD
  have hmain : (q : ℝ≥0∞) * eps * (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * eps) ≤
      ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * q / 2 ^ 256 := by
    rw [div_eq_mul_inv]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hinv)
    ring
  refine le_trans (seedAdvantage_le_seedFree adversary q hbound)
    (le_trans (add_le_add (le_trans (probEvent_seedFree_le _ q) hmain) le_rfl) (le_of_eq ?_))
  simp only [div_eq_mul_inv]
  push_cast
  ring

/-- `(h + c + 3) q / 2^256 ≤ q / 2^250`. -/
theorem seedSecure_250 : SeedSecure 250 := fun q adversary hbound => by
  refine le_trans (seedAdvantage_le adversary q hbound) ?_
  set x : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hcount : ((maxLayerHeight + chainLength + 3 : ℕ) : ℝ≥0∞) ≤ 64 := by
    have := maxLayerHeight_le
    have := totalHeight_le_28
    have := chainLength_le
    exact_mod_cast (show maxLayerHeight + chainLength + 3 ≤ 64 by omega)
  have hsix : (64 : ℝ≥0∞) * x ^ 6 = 1 := by
    rw [show (64 : ℝ≥0∞) = 2 ^ 6 by norm_num, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  simp only [div_eq_mul_inv, ENNReal.inv_pow]
  calc ((maxLayerHeight + chainLength + 3 : ℕ) : ℝ≥0∞) * q * x ^ 256 ≤ 64 * q * x ^ 256 :=
        mul_le_mul' (mul_le_mul' hcount le_rfl) le_rfl
    _ = q * (64 * x ^ 6) * x ^ 250 := by ring
    _ = q * x ^ 250 := by rw [hsix, mul_one]

end FORS.SeedGame
