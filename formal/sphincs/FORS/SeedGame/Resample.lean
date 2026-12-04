import FORS.Seed.Coupling
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-!
# Proof of seed: resampling a uniform table

Generic facts about a uniform table `g : D → R` on a finite type:

* `evalDist_overwrite`: overwriting `g` on the image of an injective `ι : J → D` with an
  independent uniform `u : J → R` leaves it uniform;
* `probEvent_point`: one entry of a uniform table is uniform;
* `probEvent_fresh_pair`: two entries of a set `A`, chosen by reading `g` only outside `A`,
  collide in their first `n` bytes with probability at most `2^-D` when they differ.

In the comments of this file `n` is `hashBytes`, the bytes of a hash value (16, 20 or 24), and `D = 8 n` is
`digestBits`, its bits. -/

open OracleComp OracleSpec ENNReal

namespace FORS.SeedGame.Resample

variable [Params]

section Overwrite

variable {J D R : Type} [Fintype J] [Fintype D] [Fintype R] [Nonempty R] [DecidableEq J]
  [DecidableEq D] [DecidableEq R]

/-- `g` with the entry at `ι j` replaced by `u j`, for every `j`. -/
noncomputable def overwrite (ι : J → D) (g : D → R) (u : J → R) : D → R :=
  fun d => @dite R (∃ j, ι j = d) (Classical.propDecidable _)
    (fun h => u (Classical.choose h)) (fun _ => g d)

theorem overwrite_apply {ι : J → D} (hι : Function.Injective ι) (g : D → R) (u : J → R) (j : J) :
    overwrite ι g u (ι j) = u j := by
  have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
  rw [overwrite, dif_pos h]
  exact congrArg u (hι (Classical.choose_spec h))

theorem overwrite_apply_of_not {ι : J → D} (g : D → R) (u : J → R) {d : D}
    (hd : ∀ j, ι j ≠ d) : overwrite ι g u d = g d := by
  rw [overwrite, dif_neg (fun ⟨j, hj⟩ => hd j hj)]

theorem overwrite_overwrite {ι : J → D} (hι : Function.Injective ι) (target : D → R)
    (g : D → R) (u : J → R) (h : overwrite ι g u = target) :
    g = overwrite ι target (g ∘ ι) ∧ u = target ∘ ι := by
  constructor
  · funext d
    by_cases hd : ∃ j, ι j = d
    · obtain ⟨j, rfl⟩ := hd
      rw [overwrite_apply hι]
      rfl
    · push Not at hd
      rw [overwrite_apply_of_not _ _ hd, ← h, overwrite_apply_of_not _ _ hd]
  · funext j
    rw [Function.comp_apply, ← h, overwrite_apply hι]

/-- The fibre of `overwrite` over a table has one element per value of the overwritten entries. -/
theorem card_overwrite_fiber {ι : J → D} (hι : Function.Injective ι) (target : D → R) :
    (Finset.univ.filter fun p : (D → R) × (J → R) => overwrite ι p.1 p.2 = target).card =
      Fintype.card (J → R) := by
  have himage : (Finset.univ.filter fun p : (D → R) × (J → R) => overwrite ι p.1 p.2 = target) =
      Finset.univ.image (fun v : J → R => (overwrite ι target v, target ∘ ι)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hg, hu⟩ := overwrite_overwrite hι target p.1 p.2 h
      exact ⟨p.1 ∘ ι, by rw [← hg, ← hu]⟩
    · rintro ⟨v, hv⟩
      rw [← hv]
      show overwrite ι (overwrite ι target v) (target ∘ ι) = target
      funext d
      by_cases hd : ∃ j, ι j = d
      · obtain ⟨j, rfl⟩ := hd
        rw [overwrite_apply hι]
        rfl
      · push Not at hd
        rw [overwrite_apply_of_not _ _ hd, overwrite_apply_of_not _ _ hd]
  rw [himage, Finset.card_image_of_injective, Finset.card_univ]
  intro v v' h
  have h1 := congrArg Prod.fst h
  funext j
  have := congrFun h1 (ι j)
  simp only [overwrite_apply hι] at this
  exact this

variable [SampleableType (D → R)] [SampleableType (J → R)]

/-- Overwriting a uniform table on the image of an injective map with independent uniform values
leaves it uniform. -/
theorem evalDist_overwrite {ι : J → D} (hι : Function.Injective ι) :
    𝒟[do
      let g ← ($ᵗ (D → R) : ProbComp (D → R))
      let u ← ($ᵗ (J → R) : ProbComp (J → R))
      pure (overwrite ι g u)] = 𝒟[($ᵗ (D → R) : ProbComp (D → R))] := by
  letI : SampleableType ((D → R) × (J → R)) := SampleableType.ofFintype _
  have hpair := FORS.Security.SeedCoupling.evalDist_independent_uniform_pair (α := D → R)
    (β := J → R)
  calc 𝒟[do
        let g ← ($ᵗ (D → R) : ProbComp (D → R))
        let u ← ($ᵗ (J → R) : ProbComp (J → R))
        pure (overwrite ι g u)]
      = 𝒟[(fun p : (D → R) × (J → R) => overwrite ι p.1 p.2) <$> (do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ (J → R) : ProbComp (J → R))
          pure (g, u))] := by simp [map_bind]
    _ = 𝒟[(fun p : (D → R) × (J → R) => overwrite ι p.1 p.2) <$>
          ($ᵗ ((D → R) × (J → R)) : ProbComp _)] := by
        rw [evalDist_map, hpair, ← evalDist_map]
    _ = _ := FORS.Security.SeedCoupling.evalDist_map_uniform_of_fiber _ _
          (card_overwrite_fiber hι)

/-- Averaging a continuation over a uniform table equals averaging it over the overwritten table. -/
theorem evalDist_overwrite_bind {α : Type} {ι : J → D} (hι : Function.Injective ι)
    (k : (D → R) → ProbComp α) :
    𝒟[do
      let g ← ($ᵗ (D → R) : ProbComp (D → R))
      let u ← ($ᵗ (J → R) : ProbComp (J → R))
      k (overwrite ι g u)] = 𝒟[($ᵗ (D → R) : ProbComp (D → R)) >>= k] := by
  have h := evalDist_overwrite (R := R) hι
  calc _ = 𝒟[(do
          let g ← ($ᵗ (D → R) : ProbComp (D → R))
          let u ← ($ᵗ (J → R) : ProbComp (J → R))
          pure (overwrite ι g u)) >>= k] := by simp [bind_assoc]
    _ = _ := by rw [evalDist_bind, h, ← evalDist_bind]

end Overwrite

/-- A bound for every continuation bounds the bind. -/
theorem probEvent_bind_le {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (event : β → Prop)
    (bound : ℝ≥0∞) (h : ∀ a, Pr[event | k a] ≤ bound) : Pr[event | p >>= k] ≤ bound := by
  rw [probEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' a, Pr[= a | p] * bound := ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ ≤ bound := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le tsum_probOutput_le_one

section Point

variable {D R : Type} [DecidableEq D] [Fintype D] [Fintype R] [Nonempty R]
  [SampleableType R] [SampleableType (D → R)]

/-- One entry of a uniform table is uniform. -/
theorem evalDist_point (a : D) :
    𝒟[(fun g : D → R => g a) <$> ($ᵗ (D → R) : ProbComp (D → R))] = 𝒟[($ᵗ R : ProbComp R)] := by
  have h := OracleComp.evalDist_uniformSample_bind_update_map (D := D) (R := R) a (fun g => g a)
  simp only [Function.update_self] at h
  rw [(bind_pure_comp (fun g : D → R => g a) ($ᵗ (D → R) : ProbComp (D → R))).symm, ← h,
    evalDist_bind]
  conv_rhs => rw [← bind_pure ($ᵗ R : ProbComp R), evalDist_bind]
  congr 1
  funext u
  exact DeferredSampling.evalDist_bind_const_neverFails _ (probFailure_uniformSample (D → R)) _

theorem probEvent_point (a : D) (event : R → Prop) :
    Pr[fun g : D → R => event (g a) | ($ᵗ (D → R) : ProbComp (D → R))] =
      Pr[event | ($ᵗ R : ProbComp R)] := by
  rw [show (fun g : D → R => event (g a)) = event ∘ (fun g => g a) from rfl, ← probEvent_map]
  exact probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_point a)

end Point

theorem card_digest : Fintype.card Digest = 2 ^ digestBits := by
  simp [digestBits]

/-- A uniform output hits a given digest in its first `n` bytes with probability `2^-D`. -/
theorem probEvent_truncate_eq (c : Digest) :
    Pr[fun u : HashOutput => truncateHash u = c | ($ᵗ HashOutput : ProbComp HashOutput)] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have h := probEvent_uniform_truncateHash_mem ({c} : Finset Digest)
  rw [Finset.card_singleton, card_digest] at h
  calc Pr[fun u : HashOutput => truncateHash u = c | ($ᵗ HashOutput : ProbComp HashOutput)]
      = Pr[fun u : HashOutput => truncateHash u ∈ ({c} : Finset Digest) |
          ($ᵗ HashOutput : ProbComp HashOutput)] :=
        probEvent_congr' (fun u _ => Finset.mem_singleton.symm) rfl
    _ = _ := by rw [h, Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- At 16 bytes a uniform output hits a given digest in its second half with probability `2^-D`. -/
theorem probEvent_upper_eq (hD : digestBits = 128) (c : Digest) :
    Pr[fun u : HashOutput => upperHash u = c | ($ᵗ HashOutput : ProbComp HashOutput)] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have huni : 𝒟[upperHash <$> ($ᵗ HashOutput : ProbComp HashOutput)] =
      𝒟[($ᵗ Digest : ProbComp Digest)] := by
    change 𝒟[(fun output : HashOutput => output.extractLsb' digestBits digestBits) <$>
      ($ᵗ HashOutput : ProbComp HashOutput)] = _
    exact evalDist_hashOutput_extractAt_uniform (offset := digestBits) (width := digestBits)
      (by rw [hD]; decide)
  calc Pr[fun u : HashOutput => upperHash u = c | ($ᵗ HashOutput : ProbComp HashOutput)]
      = Pr[fun d : Digest => d ∈ ({c} : Finset Digest) |
          upperHash <$> ($ᵗ HashOutput : ProbComp HashOutput)] := by
        rw [probEvent_map]
        exact probEvent_congr' (fun u _ => Finset.mem_singleton.symm) rfl
    _ = Pr[fun d : Digest => d ∈ ({c} : Finset Digest) | ($ᵗ Digest : ProbComp Digest)] :=
        probEvent_congr' (fun _ _ => Iff.rfl) huni
    _ = _ := by
        rw [probEvent_uniformSample, Finset.filter_univ_mem, Finset.card_singleton, card_digest,
          Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- A uniform output hits a given digest in the half that starts chain `n` with probability
`2^-D`. -/
theorem probEvent_hashHalf_eq (n : Nat) (c : Digest) :
    Pr[fun u : HashOutput => hashHalf n u = c | ($ᵗ HashOutput : ProbComp HashOutput)] =
      (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  unfold hashHalf
  split
  · exact probEvent_truncate_eq c
  · rename_i hn
    rcases secretsPerHash_cases with ⟨-, hD, -⟩ | ⟨-, -, hs⟩
    · exact probEvent_upper_eq hD c
    · exact absurd (by rw [hs]; exact Nat.mod_one n) hn

section Pair

variable {D : Type} [DecidableEq D] [Fintype D] [SampleableType (D → HashOutput)]

/-- Two given entries of a uniform table collide in their first `n` bytes with probability at most
`2^-D`. -/
theorem probEvent_pair_le {a b : D} (hab : a ≠ b) :
    Pr[fun g : D → HashOutput => truncateHash (g a) = truncateHash (g b) |
      ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput))] ≤ (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  have h := OracleComp.evalDist_uniformSample_bind_update_map (D := D) (R := HashOutput) a
    (fun g => (g a, g b))
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)] at h
  rw [show (fun g : D → HashOutput => truncateHash (g a) = truncateHash (g b)) =
      (fun p : HashOutput × HashOutput => truncateHash p.1 = truncateHash p.2) ∘
        (fun g => (g a, g b)) from rfl, ← probEvent_map,
    (bind_pure_comp (fun g : D → HashOutput => (g a, g b))
      ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput))).symm,
    probEvent_congr' (fun _ _ => Iff.rfl) h.symm,
    probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_bind_bind_swap _ _ _)]
  refine probEvent_bind_le _ _ _ _ fun g => ?_
  rw [show (($ᵗ HashOutput : ProbComp HashOutput) >>= fun u =>
      (pure (u, g b) : ProbComp (HashOutput × HashOutput))) =
      (fun u => (u, g b)) <$> ($ᵗ HashOutput : ProbComp HashOutput) by rw [bind_pure_comp],
    probEvent_map]
  exact le_of_eq ((probEvent_congr' (fun u _ => Iff.rfl) rfl).trans
    (probEvent_truncate_eq (truncateHash (g b))))

/-- Two entries of a set `A`, each chosen by reading the table only outside `A`, collide in
their first `n` bytes, while different, with probability at most `2^-D`. -/
theorem probEvent_fresh_pair (A : D → Prop) (X Y : (D → HashOutput) → D)
    (hX : ∀ g, A (X g)) (hY : ∀ g, A (Y g))
    (hXdep : ∀ g g', (∀ d, ¬A d → g d = g' d) → X g = X g')
    (hYdep : ∀ g g', (∀ d, ¬A d → g d = g' d) → Y g = Y g') :
    Pr[fun g : D → HashOutput => X g ≠ Y g ∧ truncateHash (g (X g)) = truncateHash (g (Y g)) |
      ($ᵗ (D → HashOutput) : ProbComp (D → HashOutput))] ≤ (2 ^ digestBits : ℝ≥0∞)⁻¹ := by
  classical
  letI : SampleableType ({d // A d} → HashOutput) := SampleableType.ofFintype _
  have hι : Function.Injective (Subtype.val : {d // A d} → D) := Subtype.val_injective
  have hagree : ∀ (g : D → HashOutput) (u : {d // A d} → HashOutput) (d : D), ¬A d →
      overwrite Subtype.val g u d = g d := by
    intro g u d hd
    exact overwrite_apply_of_not g u (fun j hj => hd (hj ▸ j.2))
  rw [← probEvent_congr' (fun _ _ => Iff.rfl) (evalDist_overwrite (R := HashOutput) hι)]
  refine probEvent_bind_le _ _ _ _ fun g => ?_
  have hX' : ∀ u, X (overwrite Subtype.val g u) = X g :=
    fun u => hXdep _ _ (fun d hd => hagree g u d hd)
  have hY' : ∀ u, Y (overwrite Subtype.val g u) = Y g :=
    fun u => hYdep _ _ (fun d hd => hagree g u d hd)
  rw [show (($ᵗ ({d // A d} → HashOutput) : ProbComp _) >>= fun u =>
      (pure (overwrite Subtype.val g u) : ProbComp (D → HashOutput))) =
      (fun u => overwrite Subtype.val g u) <$> ($ᵗ ({d // A d} → HashOutput) : ProbComp _) by
    rw [bind_pure_comp], probEvent_map]
  by_cases hxy : X g = Y g
  · refine le_trans (le_of_eq ?_) zero_le
    rw [probEvent_eq_zero_iff]
    intro u _ hu
    simp only [Function.comp_apply, hX', hY'] at hu
    exact hu.1 hxy
  · have hne : (⟨X g, hX g⟩ : {d // A d}) ≠ ⟨Y g, hY g⟩ := fun h => hxy (congrArg Subtype.val h)
    have hXv : ∀ u : {d // A d} → HashOutput,
        overwrite Subtype.val g u (X g) = u ⟨X g, hX g⟩ :=
      fun u => overwrite_apply hι g u ⟨X g, hX g⟩
    have hYv : ∀ u : {d // A d} → HashOutput,
        overwrite Subtype.val g u (Y g) = u ⟨Y g, hY g⟩ :=
      fun u => overwrite_apply hι g u ⟨Y g, hY g⟩
    refine le_trans (le_of_eq (probEvent_congr' (fun u _ => ?_) rfl)) (probEvent_pair_le hne)
    simp only [Function.comp_apply, hX', hY', hXv, hYv]
    exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

end Pair

end FORS.SeedGame.Resample
