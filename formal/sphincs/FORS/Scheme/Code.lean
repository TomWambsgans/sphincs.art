import FORS.Scheme

/-!
# How many digests the target-sum code accepts

The signer's counter search succeeds on a digest whose `v` digits of `w` bits sum to `T` with no
padding bits, so the search's failure probability is governed by how many of the `2^D` digests that
is (`D = digestBits`). The count is the coefficient of `z^T` in `(1 + z + ... + z^(2^w - 1))^v`: of `z^128` in
`(1 + z + z^2 + z^3)^64`, about `2^114.2`, and of `z^301` in `(1 + z + ... + z^15)^32` for the compact
code, about `2^118.0`, at 16 bytes; `2^145.9` (80 chains, sum 156) and `2^150.0` (40 chains, sum 367) at
20 bytes; `2^178.0` (96 chains, sum 183) and `2^182.0` (48 chains, sum 432) at 24 bytes. Each is at
least `2^(D - 15)` (the code of 80 chains is below `2^(D - 14)`).

Counting it is one identity and one division. Packing the polynomial into a single natural number
in base `2^193`, which is above every coefficient, turns the product of the `v` factors into a
`Nat` power and the coefficient into one of its digits, so the kernel evaluates the whole count as
ordinary arithmetic on one large numeral.
-/

open Finset

set_option maxRecDepth 100000

namespace FORS.Completeness

variable [Params]

open TargetSum

/-- A base above every coefficient, so the coefficients are the digits. -/
def base : Nat := 2 ^ 193

theorem digit_of_sum (B : Nat) (hB : 0 < B) (c : Nat → Nat) (hc : ∀ s, c s < B) :
    ∀ (n k : Nat), k < n → (∑ s ∈ range n, c s * B ^ s) / B ^ k % B = c k := by
  intro n
  induction n generalizing c with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      have hsplit : ∑ s ∈ range (n + 1), c s * B ^ s
          = c 0 + B * ∑ s ∈ range n, c (s + 1) * B ^ s := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one, pow_succ]
        rw [Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      cases k with
      | zero =>
          rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hc 0)]
      | succ k =>
          rw [hsplit, pow_succ']
          rw [← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0), Nat.zero_add]
          exact ih (fun s => c (s + 1)) (fun s => hc (s + 1)) k (Nat.lt_of_succ_lt_succ hk)

theorem weight_pow (B : Nat) :
    (∑ d : Digit, B ^ d.val) ^ numChains = ∑ x : Encoding, B ^ (TargetSum.sum x) := by
  have hcard : (Finset.univ : Finset ChainIndex).card = numChains := by
    simp [Finset.card_univ]
  have h1 : (∑ d : Digit, B ^ d.val) ^ numChains
      = ∏ _i : ChainIndex, ∑ d : Digit, B ^ d.val := by
    rw [Finset.prod_const, hcard]
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The number of codewords of digit sum `s`. -/
def codeCount (s : Nat) : Nat := (Finset.univ.filter (fun x : Encoding => TargetSum.sum x = s)).card

/-- A digit sum is at most `v (2^w - 1)`: 192, or 480 for the compact code. -/
theorem sum_le (x : Encoding) : TargetSum.sum x ≤ numChains * (chainLength - 1) := by
  have h : TargetSum.sum x ≤ ∑ _i : ChainIndex, (chainLength - 1) :=
    Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (x i).isLt)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

theorem sum_lt_721 (x : Encoding) : TargetSum.sum x < 721 := by
  have h := sum_le x
  rcases Params.code_cases with h' | h' | h' | h' | h' | h' <;>
    (obtain ⟨-, -, hc, hv, -⟩ := h'; rw [hc, hv] at h; omega)

theorem sum_encoding_pow (B : Nat) :
    ∑ x : Encoding, B ^ (TargetSum.sum x) = ∑ s ∈ range 721, codeCount s * B ^ s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := TargetSum.sum) (t := range 721)
    (fun x _ => Finset.mem_range.mpr (sum_lt_721 x)) (fun x => B ^ (TargetSum.sum x))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, codeCount, smul_eq_mul]

/-- The digits cover the digest: `(2^w)^v = 2^D` words. -/
theorem chainLength_pow_numChains : chainLength ^ numChains = 2 ^ digestBits := by
  rw [chainLength, ← pow_mul, Nat.mul_comm, numChains_mul_winternitzBits]

theorem codeCount_lt_base (s : Nat) : codeCount s < base := by
  have h : codeCount s ≤ Fintype.card Encoding := Finset.card_filter_le _ _
  have hcard : Fintype.card Encoding = 2 ^ digestBits := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, chainLength_pow_numChains]
  rw [hcard] at h
  exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide)
    (Nat.lt_of_le_of_lt digestBits_le (by decide)))

theorem codeCount_target :
    codeCount targetSum
      = (∑ j ∈ range chainLength, base ^ j) ^ numChains / base ^ targetSum % base := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => base ^ j) chainLength, weight_pow, sum_encoding_pow]
  refine (digit_of_sum base (by decide) codeCount codeCount_lt_base 721 targetSum ?_).symm
  rcases Params.code_cases with h | h | h | h | h | h <;> omega

set_option exponentiation.threshold 512 in
/-- Each of the six codes has at least `2^(D - 15)` words. -/
theorem two_pow_le_codeCount : 2 ^ (digestBits - 15) ≤ codeCount targetSum := by
  rw [codeCount_target, Nat.geomSum_eq (by decide)]
  rcases Params.code_cases with h | h | h | h | h | h <;>
    (obtain ⟨hD, -, hc, hv, hT⟩ := h; rw [hD, hc, hv, hT]; decide)

/-- A bounded-digit sum stays below the next power. -/
theorem sum_digits_lt (B : Nat) (hB : 0 < B) (v : Nat → Nat) (hv : ∀ j, v j < B) :
    ∀ n, ∑ j ∈ range n, v j * B ^ j < B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hle : v n * B ^ n ≤ (B - 1) * B ^ n :=
        Nat.mul_le_mul_right _ (by have := hv n; omega)
      have : B ^ n * B = (B - 1) * B ^ n + B ^ n := by
        cases B with
        | zero => omega
        | succ b => simp; ring
      omega

def digit (x : Encoding) (j : Nat) : Nat :=
  if h : j < numChains then (x ⟨j, h⟩).val else 0

theorem digit_lt (x : Encoding) (j : Nat) : digit x j < chainLength := by
  unfold digit
  split
  · exact (x _).isLt
  · exact Nat.two_pow_pos _

/-- The base-`2^w` position of chunk `i` in the digest, a byte holding `c = 8 / w` chunks:
`c (i / c) + c - 1 - i mod c`, since the chunks of a byte are read most significant first
(`4 (i / 4) + 3 - i mod 4` for two-bit digits, `2 (i / 2) + 1 - i mod 2` for four-bit digits). It
permutes `0 .. v - 1` (an involution). -/
def digitSlot (i : Nat) : Nat :=
  8 / winternitzBits * (i / (8 / winternitzBits)) + (8 / winternitzBits - 1) - i % (8 / winternitzBits)

theorem digitSlot_digitSlot (i : Nat) : digitSlot (digitSlot i) = i := by
  unfold digitSlot
  rcases Params.width_cases with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] <;> omega

theorem digitOffset_eq (i : ChainIndex) : digitOffset i = winternitzBits * digitSlot i.val := by
  unfold digitOffset digitSlot
  rcases Params.width_cases with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw] <;> omega

theorem digitSlot_lt {i : Nat} (hi : i < numChains) : digitSlot i < numChains := by
  unfold digitSlot
  rcases Params.code_cases with h | h | h | h | h | h <;>
    (obtain ⟨-, hw, -, hv, -⟩ := h; rw [hw]; omega)

/-! ### The digit order, pinned on values

The more significant chunk of each byte comes first. Under the compact code (four-bit digits) chains
0, 1, 2, 3 read the bits of the digest from offsets 4, 0, 12, 8: the high nibble of byte 0, its low
nibble, the high nibble of byte 1, its low nibble. Under the code of 64 chains (two-bit digits) they
read from offsets 6, 4, 2, 0, the four chunks of byte 0 from the top. The last two examples read a
digest whose first bytes are given (`0x2E1F` is byte 0 = `0x1F`, byte 1 = `0x2E`; `0x1B` is
`0b00011011`). -/

example :
    @digitOffset (.compactPruned 22 12 13 13 39_830) ⟨0, by decide⟩ = 4 ∧
    @digitOffset (.compactPruned 22 12 13 13 39_830) ⟨1, by decide⟩ = 0 ∧
    @digitOffset (.compactPruned 22 12 13 13 39_830) ⟨2, by decide⟩ = 12 ∧
    @digitOffset (.compactPruned 22 12 13 13 39_830) ⟨3, by decide⟩ = 8 := by decide

example :
    @digitOffset (.pruned 24 12 24 10 101_900) ⟨0, by decide⟩ = 6 ∧
    @digitOffset (.pruned 24 12 24 10 101_900) ⟨1, by decide⟩ = 4 ∧
    @digitOffset (.pruned 24 12 24 10 101_900) ⟨2, by decide⟩ = 2 ∧
    @digitOffset (.pruned 24 12 24 10 101_900) ⟨3, by decide⟩ = 0 := by decide

example :
    (@digestEncoding (.compactPruned 22 12 13 13 39_830) 0x2E1F#128 ⟨0, by decide⟩).val = 0x1 ∧
    (@digestEncoding (.compactPruned 22 12 13 13 39_830) 0x2E1F#128 ⟨1, by decide⟩).val = 0xF ∧
    (@digestEncoding (.compactPruned 22 12 13 13 39_830) 0x2E1F#128 ⟨2, by decide⟩).val = 0x2 ∧
    (@digestEncoding (.compactPruned 22 12 13 13 39_830) 0x2E1F#128 ⟨3, by decide⟩).val = 0xE := by decide

example :
    (@digestEncoding (.pruned 24 12 24 10 101_900) 0x1B#128 ⟨0, by decide⟩).val = 0 ∧
    (@digestEncoding (.pruned 24 12 24 10 101_900) 0x1B#128 ⟨1, by decide⟩).val = 1 ∧
    (@digestEncoding (.pruned 24 12 24 10 101_900) 0x1B#128 ⟨2, by decide⟩).val = 2 ∧
    (@digestEncoding (.pruned 24 12 24 10 101_900) 0x1B#128 ⟨3, by decide⟩).val = 3 := by decide

/-- The digest whose chunk `i` is `x_i`, as a number: chunk `i` is its digit `digitSlot i` in base
`2^w`. -/
def packNat (x : Encoding) : Nat := ∑ j ∈ range numChains, digit x (digitSlot j) * chainLength ^ j

def pack (x : Encoding) : Digest := BitVec.ofNat digestBits (packNat x)

theorem packNat_lt (x : Encoding) : packNat x < 2 ^ digestBits := by
  rw [← chainLength_pow_numChains]
  exact sum_digits_lt chainLength (Nat.two_pow_pos _) (fun j => digit x (digitSlot j))
    (fun j => digit_lt x _) numChains

theorem toNat_pack (x : Encoding) : (pack x).toNat = packNat x := by
  rw [pack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packNat_lt x)]

theorem encoding_val (d : Digest) (i : ChainIndex) :
    (digestEncoding d i).val = d.toNat / 2 ^ (digitOffset i) % chainLength := by
  simp [digestEncoding, BitVec.extractLsb', chainLength, Nat.shiftRight_eq_div_pow]

theorem digestEncoding_pack (x : Encoding) : digestEncoding (pack x) = x := by
  funext i
  apply Fin.ext
  rw [encoding_val, toNat_pack]
  have hp : (2 : Nat) ^ digitOffset i = chainLength ^ digitSlot i.val := by
    rw [digitOffset_eq, pow_mul]
    rfl
  rw [hp, packNat, digit_of_sum chainLength (Nat.two_pow_pos _) (fun j => digit x (digitSlot j))
    (fun j => digit_lt x _) numChains (digitSlot i.val) (digitSlot_lt i.isLt), digitSlot_digitSlot,
    digit, dif_pos i.isLt]

theorem decodeDigest_pack (x : Encoding) (hx : Valid x) : decodeDigest (pack x) = some x := by
  rw [decodeDigest, digestEncoding_pack, if_pos hx]

/-- At least one in 32768 uniformly sampled digests is an admissible WOTS+C codeword. -/
theorem two_pow_le_card_accepting :
    2 ^ (digestBits - 15) ≤ (Finset.univ.filter fun d : Digest => (decodeDigest d).isSome).card := by
  refine le_trans two_pow_le_codeCount ?_
  rw [codeCount]
  apply Finset.card_le_card_of_injOn pack
  · intro x hx
    have hvalid : Valid x := (Finset.mem_filter.mp hx).2
    simp [decodeDigest_pack x hvalid]
  · intro left _ right _ heq
    have h := congrArg digestEncoding heq
    simpa only [digestEncoding_pack] using h

/-- Forward chain walks cannot turn a disclosed valid encoding into a different valid encoding. -/
theorem encoding_antichain {x y : Encoding} (hx : Valid x) (hy : Valid y)
    (hle : ∀ i, (x i).val ≤ (y i).val) : x = y := by
  have hsum : TargetSum.sum x = TargetSum.sum y := hx.trans hy.symm
  funext i
  refine Fin.ext (le_antisymm (hle i) ?_)
  by_contra hnot
  have hstrict : (x i).val < (y i).val := by omega
  have : TargetSum.sum x < TargetSum.sum y :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hstrict⟩
  omega

/-- The chain steps of a verifier, `v (2^w - 1) - T`: 64, or 179 for the compact code. -/
def verifierChainSteps : Nat := numChains * (chainLength - 1) - targetSum

/-- Every admissible WOTS+C encoding leaves exactly `v (2^w - 1) - T` hash steps for its verifier. -/
theorem verification_chain_steps (word : Encoding) (hword : Valid word) :
    (∑ i : ChainIndex, (chainLength - 1 - (word i).val)) = verifierChainSteps := by
  have hle : ∀ i ∈ (Finset.univ : Finset ChainIndex), (word i).val ≤ chainLength - 1 :=
    fun i _ => Nat.le_of_lt_succ (by have := (word i).isLt; have := chainLength_ge; omega)
  rw [Finset.sum_tsub_distrib Finset.univ hle,
    show (∑ i : ChainIndex, (word i).val) = targetSum from hword]
  simp [verifierChainSteps]

end FORS.Completeness
