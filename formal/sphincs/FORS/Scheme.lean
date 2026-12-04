import VCVio.OracleComp.QueryTracking.LoggingOracle
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import Mathlib.Data.BitVec

/-!
# leanSPHINCS: FORS under a hypertree of WOTS+C keys

The scheme has a height `h = totalHeight` (20, 22, 24, 26 or 28) and a shape (`Params`): one tree of
height `h` of which the key keeps a subtree of `2^b` leaves (`numLayers = 1`, `b = subtreeHeight`,
`b = h` being the full key), or a hypertree of `numLayers = d` layers whose layers below the top have
one height (`lowerHeight`, at least 6) and whose key builds the top layer only (`b = h`). The few-time
signature under every bottom leaf is **FORS** with `k = forsTrees` trees of height `a = forsHeight`:

* a FORS leaf is the hash of a secret, and the secrets are derived two per hash: the derivation of
  the pair of sibling leaves `(2u, 2u + 1)` of tree `κ` (FIPS 205's `PRF` at `FORS_PRF` with
  `word3 = κ 2^a + 2u`, untruncated) gives leaf `2u` its first 16 bytes and leaf `2u + 1` its last
  16 bytes;
* a tree is hashed up to its root (levels `1 .. a`), and the FORS key of an instance is
  `T_k(root_0 || ... || root_{k-1})`, one 16-byte hash of the `k` roots (FIPS 205's `fors_pkFromSig`);
* the digest is FIPS 205's `H_msg` in counter mode with the randomizer last: the calls
  `H(P || root || m || BE32(i) || R)`, concatenated and cut to `DIGEST_BYTES = TB + LB + MD` bytes,
  whose fields are FIPS 205 Algorithm 19's with the index first: the tree and the leaf of the bottom
  layer (big-endian integers), which make the index `idx`, then the `k` leaf indices (`a` bits each,
  most significant bit first). The index lies in the first call, so a grinding attempt needs one
  call;
* an opening reveals, per tree, the secret of the selected leaf and its `a` auth nodes, the siblings
  at heights `0 .. a - 1`: the verifier folds all `a` levels to the root.

At every layer a WOTS+C key signs a 16-byte message: the FORS key at the bottom layer, the root of the
tree below at a layer above. Its code is one of two (`Params.code`): `v = 64` chains of length 4 and
target sum 128 (`Params.pruned`, `Params.layered`), or `v = 32` chains of length 16 and target sum 301
(the compact code, `Params.compactPruned`, `Params.compactLayered`). Its chain starts are derived two
per hash: the derivation at `WOTS_PRF` with `word2 = 2t` gives chain `2t` (its first 16 bytes) and
chain `2t + 1` (its last 16 bytes). Layers are numbered from the
top (`topLayer = 0`). Every tweakable hash input is FIPS 205's `PK.seed || ADRS || M`: the 16-byte
public parameter `P`, then the 32-byte address of the call (`fieldBytes`: the layer counted from the
bottom, the tree on 12 bytes, the type, then the words `keypair`, `word2`, `word3`, every field
big-endian), so the payload starts at byte 48 and the type is bytes 32 to 35. The types are FIPS
205's (`WOTS_HASH = 0` to `FORS_PRF = 6`), then `WOTS_ENC = 7` and ours (`hashDomainFields`,
`keygenDomainFields`). FORS hashes carry layer 0 and the instance as FIPS 205 splits the index at the
bottom layer: the tree `idx >> h_bottom` and the key pair `idx mod 2^h_bottom`, the bottom WOTS+C key
that signs the instance's key.

Three inputs have no address, as in leanVM's leanSPHINCS: the key derivations `tag || S || 0` and
`tag || S || 1` (44 bytes, `tag = "leanSPHINCS"`), which give `P` and the 32-byte secret `SK.prf`; the
randomizer `SK.prf || P || M'` (93 bytes, FIPS 205's `PRF_msg` with `M'` pure SLH-DSA's framing of `m`
under the tag); and the digest calls `P || root || m || BE32(i) || R` (84 bytes). Their lengths are
not those of a tweakable input (`48 + payload`: 64, 68, 80, `48 + 16 k` and `48 + 16 v`, 1072 or
560) nor of each other,
which separates them. The layout is leanVM's leanSPHINCS except for two changes: the secrets are
derived two per hash (the WOTS+C chain starts and the FORS secrets), and the digest's order (its calls
put the randomizer last, its bytes the index first).

The seed `S` is where the model starts (`Seeded.keygenFromSeed`). The Rust crate's `key_gen` makes one
hash before it, which is not in this model: `S = H("leanSPHINCS seed" || configuration || seed)`, the
configured seed, an input of 52 or 54 bytes (none of the lengths above); its `key_gen_from_sk_seed` is
`Seeded.keygenFromSeed`.

The hash is Keccak-256, which hashes these inputs as they are (FIPS 205's SHAKE instance, Keccak-256
standing in for SHAKE256). The model is one random oracle on them; the verification costs (`Cost`)
count Keccak-f permutations.
-/

open OracleComp OracleSpec ENNReal

namespace FORS

/-! ## The instance: parameters, types, and hash-input layout -/

def digestBits : Nat := 128
def hashOutputBits : Nat := 256
def messageBits : Nat := 256
def publicParameterBits : Nat := 128
def counterBits : Nat := 32
/-- Randomizers tried per signature (`ctr` is a `u32`), `A_max`. -/
def digestAttemptLimit : Nat := 2 ^ 32
/-- Encoding counters tried per signature, `C_max`. -/
def encodingAttemptLimit : Nat := 2 ^ 32

/-- The key's shape and lifetime. The index has `totalHeight = h` bits. The key is a hypertree of
`numLayers = d` layers, every layer below the top one of height `lowerHeight ≥ 6` (`d = 1` is one
tree of height `h`). Its top layer keeps a subtree: the kept instances are the `2^subtreeHeight`
indices that land in it (`subtreeHeight = h` keeps them all: a full or a layered key). The key signs
at most `signatureLimit` messages. Its WOTS+C code has `numChains = v` chains of `2^winternitzBits`
positions and the target sum `targetSum`, one of the two codes of `code`. -/
class Params where
  totalHeight : Nat
  numLayers : Nat
  /-- `k`, the number of FORS trees. -/
  forsTrees : Nat
  /-- `a`, the height of a FORS tree. -/
  forsHeight : Nat
  /-- The height of every layer below the top one. -/
  lowerHeight : Nat
  subtreeHeight : Nat
  signatureLimit : Nat
  /-- `w`, the bits of a WOTS+C digit: a chain has `2^w` positions. -/
  winternitzBits : Nat
  /-- `v`, the chains of a WOTS+C key: `v w = 128`, the bits of the signed digest. -/
  numChains : Nat
  /-- `T`, the digit sum of a WOTS+C codeword. -/
  targetSum : Nat
  /-- The WOTS+C code: 64 chains of length 4 with target sum 128, or 32 chains of length 16 with
  target sum 301 (the compact code). -/
  code : (winternitzBits = 2 ∧ numChains = 64 ∧ targetSum = 128) ∨
    (winternitzBits = 4 ∧ numChains = 32 ∧ targetSum = 301)
  numLayers_pos : 0 < numLayers
  lowerHeight_ge : 6 ≤ lowerHeight
  /-- The top layer is at least as tall as the others. -/
  lower_le : lowerHeight * numLayers ≤ totalHeight
  /-- The index fits the address: a tree below `2^28`, a key pair below `2^32`. -/
  totalHeight_le : totalHeight ≤ 28
  /-- The kept subtree lies in the top layer. -/
  below_le : lowerHeight * (numLayers - 1) ≤ subtreeHeight
  subtreeHeight_le : subtreeHeight ≤ totalHeight
  forsTrees_pos : 0 < forsTrees
  /-- `T_k` hashes at most `16 v` bytes, no more than a WOTS+C leaf (`Reduction/ShortInputs`). -/
  forsTrees_le : forsTrees ≤ numChains
  /-- A tree has a level below its root. -/
  forsHeight_ge : 2 ≤ forsHeight
  /-- The FORS tree index `κ 2^a + j` fits `word3` with room to spare, and the digest takes at most four
  calls. -/
  forsHeight_le : forsHeight ≤ 13

export Params (totalHeight numLayers forsTrees forsHeight lowerHeight subtreeHeight signatureLimit
  winternitzBits numChains targetSum)

/-- A **pruned key** (`numLayers = 1`): one tree of height `h` whose key generation builds the
subtree of height `b` that the public parameter places (`b = h`: the **full key**), with FORS of `k`
trees of height `a`, for at most `N` signatures, under WOTS+C keys of 64 chains of length 4 (target
sum 128). With one layer `lowerHeight` is not used; it is set to 6. -/
abbrev Params.pruned (h b k a N : Nat) (hh : h ≤ 28 := by decide) (h6 : 6 ≤ h := by decide)
    (hb : b ≤ h := by decide) (hk : 0 < k := by decide) (hk' : k ≤ 64 := by decide)
    (ha : 2 ≤ a := by decide) (ha' : a ≤ 12 := by decide) : Params where
  totalHeight := h
  numLayers := 1
  forsTrees := k
  forsHeight := a
  lowerHeight := 6
  subtreeHeight := b
  signatureLimit := N
  winternitzBits := 2
  numChains := 64
  targetSum := 128
  code := Or.inl ⟨rfl, rfl, rfl⟩
  numLayers_pos := Nat.one_pos
  lowerHeight_ge := Nat.le_refl 6
  lower_le := h6
  totalHeight_le := hh
  below_le := Nat.zero_le b
  subtreeHeight_le := hb
  forsTrees_pos := hk
  forsTrees_le := hk'
  forsHeight_ge := ha
  forsHeight_le := Nat.le_succ_of_le ha'

/-- A **layered key**: a hypertree of `d` layers and height `h` whose layers below the top have
height `ℓ` (the top layer has the rest, `h - ℓ (d - 1)`); key generation builds the whole top layer
(`subtreeHeight = h`), with FORS of `k` trees of height `a`, under WOTS+C keys of 64 chains of length
4 (target sum 128). At most `N` signatures. -/
abbrev Params.layered (h d ℓ k a N : Nat) (hd : 0 < d := by decide) (hℓ : 6 ≤ ℓ := by decide)
    (hle : ℓ * d ≤ h := by decide) (hh : h ≤ 28 := by decide) (hk : 0 < k := by decide)
    (hk' : k ≤ 64 := by decide) (ha : 2 ≤ a := by decide) (ha' : a ≤ 12 := by decide) : Params where
  totalHeight := h
  numLayers := d
  forsTrees := k
  forsHeight := a
  lowerHeight := ℓ
  subtreeHeight := h
  signatureLimit := N
  winternitzBits := 2
  numChains := 64
  targetSum := 128
  code := Or.inl ⟨rfl, rfl, rfl⟩
  numLayers_pos := hd
  lowerHeight_ge := hℓ
  lower_le := hle
  totalHeight_le := hh
  below_le := Nat.le_trans (Nat.mul_le_mul_left ℓ (Nat.sub_le d 1)) hle
  subtreeHeight_le := Nat.le_refl h
  forsTrees_pos := hk
  forsTrees_le := hk'
  forsHeight_ge := ha
  forsHeight_le := Nat.le_succ_of_le ha'

/-- A **compact pruned key**: `Params.pruned` under the compact WOTS+C code, 32 chains of length 16
with target sum 301, with FORS of `k ≤ 32` trees of height `a ≤ 13`. -/
abbrev Params.compactPruned (h b k a N : Nat) (hh : h ≤ 28 := by decide) (h6 : 6 ≤ h := by decide)
    (hb : b ≤ h := by decide) (hk : 0 < k := by decide) (hk' : k ≤ 32 := by decide)
    (ha : 2 ≤ a := by decide) (ha' : a ≤ 13 := by decide) : Params where
  totalHeight := h
  numLayers := 1
  forsTrees := k
  forsHeight := a
  lowerHeight := 6
  subtreeHeight := b
  signatureLimit := N
  winternitzBits := 4
  numChains := 32
  targetSum := 301
  code := Or.inr ⟨rfl, rfl, rfl⟩
  numLayers_pos := Nat.one_pos
  lowerHeight_ge := Nat.le_refl 6
  lower_le := h6
  totalHeight_le := hh
  below_le := Nat.zero_le b
  subtreeHeight_le := hb
  forsTrees_pos := hk
  forsTrees_le := hk'
  forsHeight_ge := ha
  forsHeight_le := ha'

/-- A **compact layered key**: `Params.layered` under the compact WOTS+C code, 32 chains of length 16
with target sum 301, with FORS of `k ≤ 32` trees of height `a ≤ 13`. -/
abbrev Params.compactLayered (h d ℓ k a N : Nat) (hd : 0 < d := by decide) (hℓ : 6 ≤ ℓ := by decide)
    (hle : ℓ * d ≤ h := by decide) (hh : h ≤ 28 := by decide) (hk : 0 < k := by decide)
    (hk' : k ≤ 32 := by decide) (ha : 2 ≤ a := by decide) (ha' : a ≤ 13 := by decide) : Params where
  totalHeight := h
  numLayers := d
  forsTrees := k
  forsHeight := a
  lowerHeight := ℓ
  subtreeHeight := h
  signatureLimit := N
  winternitzBits := 4
  numChains := 32
  targetSum := 301
  code := Or.inr ⟨rfl, rfl, rfl⟩
  numLayers_pos := hd
  lowerHeight_ge := hℓ
  lower_le := hle
  totalHeight_le := hh
  below_le := Nat.le_trans (Nat.mul_le_mul_left ℓ (Nat.sub_le d 1)) hle
  subtreeHeight_le := Nat.le_refl h
  forsTrees_pos := hk
  forsTrees_le := hk'
  forsHeight_ge := ha
  forsHeight_le := ha'

variable [Params]

/-- The positions of a WOTS+C chain, `2^w`: 4, or 16 for the compact code. -/
def chainLength : Nat := 2 ^ winternitzBits

/-- The two codes as numbers: `(w, 2^w, v, T)` is `(2, 4, 64, 128)` or `(4, 16, 32, 301)`. Proofs
rewrite a numeric fact with these equations. -/
theorem Params.code_cases :
    (winternitzBits = 2 ∧ chainLength = 4 ∧ numChains = 64 ∧ targetSum = 128) ∨
      (winternitzBits = 4 ∧ chainLength = 16 ∧ numChains = 32 ∧ targetSum = 301) := by
  unfold chainLength
  rcases Params.code with ⟨hw, hv, hT⟩ | ⟨hw, hv, hT⟩
  · exact Or.inl ⟨hw, by rw [hw]; rfl, hv, hT⟩
  · exact Or.inr ⟨hw, by rw [hw]; rfl, hv, hT⟩

/-- The digits cover the 128 digest bits. -/
theorem numChains_mul_winternitzBits : numChains * winternitzBits = 128 := by
  rcases Params.code with ⟨hw, hv, -⟩ | ⟨hw, hv, -⟩ <;> rw [hw, hv]

theorem numChains_le : numChains ≤ 64 := by
  rcases Params.code with ⟨-, hv, -⟩ | ⟨-, hv, -⟩ <;> omega

theorem numChains_ge : 32 ≤ numChains := by
  rcases Params.code with ⟨-, hv, -⟩ | ⟨-, hv, -⟩ <;> omega

theorem numChains_pos : 0 < numChains := Nat.lt_of_lt_of_le (by decide) numChains_ge

/-- The chains come in pairs. -/
theorem numChains_even : numChains = 2 * (numChains / 2) := by
  rcases Params.code with ⟨-, hv, -⟩ | ⟨-, hv, -⟩ <;> omega

theorem chainLength_ge : 4 ≤ chainLength := by
  rcases Params.code_cases with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ <;> omega

theorem two_le_chainLength : 2 ≤ chainLength := Nat.le_trans (by decide) chainLength_ge

theorem chainLength_le : chainLength ≤ 16 := by
  rcases Params.code_cases with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ <;> omega

theorem forsTrees_le_64 : forsTrees ≤ 64 := Params.forsTrees_le.trans numChains_le

/-- The height of the top layer, the tallest: `h - lowerHeight (d - 1)`. -/
def maxLayerHeight : Nat := totalHeight - lowerHeight * (numLayers - 1)

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := Digest
abbrev Counter := BitVec counterBits
/-- A layer, `0` being the top one. -/
abbrev Layer := Fin numLayers
/-- `idx`, the bottom leaf and the FORS instance a digest selects. -/
abbrev Index := Fin (2 ^ totalHeight)
/-- `tau`, a tree of a layer. Layer `lay` only uses the values below `2^heightAbove lay`. -/
abbrev TreeIndex := Fin (2 ^ totalHeight)
/-- `e`, a leaf of a tree. Layer `lay` only uses the values below `2^layerHeight lay`. -/
abbrev LeafIndex := Fin (2 ^ maxLayerHeight)
abbrev ChainIndex := Fin numChains
/-- A pair of chains `(2t, 2t + 1)` of a one-time key, `t < v / 2`: one seed derivation. -/
abbrev ChainPair := Fin (numChains / 2)
abbrev Digit := Fin chainLength
abbrev ChainStep := Fin (chainLength - 1)
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-! ### FORS types -/

/-- `κ`, a FORS tree. -/
abbrev FTree := Fin forsTrees
/-- A leaf, or a node index at any level, of a FORS tree. -/
abbrev FLeaf := Fin (2 ^ forsHeight)
/-- A level of a FORS tree above the leaves, `1 .. a` (the root), as `level - 1`. -/
abbrev FLevel := Fin forsHeight
/-- A pair of sibling leaves `(2u, 2u + 1)` of a FORS tree, `u < 2^(a - 1)`: one seed derivation. -/
abbrev FPair := Fin (2 ^ (forsHeight - 1))

/-- The height of a layer: `h - ℓ (d - 1)` at the top (`maxLayerHeight`), `ℓ = lowerHeight` below. -/
def layerHeight (lay : Layer) : Nat := if lay.val = 0 then maxLayerHeight else lowerHeight

def topLayer : Layer := ⟨0, Params.numLayers_pos⟩

/-- The bottom layer, whose WOTS+C keys sign the FORS keys. -/
def bottomLayer : Layer := ⟨numLayers - 1, Nat.sub_lt Params.numLayers_pos Nat.one_pos⟩

/-- `sum_{j > lay} h_j`, the index bits below layer `lay`. -/
def heightBelow (lay : Layer) : Nat := lowerHeight * (numLayers - 1 - lay.val)

/-- Keep the first 128 output bits, the low bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- The second 16 bytes of a hash output (bytes 16 to 31): the start of an odd chain, and the step of
the randomizer walk. -/
def upperHash (output : HashOutput) : Digest :=
  output.extractLsb' digestBits digestBits

/-- The half of a hash output that starts chain `n`: the first for even `n`, the second for odd `n`. -/
def hashHalf (n : Nat) (output : HashOutput) : Digest :=
  if n % 2 = 0 then truncateHash output else upperHash output

/-! ### The message digest: `DIGEST_BYTES` bytes from `⌈DIGEST_BYTES / 32⌉` calls

The digest is FIPS 205's `H_msg` output with the index first: `TB` bytes of the bottom layer's tree,
then `LB` bytes of its leaf, then `MD` bytes of FORS leaf indices. `TB + LB ≤ 5` since `h ≤ 28`
(`indexBytes_le`, `Scheme/DigestView.lean`; 5 for the layers 10 + 9 + 9, at most 4 for the other
configurations of `Main.lean`), so the index lies in the first call. -/

/-- `h_bottom`, the height of the bottom layer: `h` for a one-layer key, `lowerHeight` for a layered
one. The index is the bottom layer's tree, then its leaf. -/
def bottomHeight : Nat := layerHeight bottomLayer

/-- `MD = ⌈k a / 8⌉`, the bytes of the `k` leaf indices. -/
def forsMessageBytes : Nat := (forsTrees * forsHeight + 7) / 8

/-- `TB = ⌈(h - h_bottom) / 8⌉`, the bytes of the bottom layer's tree. -/
def treeIndexBytes : Nat := (totalHeight - bottomHeight + 7) / 8

/-- `LB = ⌈h_bottom / 8⌉`, the bytes of the bottom layer's leaf. -/
def leafIndexBytes : Nat := (bottomHeight + 7) / 8

/-- `DIGEST_BYTES = TB + LB + MD`. -/
def digestBytes : Nat := treeIndexBytes + leafIndexBytes + forsMessageBytes

/-- The digest's length in bits. -/
def messageDigestBits : Nat := 8 * digestBytes

/-- The number of digest calls: `⌈DIGEST_BYTES / 32⌉`. -/
def digestCalls : Nat := (digestBytes + 31) / 32

theorem forsMessageBytes_pos : 0 < forsMessageBytes := by
  have hk := Params.forsTrees_pos
  have ha := Params.forsHeight_ge
  unfold forsMessageBytes
  have : 1 ≤ forsTrees * forsHeight := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem digestCalls_pos : 0 < digestCalls := by
  have := forsMessageBytes_pos
  unfold digestCalls digestBytes
  omega

/-- A digest call. -/
abbrev DigestCall := Fin digestCalls

/-- The first digest call. -/
def firstCall : DigestCall := ⟨0, digestCalls_pos⟩

abbrev MessageDigest := BitVec messageDigestBits

/-- The outputs of the digest calls as one number: byte `j` of call `i` is byte `32 i + j`, the calls
`out_0 || out_1 || ...` in order. -/
def digestValue (outputs : DigestCall → HashOutput) : Nat :=
  ∑ call : DigestCall, (outputs call).toNat * 2 ^ (hashOutputBits * call.val)

/-- The first `DIGEST_BYTES` bytes of the concatenated calls. -/
def truncateMessageDigest (outputs : DigestCall → HashOutput) : MessageDigest :=
  BitVec.ofNat messageDigestBits (digestValue outputs)

/-- The FORS key of an instance: `T_k` of the `k` roots, 16 bytes, which the bottom WOTS+C key signs
like any root. -/
abbrev ForsKey := Digest

/-- `pk = (root, P)`. -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-- The WOTS+C signature and authentication path. -/
structure LayerSignature (lay : Layer) where
  counter : Counter
  chainValues : ChainIndex → Digest
  path : Fin (layerHeight lay) → Digest
deriving DecidableEq

/-- The opening of one FORS tree: the secret of the selected leaf and its `a` auth nodes. -/
structure TreeOpening where
  secret : Digest
  path : Fin forsHeight → Digest
deriving DecidableEq

/-- The randomizer, the FORS opening, and the WOTS+C signature with its path at every layer:
`16 + 16 k (a + 1) + (4 + 16 v) d + 16 h` bytes (`Layout.signature_size`). -/
structure Signature where
  randomness : Randomness
  fors : FTree → TreeOpening
  layers : (lay : Layer) → LayerSignature lay
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Serialize a bit vector into a fixed number of bytes, most significant byte first (FIPS 205's
`toByte`): the address words. -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  (bytesLE byteCount value).reverse

/-- The address of a hash call, FIPS 205's `ADRS`: the layer (counted from the bottom), the tree, the
type, and three words: the key pair, `word2` (a chain or a tree height) and `word3` (a chain step or
a node index). -/
structure TweakFields where
  layer : BitVec 32
  tree : BitVec 96
  type : BitVec 32
  keypair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 32 address bytes `layer || tree || type || keypair || word2 || word3`: the tree on 12 bytes,
every other field on 4, each most significant byte first (FIPS 205 §4.2). -/
def fieldBytes (fields : TweakFields) : HashInput :=
  bytesBE 4 fields.layer ++ bytesBE 12 fields.tree ++ bytesBE 4 fields.type ++
    bytesBE 4 fields.keypair ++ bytesBE 4 fields.word2 ++ bytesBE 4 fields.word3

/-- Convert the integer fields of an address outside the hypertree (layer, tree and key pair 0). -/
def globalFields (type word2 word3 : Nat) : TweakFields :=
  ⟨0, 0, BitVec.ofNat 32 type, 0, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The layer address of layer `lay`: the layers are counted from the bottom on the wire. -/
def layerAddress (lay : Layer) : Nat := numLayers - 1 - lay.val

/-- Convert the integer fields of an address in tree `tree` of layer `lay`. -/
def treeFields (type : Nat) (lay : Layer) (tree : TreeIndex) (keypair word2 word3 : Nat) : TweakFields :=
  ⟨BitVec.ofNat 32 (layerAddress lay), BitVec.ofNat 96 tree.val, BitVec.ofNat 32 type,
    BitVec.ofNat 32 keypair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

theorem layerHeight_le (lay : Layer) : layerHeight lay ≤ maxLayerHeight := by
  unfold layerHeight
  split
  · exact le_refl _
  · have h1 := Params.lower_le
    have h2 := Params.numLayers_pos
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-! ### FORS addresses -/

/-- `tau_0 = idx >> h_bottom`, the tree of the bottom layer whose WOTS+C key signs the key of
instance `idx`: FIPS 205's split of the index at the bottom layer (`0` for a one-layer key). -/
def instanceTree (index : Index) : TreeIndex :=
  ⟨index.val / 2 ^ layerHeight bottomLayer, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- `e_0 = idx mod 2^h_bottom`, the key pair (leaf) of that tree (`idx` itself for a one-layer key). -/
def instanceKeypair (index : Index) : LeafIndex :=
  ⟨index.val % 2 ^ layerHeight bottomLayer,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le bottomLayer))⟩

/-- An address of instance `idx`: layer 0 (the bottom layer), tree `tau_0`, key pair `e_0`. -/
def instanceFields (type : Nat) (index : Index) (word2 word3 : Nat) : TweakFields :=
  treeFields type bottomLayer (instanceTree index) (instanceKeypair index) word2 word3

/-- `κ 2^(a - z) + j`, the FORS tree index of node `j` at height `z` of tree `κ` (FIPS 205's
`word3` of a `FORS_TREE` address; a leaf is height 0). -/
def forsTreeIndex (κ : FTree) (height node : Nat) : Nat := κ.val * 2 ^ (forsHeight - height) + node

/-- The verification hash domains. Seed derivation uses `KeygenDomain`. A `forsNode` at `level` is the
node of FORS tree level `level + 1`, the root at `level = a - 1`; `forsRoots` is `T_k`. The digest
calls are not tweakable hashes (`messageDigestInput`). -/
inductive HashDomain where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex) (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Nat) (nodeIdx : Nat)
  | encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
  | forsRoots (index : Index)
deriving DecidableEq

/-- The address of a hash domain (FIPS 205 numbering):
* `WOTS_HASH = 0`, a chain step: key pair the leaf, `word2` the chain, `word3` the step (the position
  it leaves, `0 .. 2^w - 2`);
* `WOTS_PK = 1`, a one-time leaf: key pair the leaf;
* `TREE = 2`, a node of a layer's tree: `word2` its level (`1 ..`), `word3` its index;
* `FORS_TREE = 3`, a FORS leaf (height 0) or node: `word2` the height `z`, `word3` the tree index
  `κ 2^(a - z) + j`;
* `FORS_ROOTS = 4`, `T_k`;
* `WOTS_ENC = 7`, the WOTS+C encoding: key pair the leaf.
A hash of the hypertree carries its layer and its tree; a FORS hash carries the instance
(`instanceFields`). -/
def hashDomainFields : HashDomain → TweakFields
  | .chain lay tree leaf chainIdx step => treeFields 0 lay tree leaf chainIdx step
  | .leaf lay tree leaf => treeFields 1 lay tree leaf 0 0
  | .node lay tree level nodeIdx => treeFields 2 lay tree 0 level nodeIdx
  | .encoding lay tree leaf => treeFields 7 lay tree leaf 0 0
  | .forsLeaf index κ leaf => instanceFields 3 index 0 (forsTreeIndex κ 0 leaf.val)
  | .forsNode index κ level node =>
      instanceFields 3 index (level.val + 1) (forsTreeIndex κ (level.val + 1) node.val)
  | .forsRoots index => instanceFields 4 index 0 0

/-- The exact 32 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  fieldBytes (hashDomainFields domain)

/-- The random-oracle input `P || ADRS || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  bytesLE 16 parameter ++ tweakBytes domain ++ message

/-! ### The key, the randomizer and the digest: the inputs without an address -/

/-- The scheme's tag, the 11 ASCII bytes of `leanSPHINCS`: hashed before the seed, and the context of
the randomizer's framing. -/
def seedTag : HashInput := [108, 101, 97, 110, 83, 80, 72, 73, 78, 67, 83]

/-- `tag || S || domain` (44 bytes): the key's derivations from the seed `S`, `P` (`domain = 0`) and
`SK.prf` (`domain = 1`). -/
def seedHashInput (seed : MasterSeed) (domain : UInt8) : HashInput :=
  seedTag ++ bytesLE 32 seed ++ [domain]

/-- `M' = 0x00 || len(ctx) || ctx || m`, pure SLH-DSA's framing of the message (FIPS 205 Algorithms
22 and 24) with the tag as the context: 2 + 11 + 32 = 45 bytes. -/
def framedMessage (message : Message) : HashInput :=
  [0, 11] ++ seedTag ++ bytesLE 32 message

/-- `SK.prf || P || M'` (93 bytes): the randomizer of a message, FIPS 205's `PRF_msg` with
`opt_rand = P`. -/
def randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : HashInput :=
  bytesLE 32 prf ++ bytesLE 16 parameter ++ framedMessage message

/-- `P || root || m || BE32(call) || R` (84 bytes): one call of the message digest, FIPS 205's `H_msg`
in counter mode with the randomizer last. -/
def messageDigestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) : HashInput :=
  bytesLE 16 parameter ++ bytesLE 16 root ++ bytesLE 32 message ++
    bytesBE 4 (BitVec.ofNat 32 call.val) ++ bytesLE 16 randomness

/-- The pair of chains a chain of a one-time key belongs to. -/
def chainPair (chain : ChainIndex) : ChainPair :=
  ⟨chain.val / 2, by have h := chain.isLt; have := numChains_even; omega⟩

theorem two_pow_forsHeight : 2 ^ forsHeight = 2 * 2 ^ (forsHeight - 1) := by
  have := Params.forsHeight_ge
  rw [← pow_succ']
  congr 1
  omega

/-- The pair of sibling leaves a FORS leaf belongs to: `u = s / 2` for leaf `s`. -/
def leafPair (leaf : FLeaf) : FPair :=
  ⟨leaf.val / 2, by have := leaf.isLt; have := two_pow_forsHeight; omega⟩

/-- The pair of the leaves `2 node` and `2 node + 1` (mod `2^a`): the pair below the node `node` at
height 1. -/
def pairOfNat (node : Nat) : FPair :=
  ⟨node % 2 ^ (forsHeight - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The seed derivations (FIPS 205's `PRF`), one hash each: `ots` gives the starts of the chains
`2t` and `2t + 1` of the one-time key at a leaf, `fors` the secrets of the leaves `2u` and `2u + 1`
of tree `κ` of instance `idx` (the two halves of its 32 bytes), and `surrogate` a surrogate sibling
of the pruned top layer (its first 16 bytes). -/
inductive KeygenDomain where
  | ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (pair : ChainPair)
  | fors (index : Index) (κ : FTree) (pair : FPair)
  | surrogate (level : Fin maxLayerHeight)
deriving DecidableEq

/-- The addresses of the seed derivations: `WOTS_PRF = 5` (key pair the leaf, `word2 = 2t` the first
chain of the pair), `FORS_PRF = 6` (the instance, `word3` the tree index `κ 2^a + 2u` of the first
leaf of the pair), `SURROGATE = 11` (`word2` the level). -/
def keygenDomainFields : KeygenDomain → TweakFields
  | .ots lay tree leaf pair => treeFields 5 lay tree leaf (2 * pair.val) 0
  | .fors index κ pair => instanceFields 6 index 0 (forsTreeIndex κ 0 (2 * pair.val))
  | .surrogate level => globalFields 11 level 0

/-- `P || ADRS || S`, FIPS 205's `PRF(PK.seed, SK.seed, ADRS)` (80 bytes). -/
def keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : HashInput :=
  bytesLE 16 parameter ++ fieldBytes (keygenDomainFields domain) ++ bytesLE 32 seed

/-! ### The target-sum code

`v` chunks of `w` bits covering the 128 digest bits, read as FIPS 205's `base_2b(d, w, v)` (most
significant chunk of each byte first), and the code is the words of digit sum `T`: `base_2b(d, 2, 64)`
with `T = 128`, or `base_2b(d, 4, 32)` with `T = 301` for the compact code. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- Offset of a digit of `w` bits, a byte holding `8 / w` of them: chunk `i` is bits
`8 - w - w (i mod (8 / w))` and up of byte `i / (8 / w)` (the bytes of the digest are bits
`8 j .. 8 j + 7` of the little-endian bit vector), FIPS 205's `base_2b`. For two-bit digits that is
`8 (i / 4) + 6 - 2 (i mod 4)`, for four-bit digits `8 (i / 2) + 4 - 4 (i mod 2)`. -/
def digitOffset (i : ChainIndex) : Nat :=
  8 * (i.val / (8 / winternitzBits)) + (8 - winternitzBits) - winternitzBits * (i.val % (8 / winternitzBits))

/-- `x_i`, the `w` bits of the digest at the digit's offset. -/
def digestEncoding (digest : Digest) : Encoding :=
  fun i => (digest.extractLsb' (digitOffset i) winternitzBits).toFin

/-- A digest decodes exactly when its `v` digits reach the target sum. -/
def decodeDigest (digest : Digest) : Option Encoding :=
  if Valid (digestEncoding digest) then some (digestEncoding digest) else none

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and
signing. Hashing routines work in any monad with access to `HashSpec`. -/

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

namespace Concrete

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the random oracle `H`. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, tw, M) = Truncate_n(H(P || tw || M))`. -/
def tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-! ### The index -/

/-- `tau`, the tree of layer `lay` on the path of `idx`: the bits above the layer. -/
def treeIndexAt (index : Index) (lay : Layer) : TreeIndex :=
  ⟨index.val / 2 ^ (heightBelow lay + layerHeight lay),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- The tree below the leaf `leaf` of tree `tree` of layer `lay` (the tree that leaf's key signs the
root of), or at the bottom layer the FORS instance it signs the key of: `tree · 2^h_lay + leaf`. -/
def childTree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : TreeIndex :=
  ⟨(tree.val * 2 ^ layerHeight lay + leaf.val) % 2 ^ totalHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `e`, the leaf of that tree on the path of `idx`: the layer's bits of the index. -/
def leafIndexAt (index : Index) (lay : Layer) : LeafIndex :=
  ⟨index.val / 2 ^ heightBelow lay % 2 ^ layerHeight lay,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩

/-! ### The one-time signature -/

/-- A node index at level `0` read as a leaf index. -/
def leafOfNat (value : Nat) : LeafIndex :=
  ⟨value % 2 ^ maxLayerHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `steps` chain steps from position `start`: the step onto position `start + steps + 1` carries
step `start + steps` (`chain_tweak` with `to = start + steps + 1`). -/
def chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) : Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← chainWalk parameter lay tree leaf chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHash parameter (.chain lay tree leaf chainIdx ⟨start + steps, hstep⟩)
          (bytesLE 16 previous)
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `2^w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter lay tree leaf chainIdx digit.val (chainLength - 1 - digit.val) value

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap (bytesLE 16)

/-- The one-time leaf: the hash of the `v` chain ends (`wots_leaf_hash`). -/
def leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf lay tree leaf) (leafPayload endpoints)

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  bytesLE 16 left ++ bytesLE 16 right

/-- `root_0 || ... || root_{k-1}`, what `T_k` hashes: the roots of the `k` FORS trees. -/
def rootsPayload (roots : FTree → Digest) : HashInput :=
  (List.ofFn roots).flatMap (bytesLE 16)

/-- The message a layer's WOTS+C key signs, as bytes: the 16-byte FORS key at the bottom layer, the
16-byte root of the tree below at a layer above. -/
def rootPayload (root : Digest) : HashInput := bytesLE 16 root

/-- `Enc(P, e, M, c)`: hash the message, then the counter (big-endian), under the leaf's encoding
tweak, and decode. There is no message hash: the counter falls in the last block of this one
(`P || ADRS || M || BE32(c)`, 68 bytes, at every layer). -/
def encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) : m (Option Encoding) := do
  let digest ← tweakableHash parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 counter)
  return TargetSum.decodeDigest digest

/-- `Ots.leaf` (`wots_recover`): the verifier's leaf, or nothing if the counter does not encode the message. -/
def otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) : m (Option Digest) := do
  let some encoding ← encode parameter lay tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChain parameter lay tree leaf chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHash parameter lay tree leaf endpoints
  return some value

/-! ### The tree -/

/-- `Tree.fold` (`tree_fold`): fold a leaf and a path into the root. -/
def treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← treeFold parameter lay tree leaf path levels value
      let sibling := path levels
      let nodeIdx := leaf.val / 2 ^ (levels + 1)
      if leaf.val.testBit levels then
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHash parameter (.node lay tree (levels + 1) nodeIdx) (nodePayload current sibling)

/-! ### FORS -/

/-- A FORS leaf: the hash of its secret. -/
def forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) : m Digest :=
  tweakableHash parameter (.forsLeaf index κ leaf) (bytesLE 16 secret)

/-- Fold a FORS leaf and a path over `levels` levels. -/
def forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← forsFold parameter index κ leaf path levels value
      if hlevel : levels < forsHeight then
        let sibling := path ⟨levels, hlevel⟩
        let node : FLeaf := ⟨leaf.val / 2 ^ (levels + 1),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩
        if leaf.val.testBit levels then
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload sibling current)
        else
          tweakableHash parameter (.forsNode index κ ⟨levels, hlevel⟩ node) (nodePayload current sibling)
      else
        pure 0

/-- The root's level as a `forsNode` level (`a - 1`: tree level `a`). -/
def rootLevel : FLevel := ⟨forsHeight - 1, by have := Params.forsHeight_ge; omega⟩

/-- The root of a FORS tree that an opening reaches: the leaf hash of the secret, folded through
all `a` auth nodes. -/
def treeRecover (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) : m Digest := do
  let value ← forsLeafHash parameter index κ leaf opening.secret
  forsFold parameter index κ leaf opening.path forsHeight value

/-- `T_k`: the FORS key of instance `idx`, the hash of its `k` roots (`FORS_ROOTS`). -/
def forsRootsHash (parameter : PublicParameter) (index : Index) (roots : FTree → Digest) : m ForsKey :=
  tweakableHash parameter (.forsRoots index) (rootsPayload roots)

/-- `Fts.recover` (FIPS 205's `fors_pkFromSig`): the FORS key an opening reaches, `T_k` of the `k`
roots it reaches. -/
def forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) : m ForsKey := do
  let roots ← sequenceFin fun κ => treeRecover parameter index κ (leaves κ) (opening κ)
  forsRootsHash parameter index roots

/-! ### The message digest -/

/-- One untruncated digest call, `H(P || root || m || BE32(call) || R)`. -/
def messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) : m HashOutput :=
  oracleHash (messageDigestInput parameter root message randomness call)

/-- `Digest(R, P, root, m)` (`H_msg`): the calls, concatenated and cut to `DIGEST_BYTES` bytes. -/
def messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : m MessageDigest := do
  let outputs ← sequenceFin fun call => messageDigestCall parameter root message randomness call
  return truncateMessageDigest outputs

/-- Byte `i` of the digest. -/
def digestByte (digest : MessageDigest) (i : Nat) : Nat := digest.toNat / 2 ^ (8 * i) % 256

/-- The big-endian integer of the `count` digest bytes from byte `start` (FIPS 205's `toInt`): byte
`start + count - 1 - i` is its digit `i` in base 256. -/
def digestInt (digest : MessageDigest) (start count : Nat) : Nat :=
  ∑ i : Fin count, digestByte digest (start + (count - 1 - i.val)) * 256 ^ i.val

/-- The bottom layer's tree: the first `TB` bytes, a big-endian integer cut to `h - h_bottom` bits. -/
def digestTree (digest : MessageDigest) : Nat :=
  digestInt digest 0 treeIndexBytes % 2 ^ (totalHeight - bottomHeight)

/-- The bottom layer's leaf: the `LB` bytes after the tree, a big-endian integer cut to `h_bottom`
bits. -/
def digestKeypair (digest : MessageDigest) : Nat :=
  digestInt digest treeIndexBytes leafIndexBytes % 2 ^ bottomHeight

/-- The leaf indices of a digest (FIPS 205's `base_2b(md, a, k)`): the leaf of tree `κ` is bits
`a κ .. a κ + a - 1` of the `MD` bytes after the index, most significant bit first. -/
def digestLeaves (digest : MessageDigest) : FTree → FLeaf := fun κ =>
  ⟨digestInt digest (treeIndexBytes + leafIndexBytes) forsMessageBytes /
      2 ^ (8 * forsMessageBytes - forsHeight * (κ.val + 1)) % 2 ^ forsHeight,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem bottomHeight_le : bottomHeight ≤ totalHeight :=
  (layerHeight_le bottomLayer).trans (Nat.sub_le _ _)

/-- `idx = tree · 2^h_bottom + leaf` (FIPS 205's split of the index). -/
def digestIndex (digest : MessageDigest) : Index :=
  ⟨digestTree digest * 2 ^ bottomHeight + digestKeypair digest, by
    have ht : digestTree digest < 2 ^ (totalHeight - bottomHeight) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hk : digestKeypair digest < 2 ^ bottomHeight := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsplit : (2 : Nat) ^ totalHeight = 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight := by
      rw [← pow_add, Nat.sub_add_cancel bottomHeight_le]
    rw [hsplit]
    calc digestTree digest * 2 ^ bottomHeight + digestKeypair digest
        < digestTree digest * 2 ^ bottomHeight + 2 ^ bottomHeight := by omega
      _ = (digestTree digest + 1) * 2 ^ bottomHeight := by ring
      _ ≤ 2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)⟩

/-- The index the first digest call selects, its first `TB + LB` bytes: the index of every digest
whose first call it is (`digestIndex_truncate`). -/
def blockIndex (first : HashOutput) : Index :=
  digestIndex (BitVec.ofNat messageDigestBits first.toNat)

/-! ### Verification -/

/-- Read a layer's path, returning zero outside its height. -/
def signaturePath (signature : Signature) (lay : Layer) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then (signature.layers lay).path ⟨level, hlevel⟩ else 0

/-- The walk up the layers: `remaining + 1` enters at layer `remaining`, whose WOTS+C key signs
`message` (the FORS key at the bottom layer, the root of the tree below above it, 16 bytes each); the
fold of the top layer is the value compared against the public root. -/
def verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    Nat → HashInput → m (Option Digest)
  | 0, _ => pure none
  | remaining + 1, message => do
      if hlayer : remaining < numLayers then
        let lay : Layer := ⟨remaining, hlayer⟩
        let tree := treeIndexAt index lay
        let leaf := leafIndexAt index lay
        let part := signature.layers lay
        let some value ← otsLeaf parameter lay tree leaf message part.counter part.chainValues
          | return none
        let root ← treeFold parameter lay tree leaf (signaturePath signature lay) (layerHeight lay) value
        if remaining = 0 then
          return some root
        else
          verifyLayers parameter index signature remaining (rootPayload root)
      else
        pure none

/-- `Ver(pk, m, sigma)`: recompute the digest, recover the FORS key (the `k` roots and `T_k`), walk the
layers (recover the one-time leaf, fold the path) and compare with the root. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let digest ← messageDigest publicKey.parameter publicKey.root message signature.randomness
  let index := digestIndex digest
  let forsKey ← forsRecover publicKey.parameter index (digestLeaves digest) signature.fors
  let some root ← verifyLayers publicKey.parameter index signature numLayers (rootPayload forsKey)
    | return false
  return decide (root = publicKey.root)

/-! ### Signing -/

/-- The top layer holds one tree, at index `0`. -/
def rootTree : TreeIndex := ⟨0, Nat.two_pow_pos _⟩

/-- Run the `n` computations from index `0` up, stopping on the first failure. -/
def sequenceDep : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → m (Option (α i))) → m (Option ((i : Fin n) → α i))
  | 0, _, _ => pure (some fun i => Fin.elim0 i)
  | _ + 1, α, computation => do
      let some head ← computation 0 | return none
      let some tail ← sequenceDep (α := fun i => α i.succ) fun i => computation i.succ | return none
      return some (Fin.cases head tail)

/-- Run the layers from the top down, stopping on failure. -/
def sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → m (Option (α lay))) : m (Option ((lay : Layer) → α lay)) :=
  sequenceDep computation

attribute [irreducible] verify

end Concrete

/-! ### Pruning -/

section Pruning

/-- `s`, the kept subtree of the top layer: the low `h - b` bits of `P`, read as a little-endian
number (`0` for a full or a layered key). -/
def subtreePosition (parameter : PublicParameter) : Nat :=
  parameter.toNat % 2 ^ (totalHeight - subtreeHeight)

/-- The kept instances are `s * 2^b .. (s + 1) * 2^b` (`XmssTree::contains` on the top layer's
leaf `idx >> heightBelow topLayer`). -/
def Landed (parameter : PublicParameter) (index : Index) : Prop :=
  index.val / 2 ^ subtreeHeight = subtreePosition parameter

instance (parameter : PublicParameter) (index : Index) : Decidable (Landed parameter index) :=
  inferInstanceAs (Decidable (index.val / 2 ^ subtreeHeight = subtreePosition parameter))

/-- The height of the kept part of a layer's tree: `b - heightBelow topLayer` at the top layer, the
whole tree below it. -/
def keptHeight (lay : Layer) : Nat := if lay.val = 0 then subtreeHeight - heightBelow lay else layerHeight lay

/-- The position of the kept part among the nodes of level `keptHeight`: `s` at the top layer, `0`
below it. -/
def keptPosition (parameter : PublicParameter) (lay : Layer) : Nat :=
  if lay.val = 0 then subtreePosition parameter else 0

end Pruning

/-- One seed derivation (FIPS 205's `PRF`), its first 16 bytes: a surrogate. -/
def deriveKey {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) : m Digest := do
  return truncateHash (← Concrete.oracleHash (keygenHashInput parameter domain seed))

/-- One seed derivation, all 32 bytes: the starts of two chains of a one-time key, or the secrets of
two sibling FORS leaves, are its two halves. -/
def deriveOutput {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) : m HashOutput :=
  Concrete.oracleHash (keygenHashInput parameter domain seed)

/-- `P = Trunc16(H(tag || S || 0))`, the public parameter (FIPS 205's `PK.seed`). -/
def deriveParameter {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (seed : MasterSeed) : m PublicParameter := do
  return truncateHash (← Concrete.oracleHash (seedHashInput seed 0))

/-- `SK.prf = H(tag || S || 1)`, all 32 bytes: the secret key of the randomizer. -/
def derivePrf {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (seed : MasterSeed) : m HashOutput :=
  Concrete.oracleHash (seedHashInput seed 1)

/-- The step of a randomizer walk: its lowest bit is set, so the walk `R0 + i * step` does not come
back before `2^128` attempts. -/
def walkStep (half : Randomness) : Randomness := half ||| 1#digestBits

/-- One hash per message, `PRF_msg(SK.prf, P, M')`: its first 16 bytes are the base randomizer `R0`
(leanVM's randomizer), its last 16 bytes give the step of the walk. -/
def deriveRandomizer {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) : m (Randomness × Randomness) := do
  let output ← Concrete.oracleHash (randomizerHashInput prf parameter message)
  return (truncateHash output, walkStep (upperHash output))

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

open Concrete

/-- The seed `S` (FIPS 205's `SK.seed`), with what key generation derives from it: the public
parameter, the root and `SK.prf`. -/
structure SecretKey where
  seed : MasterSeed
  parameter : PublicParameter
  root : Digest
  prf : HashOutput

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- `wots_secrets`: the starts of the `v` chains of the one-time key at a leaf, from `v / 2` seed
derivations. Chains `2t` and `2t + 1` start at the two halves of derivation `t`. -/
def otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let outputs ← sequenceFin fun pair : ChainPair => deriveOutput parameter (.ots lay tree leaf pair) seed
  return fun chainIdx => hashHalf chainIdx.val (outputs (chainPair chainIdx))

def oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) : m (ChainIndex → Digest) := do
  let secrets ← otsSecrets parameter lay tree leaf seed
  sequenceFin fun chainIdx =>
    chainWalk parameter lay tree leaf chainIdx 0 (chainLength - 1) (secrets chainIdx)

def otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    Nat → Nat → m (Option (Counter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets parameter lay tree leaf seed
          let values ← sequenceFin fun chainIdx =>
            chainWalk parameter lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom parameter lay tree leaf seed message attempts (counter + 1)

/-- `wots_sign`: the least admissible counter, then the opened chain values. -/
def otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (message : HashInput) :
    m (Option (Counter × (ChainIndex → Digest))) :=
  otsSignFrom parameter lay tree leaf seed message encodingAttemptLimit 0

/-- A node of the tree, computed from the one-time keys below it. -/
def treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Nat → Nat → m Digest
  | 0, nodeIdx => do
      let leaf := leafOfNat nodeIdx
      let endpoints ← oneTimePublicKey parameter lay tree leaf seed
      leafHash parameter lay tree leaf endpoints
  | level + 1, nodeIdx => do
      let left ← treeNode parameter lay tree seed level (2 * nodeIdx)
      let right ← treeNode parameter lay tree seed level (2 * nodeIdx + 1)
      tweakableHash parameter (.node lay tree (level + 1) nodeIdx) (nodePayload left right)

/-- The surrogate sibling at `level >= b`, derived from the seed (`SURROGATE`). Honest calls
have `level < h`. -/
def surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) : m Digest :=
  if hlevel : level < maxLayerHeight then deriveKey parameter (.surrogate ⟨level, hlevel⟩) seed else pure 0

/-- The node at level `k + steps` above the kept part (`k = keptHeight lay`): its root folded with
the first `steps` surrogates (`XmssTree::from_leaves`). -/
def spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) :
    Nat → m Digest
  | 0 => treeNode parameter lay tree seed (keptHeight lay) (keptPosition parameter lay)
  | steps + 1 => do
      let below ← spineNode parameter lay tree seed steps
      let sibling ← surrogate parameter seed (keptHeight lay + steps)
      let nodeIdx := keptPosition parameter lay / 2 ^ steps
      if nodeIdx.testBit 0 then
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload sibling below)
      else
        tweakableHash parameter (.node lay tree (keptHeight lay + steps + 1) (nodeIdx / 2))
          (nodePayload below sibling)

/-- The root of a layer's tree: the spine's top (the whole tree's root below the top layer). -/
def treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : m Digest :=
  spineNode parameter lay tree seed (layerHeight lay - keptHeight lay)

/-- The authentication path of a kept leaf (`XmssTree::path`): nodes of the kept part below level
`keptHeight`, surrogates from that level on. -/
def treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) : m (Fin (layerHeight lay) → Digest) :=
  sequenceFin fun level =>
    if level.val < keptHeight lay then
      treeNode parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
    else
      surrogate parameter seed level.val

end Seeded

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- The secret of one FORS leaf (FIPS 205's `fors_skGen`, two per derivation): the half of its
parity of the derivation of its pair of sibling leaves, the first 16 bytes for leaf `2u`, the last 16
for leaf `2u + 1`. -/
def forsSecret (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m Digest := do
  let output ← deriveOutput parameter (.fors index κ (leafPair leaf)) seed
  return hashHalf leaf.val output

/-- A node of a FORS tree at tree level `level` (FIPS 205's `fors_node`): a leaf hashes its secret,
and a node at height 1 derives the secrets of its two leaves once, from the derivation of their
pair. -/
def forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    Nat → Nat → m Digest
  | 0, node => do
      let leaf : FLeaf := ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let secret ← forsSecret parameter index κ leaf seed
      forsLeafHash parameter index κ leaf secret
  | 1, node => do
      let output ← deriveOutput parameter (.fors index κ (pairOfNat node)) seed
      let left ← forsLeafHash parameter index κ
        ⟨2 * node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (truncateHash output)
      let right ← forsLeafHash parameter index κ
        ⟨(2 * node + 1) % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (upperHash output)
      if hlevel : 0 < forsHeight then
        tweakableHash parameter (.forsNode index κ ⟨0, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (nodePayload left right)
      else
        pure 0
  | level + 2, node => do
      let left ← forsNode parameter index κ seed (level + 1) (2 * node)
      let right ← forsNode parameter index κ seed (level + 1) (2 * node + 1)
      if hlevel : level + 1 < forsHeight then
        tweakableHash parameter (.forsNode index κ ⟨level + 1, hlevel⟩
          ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (nodePayload left right)
      else
        pure 0

/-- The FORS key of instance `idx` (FIPS 205's `fors_pkGen`): the root of every tree, then `T_k`. -/
def forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) : m ForsKey := do
  let roots ← sequenceFin fun κ => forsNode parameter index κ seed forsHeight 0
  forsRootsHash parameter index roots

/-- The sibling leaf `s xor 1` of a FORS leaf `s`: the other leaf of its pair. -/
def siblingLeaf (leaf : FLeaf) : FLeaf :=
  ⟨Nat.xor leaf.val 1 % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The opening of one tree at a leaf (FIPS 205's `fors_sign`): the secret and the sibling at every
height `0 .. a - 1`, the last one the other child of the root. One derivation gives the secret and
its sibling's, whose hash is the sibling at height 0. -/
def treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m TreeOpening := do
  let output ← deriveOutput parameter (.fors index κ (leafPair leaf)) seed
  let sibling ← forsLeafHash parameter index κ (siblingLeaf leaf)
    (hashHalf (siblingLeaf leaf).val output)
  let path ← sequenceFin fun level : Fin forsHeight =>
    if level.val = 0 then pure sibling
    else forsNode parameter index κ seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
  return ⟨hashHalf leaf.val output, path⟩

/-- `Fts.sign`: the opening of every tree. -/
def forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) : m (FTree → TreeOpening) :=
  sequenceFin fun κ => treeOpen parameter index κ (leaves κ) seed

/-- `Gen` from the seed `S` (the Rust crate's `key_gen_from_sk_seed`; its `key_gen` first hashes the
configuration and the user's seed into `S`, the configured seed, a step outside this model): derive
the public parameter, which places the kept subtree, and `SK.prf`, then build the root of the top
layer. -/
def keygenFromSeed (seed : MasterSeed) : OracleComp HashSpec (PublicKey × SecretKey) := do
  let parameter ← deriveParameter seed
  let prf ← derivePrf seed
  let root ← treeRoot parameter topLayer rootTree seed
  return (⟨root, parameter⟩, ⟨seed, parameter, root, prf⟩)

/-- One grinding attempt: the first digest call of the randomizer, which holds the index, and the
index if it lands. -/
def signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    m (Option Index) := do
  let first ← messageDigestCall secretKey.parameter secretKey.root message randomness firstCall
  if Landed secretKey.parameter (blockIndex first) then
    return some (blockIndex first)
  else
    return none

/-- What the WOTS+C key at leaf `leaf` of tree `tree` of layer `lay` signs: the root of the tree
below it, or the FORS key of its instance at the bottom layer. -/
def keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) : m HashInput :=
  if hbelow : lay.val + 1 < numLayers then do
    let root ← treeRoot parameter ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf) seed
    return rootPayload root
  else do
    let key ← forsKey parameter (childTree lay tree leaf) seed
    return rootPayload key

/-- What the WOTS+C key of layer `lay` on the path of `idx` signs. -/
def layerMessage (secretKey : SecretKey) (index : Index) (lay : Layer) : m HashInput :=
  keyMessage secretKey.parameter secretKey.seed lay (treeIndexAt index lay) (leafIndexAt index lay)

def signLayer (secretKey : SecretKey) (index : Index) (lay : Layer) : m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let message ← layerMessage secretKey index lay
  let some (counter, values) ← otsSign secretKey.parameter lay tree leaf secretKey.seed message
    | return none
  let path ← treePath secretKey.parameter lay tree secretKey.seed leaf
  return some ⟨counter, values, path⟩

/-- Try `randomness, randomness + step, randomness + 2 step, ...`, stopping at the first that lands
in the kept subtree. -/
def signDigestLoop (secretKey : SecretKey) (message : Message) (step : Randomness) : Nat → Randomness →
    m (Option (Randomness × Index))
  | 0, _ => pure none
  | attempts + 1, randomness => do
      match ← signAttempt secretKey message randomness with
      | some index => return some (randomness, index)
      | none => signDigestLoop secretKey message step attempts (randomness + step)

/-- `Sign`: derive the randomizer base `R0` and the step `delta` of the message (one hash of `SK.prf`),
scan `R0, R0 + delta, ...` into the kept subtree (a key that keeps every index signs with `R0`),
compute the digest, open FORS, and at every layer sign the message of the layer below (the FORS key at
the bottom) with WOTS+C and attach the path. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let walk ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message walk.2 digestAttemptLimit walk.1
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let some layers ← sequenceLayers (fun lay => signLayer secretKey index lay) | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

/-! ### The compact shapes

The constructors of the compact code accept the shapes of the site's compact parameter set: pruned
keys with FORS trees of height 13, and three layers `10 + 8 + 8` and `12 + 8 + 8` with trees of
height 11. -/

example : Params := Params.compactPruned (h := 22) (b := 12) (k := 13) (a := 13) (N := 39_830)
example : Params := Params.compactPruned (h := 28) (b := 28) (k := 16) (a := 13) (N := 7_116_000_000)
example : Params := Params.compactLayered (h := 26) (d := 3) (ℓ := 8) (k := 13) (a := 11) (N := 17_950_000)
example : Params :=
  Params.compactLayered (h := 28) (d := 3) (ℓ := 8) (k := 21) (a := 11) (N := 6_122_000_000)

end FORS
