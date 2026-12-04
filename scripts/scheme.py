#!/usr/bin/env python3
"""Sizes and compression counts of the leanSphincs candidate in its configurations (leanSPHINCS.tex).

Three toggles: the lifetime (about 2^24, 2^26, ..., 2^32 signatures), the shape (pruned: one tree of height
h = log2(lifetime) - 4 of which the key builds a kept subtree of 2^b leaves, b = h being the full key, the
signer grinding the randomizer into it; layered: a hypertree of height 24 to 28 whose key builds the top layer
only, UNIFORM) and the hash. The few-time signature (FTS) is FORS. Every call hashes P (16 B, FIPS 205's
PK.seed) || address || payload after FIPS 205 (SLH-DSA), the address being FIPS 205's, whole (ADRS, 32 B) or
compressed (ADRSc, 22 B):

  Keccak-256  FIPS 205's SHAKE instance (Keccak-256 for SHAKE256): P || ADRS inline; l bytes cost
              floor(l / 136) + 1 Keccak-f permutations.
  SHA-256     FIPS 205's SHA2 instance: P alone in a zero-padded 64-byte block, compressed once per key, then
              ADRSc; the l bytes after the block cost ceil((l + 9) / 64) compressions (the 0x80 byte and the
              8-byte length), so a node, ADRSc || left || right, is one block.
  BLAKE2s     no FIPS 205 instance; the SHA2 instance's layout: P in a cached block, then ADRSc; l bytes after
              it cost ceil(l / 64) compressions (no padding byte).

The digest is FIPS 205's H_msg in counter mode with the randomizer last and the index first: every call is
P || root || m || BE32(i) || R, whose first 64 bytes are one SHA-256/BLAKE2s block absorbed once per message,
and the index lies in call 0, so a grinding attempt costs one compression with every hash. The WOTS+C encoding
ends with its counter: a counter costs one compression, with every hash. One derivation gives two secrets (the two
halves of its output): two WOTS+C chain starts, or the secrets of two sibling FORS leaves.

The lifetimes are the ones proved in Lean (the PARAMS and LAYERED tables of
formal/sphincs/scripts/fors_certificates.py) and, for comparison, the cover attack they are measured against
(ATTACK); the site also shows the limits proved at 100 bits (PARAMS_BITS). The sizes and verification costs
are also pinned by the Rust tests (crates/sphincs, `Config::verify_compressions`).

The FTS is FIPS 205's FORS, as in leanVM's leanSPHINCS: k trees of height a hashed up to their roots, which T_k
compresses into the 16-byte FORS key that the bottom WOTS+C key signs. k = 24, a = 10 for every pruned key,
the fewest trees whose proved limit for the full key still reaches 2^(h+4) signatures, so that verification
does not depend on the pruning. A layered key is at least 24 high: at 2^24 and 2^26 signatures its instances
are used fewer times, and it takes a lighter FORS (UNIFORM): 19x9 and 23x9.
"""

import argparse
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "formal", "sphincs", "scripts"))
import fors_certificates as vc
from fors_security import forgery_bits_exact

N = 16  # bytes per hash value
P_LEN, ADRS, ADRSC = 16, 32, 22  # FIPS 205's PK.seed, address and compressed address
LIFETIMES = (24, 26, 28, 30, 32)  # log2 of the nominal lifetime
HEIGHTS = (20, 22, 24, 26, 28)  # the pruned key of each lifetime: h = L - 4
LAYERED = {24: (10, 7, 7), 26: (10, 8, 8), 28: (10, 9, 9)}  # top layer first
PRUNED = (8, 10, 12, 13, 14, 20)  # kept subtree heights b < h with a certificate, besides b = h
# The layered key of each lifetime: (height, FORS (k, a)).
UNIFORM = {24: (24, (19, 9)), 26: (24, (23, 9)), 28: (24, (24, 10)), 30: (26, (24, 10)), 32: (28, (24, 10))}


class Hash:
    def __init__(self, name, block, inline_p, padding):
        self.name, self.block, self.inline_p, self.padding = name, block, inline_p, padding
        self.prefix = P_LEN + ADRS if inline_p else ADRSC  # hashed per call before the payload
        self.per_key = 0 if inline_p else 1  # the block of P of SHA-256 and BLAKE2s

    def cost(self, length):
        """Compressions of `length` bytes after the cached part."""
        if self.name == "Keccak-256":
            return length // self.block + 1
        return max(1, -(-(length + self.padding) // self.block))

    def call(self, payload):
        return self.cost(self.prefix + payload)

    def midstate(self, fixed, tail):
        """(whole blocks of prefix || fixed, absorbed once; cost of the rest with each tail): the WOTS+C
        encoding, a 16-byte message then the 4-byte counter, whose tail never straddles two blocks."""
        n = self.prefix + fixed
        assert self.cost(n % self.block + tail) == 1
        return n // self.block, self.cost(n % self.block + tail)


HASHES = [Hash("Keccak-256", 136, True, 0), Hash("BLAKE2s", 64, False, 0), Hash("SHA-256", 64, False, 9)]

# WOTS+C: 64 chains of length 4, target sum 128.
V, Q, T = 64, 4, 128
LAYER_BYTES = 4 + V * N  # counter and chain values; the path adds h_l nodes


def n_sum(v, q, s):
    """Number of v-tuples in [0, q-1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


ALPHA = n_sum(V, Q, T) / Q**V  # probability that a counter gives sum T


class Variant:
    """A parameter set: the WOTS+C code (v chains of length q, target sum t), the uniform key of each lifetime
    (its layers, top first, and FORS (k, a)), the pruned key of each lifetime (its height and
    its FORS shape), and the hashes it is defined with."""

    def __init__(self, name, v, q, t, uniform, pruned_height, pruned_fors, hashes):
        self.name, self.v, self.q, self.t, self.uniform = name, v, q, t, uniform
        self.pruned_height, self.pruned_fors, self.hashes = pruned_height, pruned_fors, hashes
        self.alpha = n_sum(v, q, t) / q**v          # probability that a counter gives sum t
        self.layer_bytes = 4 + v * N                # counter and chain values; the path adds h_l nodes



# Signer-friendly: today's parameters, proved in Lean.
SIGNER = Variant("signer", V, Q, T, {L: (LAYERED[h], ka) for L, (h, ka) in UNIFORM.items()}, lambda L: L - 4,
                 lambda L: (24, 10), ("Keccak-256", "BLAKE2s", "SHA-256"))
# Compact: sized for the EVM after Glamsterdam (EIP-7976: a transaction pays at least 64 gas per calldata byte),
# where signature bytes cost more than verifier hashes. The search (cover model with a 20% margin, then the
# certificate generator, COMPACT_BITS127; gas as in site_data) is over the chain length, the target sum, the layers and the FORS shape, for a Ledger
# signing in a minute (350K hashes) and generating a uniform key in at most 10, with trees at most 28 high as the
# signer-friendly ones (so that a host can still grind onto a prepared instance), and no proof of work on the
# digest (FORS+C), which that grinding could not afford. Chains of length 16 are FIPS 205's and fit the 128-bit
# digest (32 chains). Against chains of length 8, each with its best shape, they cost 4 to 11% less under the
# calldata floor and 5 to 11% more above it; chains of length 32 save 2 to 6% more under the floor for 6 to 29%
# more above it. Target sum 301: about 1,000 counter tries per layer. A uniform key
# has FORS trees of height 11 under layers of 8. A pruned key is one tree two levels taller than a
# signer-friendly one (at most 28), with 13 FORS trees of height 13: the smallest whose full key reaches the
# lifetime with the margin. A shorter tree gives a signer that keeps a small subtree fewer landing bits: a Ledger
# keeping 2^12 leaves lasts about 39,000 signatures at 2^24 (55,000 at 2^28). At 2^32 the tree stays 28 high, so
# an instance signs 16 times and the keys take more FORS trees of the same heights: 21 of height 11 for a uniform
# key, 16 of height 13 for a pruned one (a Ledger signs in a little over the minute). Not proved in Lean.
COMPACT = Variant("compact", 32, 16, 301,
                  {24: ((10, 8, 8), (13, 11)), 26: ((12, 8, 8), (13, 11)), 28: ((12, 8, 8), (15, 11)),
                   30: ((12, 8, 8), (17, 11)), 32: ((12, 8, 8), (21, 11))},
                  lambda L: min(L - 2, 28), lambda L: (16, 13) if L == 32 else (13, 13),
                  ("Keccak-256",))
VARIANTS = (SIGNER, COMPACT)
# The EVM after Glamsterdam. A transaction that sends no ETH has a base of 15,000 gas (EIP-2780) and pays at
# least 64 gas per calldata byte (the floor of EIP-7976), else 16 gas per non-zero byte, 4 per zero byte, and its
# execution. The execution of one verification is measured: evm/gas.json, the gas of a call to the verifier of
# each configuration (inline assembly, generated and tested by evm/gen.py, run with Foundry). The calldata is the
# ABI-encoded call verify(pk, m, sig): 132 bytes, then the signature padded to 32 bytes. Its zero bytes: 61 in
# the offset and the length, the padding, the two high bytes of each WOTS+C counter, and 1 in 256 of the rest.
GAS_BASE, GAS_FLOOR_BYTE, GAS_BYTE, GAS_ZERO_BYTE = 15_000, 64, 16, 4


def evm_gas(var, L, shape, nbytes, calls, d):
    """What a signature of `d` layers costs on the EVM: `floor`, the least a transaction carrying it pays (base
    included); `execution`, of one verification (measured); `above`, what it adds to a transaction over the
    floor (its calldata and its verification, no base); `threshold`, the execution the rest of the transaction
    may add before the floor stops applying."""
    import json
    name = var.name.capitalize() + ("P" if shape == "pruned" else "U") + str(L)
    measured = json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))["verifiers"][name]
    calldata = 132 + -(-nbytes // 32) * 32
    assert (measured["signature_bytes"], measured["calldata_bytes"], measured["hash_calls"]) == (nbytes, calldata, calls), name
    zeros = 61 + (calldata - 132 - nbytes) + 2 * d + (nbytes - 4 * d) // 256
    execution = measured["execution_gas"]
    floor = GAS_BASE + GAS_FLOOR_BYTE * calldata
    above = GAS_BYTE * (calldata - zeros) + GAS_ZERO_BYTE * zeros + execution
    return dict(floor=floor, above=above, execution=execution, threshold=floor - GAS_BASE - above)


def layers(h, shape):
    """Layer heights of a signer-friendly key, top first."""
    return LAYERED[h] if shape == "layered" else (h,)


def kept(h, shape, b):
    return LAYERED[h][0] if shape == "layered" else b


def fors_log2_lifetime(h, b, a, k, level=127):
    """log2 of the FORS cover lifetime of a key keeping 2^b of 2^h instances: the signatures spread over the
    2^b instances, and a forger's digest must also land in the kept subtree (probability 2^(b - h))."""
    def ok(log2_q):
        return min(8 * N, (h - b) + forgery_bits_exact(log2_q, b, a, k)) >= level
    if not ok(0):
        return None
    lo, hi = 0.0, b + 14.0
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


FORS_HEIGHT = 10
FORS_TREES = 24


def fors(h, shape, b):
    """(k, a) of the FORS FTS of a pruned key, and of the layered keys from 2^28 on (UNIFORM has the others)."""
    return FORS_TREES, FORS_HEIGHT


def size(h, shape, ka, var=SIGNER, lay=None):
    """Signature bytes; `lay` the layers of a uniform key (those of the signer-friendly key by default)."""
    k, a = ka
    return 16 + k * (1 + a) * N + len(lay or layers(h, shape)) * var.layer_bytes + h * N


class Costs:
    """Per-call and per-component compressions of one hash, with a FORS of k trees of height a (`fts`), for a
    parameter set `var` and, for a uniform key, its layers `lay` (top first; those of the signer-friendly key of
    its height by default)."""

    def __init__(self, H, fts, var=SIGNER, lay=None):
        c = H.call
        self.H, self.fts, self.var, self.lay = H, fts, var, lay
        V, Q = var.v, var.q
        self.derive, self.step, self.node = c(32), c(N), c(2 * N)
        self.wots_pk = c(V * N)
        # after leanVM's: PRF_msg over SK.prf || PK.seed || M' (93 bytes), PK.seed and SK.prf hashed from
        # SK.seed (44 bytes each); H_msg in 84-byte calls PK.seed || PK.root || M || BE32(i) || R, whose first
        # 64 bytes are absorbed once per message (one SHA-256/BLAKE2s block), then one compression per call;
        # one derivation per two WOTS+C chains (and per two sibling FORS leaves, fts_sign)
        self.rnd = H.cost(93)
        self.digest_state, self.digest = 64 // H.block, H.cost(64 % H.block + 20)
        self.wots_derive = V // 2 * self.derive
        self.keys = H.per_key + 2 * H.cost(44)
        self.leaf = self.wots_derive + V * (Q - 1) * self.step + self.wots_pk
        # FIPS 205's FORS: k trees hashed up to their roots, then T_k over the k roots, the 16-byte key
        k, a = fts
        self.roots = c(k * N)
        # one derivation per two sibling leaves (the two halves of its output)
        self.fts_sign = k * (2 ** (a - 1) * self.derive + 2**a * self.step + (2**a - 1) * self.node) + self.roots
        self.fts_verify = k * (self.step + a * self.node) + self.roots

    def layers(self, h, shape):
        """Layer heights, top first."""
        return (self.lay or LAYERED[h]) if shape == "layered" else (h,)

    def kept(self, h, shape, b):
        return self.layers(h, shape)[0] if shape == "layered" else b

    def fors_digest_bytes(self, h, shape):
        """FIPS 205's fields (its Algorithm 19), the index first: the tree and the leaf of the bottom layer, then
        the FORS leaves, each in whole bytes; (the bytes, the bytes of the index)."""
        k, a = self.fts
        hb = self.layers(h, shape)[-1]
        index = -(-(h - hb) // 8) + -(-hb // 8)
        return index + -(-(k * a) // 8), index

    def digest_calls(self, h, shape):
        """Hash calls of the digest, 32 of its bytes per call."""
        return -(-self.fors_digest_bytes(h, shape)[0] // 32)

    def grind_attempt(self, h, shape):
        """Compressions of one grinding attempt: call 0, which holds the index, after the block absorbed once."""
        assert self.fors_digest_bytes(h, shape)[1] <= 32
        return self.digest

    def encoding(self):
        """(verifier's cost, signer's whole blocks absorbed once, cost of one counter) of the WOTS+C encoding of
        what a WOTS+C key signs: the FORS key or a root, N bytes."""
        fixed, per = self.H.midstate(N, 4)
        return self.H.call(N + 4), fixed, per

    def verify(self, h, shape):
        var = self.var
        total = self.H.per_key + self.digest_state + self.digest_calls(h, shape) * self.digest + self.fts_verify
        for height in reversed(self.layers(h, shape)):
            enc, _, _ = self.encoding()
            total += enc + ((var.q - 1) * var.v - var.t) * self.step + self.wots_pk + height * self.node
        return total

    def verify_calls(self, h, shape):
        """Hash calls of one verification, whatever their length."""
        var, (k, a) = self.var, self.fts
        d = len(self.layers(h, shape))
        return self.digest_calls(h, shape) + k * (a + 1) + 1 + d * (2 + (var.q - 1) * var.v - var.t) + h

    def wots_sign(self):
        _, fixed, per = self.encoding()
        return fixed + per / self.var.alpha + self.wots_derive + self.var.t * self.step

    def keygen(self, h, shape, b):
        top, bb = self.layers(h, shape)[0], self.kept(h, shape, b)
        return (self.keys + 2**bb * self.leaf + (2**bb - 1) * self.node
                + (top - bb) * (self.derive + self.node))

    # Threshold signing: what the MPC itself hashes. The secrets are outputs of F, which the operators share
    # locally (hash-based F); the WOTS public keys, the tree nodes and the FORS key are hashed in the clear once
    # the chain ends and the leaves are open, and the surrogates come from coin tossing. So the MPC runs only
    # the chain steps, Q - 1 per WOTS+C chain, one hash per FORS leaf, and the commitment H(s).
    def mpc_keygen(self, h, shape, b):
        return 2 ** self.kept(h, shape, b) * self.var.v * (self.var.q - 1) * self.step

    def mpc_prep(self, h, shape):
        fts = self.fts[0] * 2 ** self.fts[1] * self.step  # one hash per FORS leaf
        lower = sum(2**hl * self.var.v * (self.var.q - 1) * self.step for hl in self.layers(h, shape)[1:])
        return fts + lower + self.step

    # The hardware wallet: preparing an instance (its FORS key, the lower trees, the WOTS+C signatures and the
    # path in the kept subtree or top layer, with a 16 KiB cache); online, re-deriving the k opened secrets and
    # recovering the FORS key from the opening, T_k's 16-byte output, compared with the prepared one as it is.
    def ledger_prep(self, h, shape, b):
        ls = self.layers(h, shape)
        lower = sum(2**hl * self.leaf + (2**hl - 1) * self.node for hl in ls[1:])
        return (self.fts_sign + lower + len(ls) * self.wots_sign()
                + self.tree_cost(self.kept(h, shape, b), 16 * 1024 // N))

    def device_online(self):
        return self.fts[0] * self.derive + self.fts_verify

    def tree_cost(self, height, cache_nodes):
        """Per-signature work in a tree of 2^height leaves: the best of keeping one level c (rebuild the 2^c
        leaves below the cached node, hash the cached level up) or keeping every level >= c."""
        if 2 ** (height + 1) - 1 <= cache_nodes:
            return 0
        best = 2**height * self.leaf + (2**height - 1) * self.node
        for c in range(1, height + 1):
            below = 2**c * self.leaf + (2**c - 1) * self.node
            if 2 ** (height - c + 1) - 1 <= cache_nodes:
                best = min(best, below)
            if 2 ** (height - c) <= cache_nodes:
                best = min(best, below + (2 ** (height - c) - 1) * self.node)
        return best

    def sign(self, h, shape, b, cache_bytes):
        """Expected compressions of one signature with a cache of the top tree's nodes."""
        ls = self.layers(h, shape)
        bb = self.kept(h, shape, b)
        attempt = self.grind_attempt(h, shape)
        # the randomizer is ground into the kept subtree (a pruned key)
        grind = 2 ** (h - bb if shape == "pruned" else 0) * attempt
        # the landing digest is computed once more in full, then the FORS instance is built
        total = self.rnd + self.digest_state + grind + self.digest_calls(h, shape) * self.digest + self.fts_sign
        total += len(ls) * self.wots_sign()
        total += sum(2**hl * self.leaf + (2**hl - 1) * self.node for hl in ls[1:])  # the lower trees
        return total, grind, self.tree_cost(bb, cache_bytes // N)


def fmt(x):
    for dv, u in ((1e9, "B"), (1e6, "M"), (1e3, "K")):
        if x >= dv * 0.9995:
            return f"{x / dv:.3g}{u}"
    return f"{x:.0f}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--hash", choices=[H.name for H in HASHES], nargs="+", default=[H.name for H in HASHES])
    ap.add_argument("--lt", type=int, nargs="+", default=list(LIFETIMES), choices=LIFETIMES, help="log2 lifetimes")
    ap.add_argument("--pruned", type=int, nargs="+", default=[12, 20], help="log2 kept leaves of pruned keys")
    ap.add_argument("--cache-kib", type=float, nargs="+", default=[16, 1024], help="signer cache sizes (KiB)")
    ap.add_argument("--table", action="store_true", help="one line per configuration: size, verification, lifetime")
    ap.add_argument("--json", action="store_true", help="every figure of the site, as JSON (site/data.json)")
    x = ap.parse_args()
    hashes = [H for H in HASHES if H.name in x.hash]
    chosen = [c for c in configurations() if c[0] in x.lt and (c[2] == "layered" or c[3] == c[1] or c[3] in x.pruned)]

    if x.json:
        import json
        print(json.dumps(site_data(), indent=1))
        return

    if x.table:
        print("hash       2^L  h  shape                size  verify  keygen    proved N   (cover attack)")
        for H in hashes:
            for L, h, shape, b, ka in chosen:
                C = Costs(H, ka)
                n, attack = proved(L, h, shape, b)
                label = f"layered {ka[0]}x{ka[1]}" if shape == "layered" else ("full" if b == h else f"pruned {b}")
                life = "not certified" if n is None else f"{n:>11,} ({fmt(attack) if attack else '?'})"
                print(f"{H.name:<10} {L:>2} {h:>2}  {label:<16} {size(h, shape, ka):>8,} {C.verify(h, shape):>7} "
                      f"{fmt(C.keygen(h, shape, b)):>7}  {life}")
        return

    print(f"leanSphincs candidate: FORS of {FORS_TREES} trees of height {FORS_HEIGHT} (19x9 and 23x9 for the layered "
          f"keys of 2^24 and 2^26) under WOTS+C with {V} chains of "
          f"length {Q} and T={T}; {math.log2(n_sum(V, Q, T)):.2f} bits of valid encodings, expected "
          f"{1 / ALPHA:.0f} counters; costs in compressions (Keccak-f permutations for Keccak-256)")
    for H in hashes:
        C = Costs(H, (FORS_TREES, FORS_HEIGHT))
        enc, fixed, _ = C.encoding()
        print(f"\n{H.name}: per call derive {C.derive}, chain {C.step}, node {C.node}, WOTS+C leaf {C.wots_pk}, "
              f"digest {C.digest} per call, encoding of the FORS key or a root {enc} ({fixed} once + 1 per counter)"
              + (", the block of P once per key" if H.per_key else ""))
        print(f"  FORS {FORS_TREES}x{FORS_HEIGHT}: {C.fts_verify} to verify, {fmt(C.fts_sign)} per instance to sign")
        for L, h, shape, b, ka in chosen:
            C = Costs(H, ka)
            if b == h:
                desc = "one tree" if shape == "pruned" else "layers " + "+".join(map(str, layers(h, shape))) + f", FORS {ka[0]}x{ka[1]}"
                print(f"  2^{L}, h={h} {shape} ({desc}): signature {size(h, shape, ka):,} B, verification {C.verify(h, shape)}")
            n, attack = proved(L, h, shape, b)
            life = "not certified" if n is None else f"lifetime {fmt(n)} (cover attack {fmt(attack)})"
            signs = []
            for kib in x.cache_kib:
                base, grind, tree = C.sign(h, shape, b, int(kib * 1024))
                signs.append(f"{fmt(base + tree)} with {kib:g} KiB")
            label = "" if shape == "layered" else ("full key: " if b == h else f"pruned b={b}: ")
            print(f"    {label}{life}, keygen {fmt(C.keygen(h, shape, b))}, signing {', '.join(signs)}")

    print()
    threshold(x.lt)


def configurations():
    """(L, h, shape, b, FORS (k, a)) of every configuration, by lifetime 2^L."""
    for L in LIFETIMES:
        h = L - 4
        for b in [h] + [bb for bb in PRUNED if bb < h]:
            yield L, h, "pruned", b, (FORS_TREES, FORS_HEIGHT)
        hl, ka = UNIFORM[L]
        yield L, hl, "layered", hl, ka


def variant_configurations(var):
    """(L, h, shape, b, FORS (k, a), layers) of every configuration of a parameter set."""
    for L in LIFETIMES:
        h = var.pruned_height(L)
        for b in [h] + [bb for bb in (PRUNED if var is SIGNER else (12, 20)) if bb < h]:
            yield L, h, "pruned", b, var.pruned_fors(L), (h,)
        lay, ka = var.uniform[L]
        yield L, sum(lay), "layered", sum(lay), ka, lay


# The limits of the compact keys at 127 bits: (limit, split lx), the largest limit the certificate generator
# certifies with its two routes at that split, for chains of length 16 (scripts/compact_limits.py, which also
# checks every entry of these two tables). They are 85 to 98% of the cover attack's limit (73% for the key of 2^32
# that keeps 2^12 leaves), as the proved limits of the signer-friendly keys. Not checked in Lean.
COMPACT_BITS127 = {
    (22, 'pruned', 22, 13, 13): (21550000, -13.0),
    (22, 'pruned', 12, 13, 13): (39830, -11.0),
    (22, 'pruned', 20, 13, 13): (6274000, -12.5),
    (26, 'layered', 26, 13, 11): (17950000, -12.0),
    (24, 'pruned', 24, 13, 13): (86380000, -13.0),
    (24, 'pruned', 12, 13, 13): (47120, -11.0),
    (24, 'pruned', 20, 13, 13): (7404000, -12.5),
    (28, 'layered', 28, 13, 11): (78380000, -12.5),
    (26, 'pruned', 26, 13, 13): (345500000, -13.0),
    (26, 'pruned', 12, 13, 13): (55120, -11.0),
    (26, 'pruned', 20, 13, 13): (8626000, -12.5),
    (28, 'layered', 28, 15, 11): (543300000, -12.5),
    (28, 'pruned', 28, 13, 13): (1382000000, -13.0),
    (28, 'pruned', 12, 13, 13): (64190, -11.0),
    (28, 'pruned', 20, 13, 13): (9997000, -13.0),
    (28, 'layered', 28, 17, 11): (1648000000, -11.0),
    (28, 'pruned', 28, 16, 13): (7116000000, -12.0),
    (28, 'pruned', 12, 16, 13): (179200, -7.0),
    (28, 'pruned', 20, 16, 13): (41810000, -11.0),
    (28, 'layered', 28, 21, 11): (6122000000, -13.0),
}

# The limits of the compact keys at 100 bits: the largest the certificate generator certifies with the small
# route (formal/sphincs/scripts/fors_certificates.py, maxn_bits, which takes any height, shape and FORS shape;
# key generation does not enter at 100 bits), by (h, shape, b, k, a). They are within 0.05% of the cover attack
# at 100 bits, but for the keys of 2^32 that keep a subtree (58% and 80%: over 100 signatures per instance, past
# the generator's tables). Not checked in Lean, whose
# model has neither these WOTS+C parameters nor FORS trees of height 13.
COMPACT_BITS100 = {
    (28, 'layered', 28, 21, 11): 18250000000,
    (28, 'pruned', 12, 16, 13): 499400,
    (28, 'pruned', 20, 16, 13): 122700000,
    (28, 'pruned', 28, 16, 13): 27180000000,
    (26, 'layered', 26, 13, 11): 389100000,
    (28, 'layered', 28, 13, 11): 1556000000,
    (28, 'layered', 28, 15, 11): 3956000000,
    (28, 'layered', 28, 17, 11): 7589000000,
    (22, 'pruned', 12, 13, 13): 254700,
    (22, 'pruned', 20, 13, 13): 40650000,
    (22, 'pruned', 22, 13, 13): 144000000,
    (24, 'pruned', 12, 13, 13): 286000,
    (24, 'pruned', 20, 13, 13): 45830000,
    (24, 'pruned', 24, 13, 13): 576200000,
    (26, 'pruned', 12, 13, 13): 320800,
    (26, 'pruned', 20, 13, 13): 51600000,
    (26, 'pruned', 26, 13, 13): 2305000000,
    (28, 'pruned', 12, 13, 13): 359600,
    (28, 'pruned', 20, 13, 13): 58040000,
    (28, 'pruned', 28, 13, 13): 9220000000,
}


def estimated(h, shape, b, ka):
    """(limit at 127 bits, cover attack, limit at 100 bits) of a configuration that is not proved in Lean: the
    limits are what the certificate generator certifies (COMPACT_BITS127, COMPACT_BITS100)."""
    k, a = ka
    x = fors_log2_lifetime(h, h if shape == "layered" else b, a, k)
    return COMPACT_BITS127[(h, shape, b, k, a)][0], math.floor(2**x), COMPACT_BITS100[(h, shape, b, k, a)]


def proved(L, h, shape, b):
    """(proved in Lean, cover attack), None when not certified."""
    if shape == "layered":
        return vc.uniform_lifetime(L), vc.uniform_attack(L)
    return vc.lifetime(h, shape, b), vc.attack(h, shape, b)


def proved100(L, h, shape, b):
    """The limit proved in Lean at 100 bits, None when not certified."""
    if shape == "layered":
        return vc.uniform_lifetime_bits(L, 100)
    return vc.lifetime_bits(h, shape, b, bits=100)


def site_data():
    """Every configuration (parameter set, lifetime, shape, kept subtree, hash) with its figures, and the threshold
    and hardware-wallet figures, for the site."""
    out = {"configs": [], "threshold": [], "wallet": {}}
    for var in VARIANTS:
        for H in HASHES:
            if H.name not in var.hashes:
                continue
            ands = ANDS[H.name]
            for L, h, shape, b, ka, lay in variant_configurations(var):
                C = Costs(H, ka, var, lay)
                if var is SIGNER:
                    (lifetime, attack), lifetime100 = proved(L, h, shape, b), proved100(L, h, shape, b)
                else:
                    lifetime, attack, lifetime100 = estimated(h, shape, b, ka)
                signs = {}
                for kib in (16, 1024, 16 * 1024):
                    base, grind, tree = C.sign(h, shape, b, kib * 1024)
                    signs[str(kib)] = round(base + tree)
                nbytes, calls = size(h, shape, ka, var, lay), C.verify_calls(h, shape)
                gas = evm_gas(var, L, shape, nbytes, calls, len(lay)) if H.name == "Keccak-256" else None
                out["configs"].append(dict(variant=var.name, hash=H.name, lt=L, h=h, shape=shape, b=b,
                                           layers=list(lay), k=ka[0], a=ka[1],
                                           wots=dict(v=var.v, len=var.q, t=var.t, tries=round(1 / var.alpha)),
                                           size=nbytes, verify=C.verify(h, shape), verify_calls=calls, gas=gas,
                                           keygen=round(C.keygen(h, shape, b)), sign=signs,
                                           grind=2 ** (h - b if shape == "pruned" else 0),
                                           lifetime=lifetime, attack=attack, lifetime100=lifetime100,
                                           estimate=var is not SIGNER))
                if shape == "pruned" and b == h:
                    continue  # the full key is not for threshold signing
                keygen, prep = C.mpc_keygen(h, shape, b), C.mpc_prep(h, shape)
                # the Ledger signs with a 16 KiB cache: alone, or assisted from prepared instances
                base, grind, tree = C.sign(h, shape, b, 16 * 1024)
                attempt = C.grind_attempt(h, shape)
                np_ = ledger_prepared(h, H.name, C.device_online(), base + tree, b if shape == "pruned" else h, attempt)
                out["threshold"].append(dict(variant=var.name, hash=H.name, lt=L, h=h, shape=shape, b=b, lifetime=lifetime,
                                             lifetime100=lifetime100, estimate=var is not SIGNER,
                                             keygen=round(keygen), prep=round(prep),
                                             grind=2**h // THRESHOLD_PREPARED, grind_attempt=attempt, and_depth=and_depth(H.name),
                                             keygen_rounds=rounds(H.name, var.q - 1),
                                             prep_rounds=rounds(H.name, 1 if shape == "pruned" else var.q - 1),
                                             ledger_prep=math.ceil(C.ledger_prep(h, shape, b)), device_online=C.device_online(),
                                             ledger_prepared=np_, ledger_grind=2**h // np_,
                                             keygen_gb=keygen * ands * BITS_PER_AND / 8 / 1e9,
                                             prep_mb=prep * ands * BITS_PER_AND / 8 / 1e6))
    out["rates"] = DEVICES
    out["wallet"] = dict(prepared=THRESHOLD_PREPARED, stark_verify=STARK_VERIFY, stark_verify_s=STARK_VERIFY_SECONDS,
                         host_rate=HOST_RATE, device_rate=DEVICE_RATE)
    return out


# Threshold signing (DKG, no dealer) and hardware wallets, with Keccak-256. The MPC builds the XMSS part only
# (the top layer, or the kept subtree); before a message it prepares a random instance (its FORS key,
# WOTS+C signatures, lower trees and path), one per signature, and online the signers grind onto it in the
# clear, about 2^h attempts (cheap in the clear), and open only the k FORS secrets the message selects.
THRESHOLD_PREPARED = 1
# The hardware wallet prepares at least PREPARED instances, and enough that the host grinds and proves at most
# HOST_GRIND digests (HOST_GRIND_TOP at the largest height, so that the device prepares 4 times fewer instances).
PREPARED = 16
HOST_GRIND = 2**20
HOST_GRIND_TOP = 2**22


def wallet_prepared(h):
    return max(PREPARED, 2**h // (HOST_GRIND_TOP if h == max(HEIGHTS) else HOST_GRIND))


def shown_time(s):
    """A time as the site writes it: two significant digits rounded up, in h, min, s, ms or µs (site `time`)."""
    def sig2(v):
        return str(math.ceil(v - 1e-9)) if v >= 10 else f"{math.ceil(v * 10 - 1e-9) / 10:.1f}".removesuffix(".0")
    units = [(3600, "h", math.inf), (60, "min", 60), (1, "s", 60), (1e-3, "ms", 1000), (1e-6, "µs", 1000)]
    i = 0
    while i < len(units) - 1 and s < units[i][0]:
        i += 1
    if i > 0 and float(sig2(s / units[i][0])) >= units[i][2]:
        i -= 1
    return sig2(s / units[i][0]) + " " + units[i][1]


def ledger_prepared(h, name, device_online, alone, instance_bits, attempt):
    """The instances the Ledger prepares for a configuration: wallet_prepared(h), doubled while assisted signing is
    slower online than the Ledger signing alone, if it can win visibly at all (`device_online` and `alone`, in
    compressions; the STARK verification alone takes STARK_VERIFY_SECONDS), up to the 2^instance_bits instances
    there are (2^b for a pruned key, 2^h for a layered one). The host proves `attempt` compressions per digest it
    grinds (Costs.grind_attempt: every digest call, the index ending the digest)."""
    rate = DEVICES["Ledger Nano S+"][name]
    p = min(wallet_prepared(h), 2**instance_bits)
    o, a = device_online, alone
    if not (STARK_VERIFY_SECONDS + o / rate < a / rate
            and shown_time(STARK_VERIFY_SECONDS + o / rate) != shown_time(a / rate)):
        return p
    def slower(p):  # not faster as the site shows the two times (shown_time)
        online = max(1, round(2**h / p)) * attempt / HOST_RATE[name] + STARK_VERIFY_SECONDS + o / rate
        return online >= a / rate or shown_time(online) == shown_time(a / rate)
    while p < 2**instance_bits and slower(p):
        p *= 2
    return p

KECCAK_ANDS = 36_300  # AND gates of one Keccak-f[1600] call with a public part and a truncated output
# AND gates of one compression in a binary MPC: Keccak-f as above; SHA-256, the Bristol-format circuit (22,573);
# BLAKE2s, 10 rounds of 8 G functions of 6 additions modulo 2^32 at 31 AND gates each (14,880).
ANDS = {"Keccak-256": KECCAK_ANDS, "SHA-256": 22_573, "BLAKE2s": 10 * 8 * 6 * 31}
# Traffic of honest-majority MPC with malicious security (with abort), per AND gate and per operator: about 1 bit,
# the semi-honest cost of replicated sharing among three parties (Araki et al., CCS 2016), the malicious check
# being sublinear (Boyle et al., CCS 2019; Goyal and Song, CRYPTO 2020).
BITS_PER_AND = 1


def and_depth(name):
    """AND-depth of one compression in the circuits counted in ANDS (XOR and rotations are free): Keccak-f has
    one layer of AND gates per round; for BLAKE2s and SHA-256, the depth of every bit is followed through the
    ripple-carry adders, c[i+1] = c[i] ^ ((a[i] ^ c[i]) & (b[i] ^ c[i]))."""
    if name == "Keccak-256":
        return 24
    z = [0] * 32
    def add(a, b):
        out, c = [], 0
        for i in range(32):
            out.append(max(a[i], b[i], c))
            c = max(a[i], b[i], c) + 1
        return out
    def xor(*ws): return [max(t) for t in zip(*ws)]
    def rot(w, r): return w[r:] + w[:r]
    def shr(w, r): return w[r:] + [0] * r
    def and_(a, b): return [max(x, y) + 1 for x, y in zip(a, b)]
    if name == "BLAKE2s":
        v = [z] * 16
        def g(a, b, c, d):
            for r1, r2 in ((16, 12), (8, 7)):
                v[a] = add(add(v[a], v[b]), z); v[d] = rot(xor(v[d], v[a]), r1)
                v[c] = add(v[c], v[d]); v[b] = rot(xor(v[b], v[c]), r2)
        for _ in range(10):
            for q in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                      (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
                g(*q)
        return max(map(max, v))
    w = [z] * 16
    for t in range(16, 64):
        s0 = xor(rot(w[t - 15], 7), rot(w[t - 15], 18), shr(w[t - 15], 3))
        s1 = xor(rot(w[t - 2], 17), rot(w[t - 2], 19), shr(w[t - 2], 10))
        w.append(add(add(add(s1, w[t - 7]), s0), w[t - 16]))
    a = b = c = d = e = f = g_ = h = z
    for t in range(64):
        t1 = add(add(add(h, xor(rot(e, 6), rot(e, 11), rot(e, 25))), xor(g_, and_(e, xor(f, g_)))), w[t])
        t2 = add(xor(rot(a, 2), rot(a, 13), rot(a, 22)), xor(and_(xor(a, b), xor(a, c)), a))
        h, g_, f, e, d, c, b, a = g_, f, e, add(d, t1), c, b, a, add(t1, t2)
    return max(map(max, (a, b, c, d, e, f, g_, h)))


# Communication rounds of the MPC: one per layer of AND gates, the hash chains of every key in parallel and their
# steps one after another (Q - 1 at key generation; in preprocessing, 1 for the FORS leaves of a pruned key,
# Q - 1 with the lower layers of a layered key), then one to open.
def rounds(name, steps):
    return steps * and_depth(name) + 1
STARK_VERIFY = 10_000  # compressions to verify the STARK of a least grinding index on the device
STARK_VERIFY_SECONDS = 3  # assumed time of that verification on the device, whatever the hash
# hashes per second a STARK prover proves, per hash: the host's proof of the grinding, and signature aggregation
HOST_RATE = {"Keccak-256": 500_000, "SHA-256": 750_000, "BLAKE2s": 1_000_000}
DEVICE_RATE = 5.8e3  # Keccak-f permutations per second of a Ledger Nano S+ (hwbench)

# Compressions per second of each device, per hash. The Ledger Nano S+ is measured for each hash (hwbench:
# github.com/TomWambsgans/hardware-wallet-benchmark). The CPUs are given for Keccak-f (a laptop and a server,
# all cores, 2^27 and 2^29 per second); the other hashes scale by the single-core ratio measured with
# `openssl speed -bytes 16384 -evp` on an AMD Ryzen 7 PRO 8700GE (SHA-NI): SHA-256 2.43 GB/s, BLAKE2s
# 0.731 GB/s, SHA3-256 0.666 GB/s, i.e. 38.0M, 11.4M and 4.90M compressions (64, 64 and 136 bytes) per second.
# On the CPUs, SHA-256 is counted at the BLAKE2s rate.
OPENSSL = {"Keccak-256": 666.18e6 / 136, "BLAKE2s": 730.52e6 / 64, "SHA-256": 730.52e6 / 64}
DEVICES = {
    "Ledger Nano S+": {"Keccak-256": 5.8e3, "BLAKE2s": 32.6e3, "SHA-256": 23.6e3},
    "laptop": {name: 2**27 * OPENSSL[name] / OPENSSL["Keccak-256"] for name in OPENSSL},
    "server": {name: 2**29 * OPENSSL[name] / OPENSSL["Keccak-256"] for name in OPENSSL},
}


def threshold(lts):
    print("threshold (Keccak-256): the k FORS secrets the message selects opened per signature")
    for L in lts:
        for shape in ("pruned", "layered"):
            h, ka = (L - 4, (FORS_TREES, FORS_HEIGHT)) if shape == "pruned" else UNIFORM[L]
            b = 12 if shape == "pruned" else h
            C = Costs(HASHES[0], ka)
            keygen, prep = C.mpc_keygen(h, shape, b), C.mpc_prep(h, shape)
            ledger = C.ledger_prep(h, shape, b)
            gb = keygen * KECCAK_ANDS * BITS_PER_AND / 8 / 1e9
            pm = prep * KECCAK_ANDS * BITS_PER_AND / 8 / 1e6
            label = f"pruned b={b}" if shape == "pruned" else f"layered, FORS {ka[0]}x{ka[1]}"
            print(f"  2^{L}, h={h} {label}: keygen MPC {fmt(keygen)} permutations ({gb:.3g} GB per operator); "
                  f"preprocessing {fmt(prep)} per signature ({pm:.0f} MB; on a hardware wallet, which also signs with "
                  f"WOTS+C, {fmt(ledger)}); online grinding {fmt(2 ** h / THRESHOLD_PREPARED)} attempts")
    # The alternative for a pruned key: every FORS instance of the kept subtree prepared at key generation, once.
    for H in HASHES:
        C = Costs(H, (FORS_TREES, FORS_HEIGHT))
        instances = 2**12 * (C.mpc_prep(24, "pruned") - C.step) * ANDS[H.name] * BITS_PER_AND / 8 / 1e12
        lifetime = vc.lifetime(24, "pruned", 12) * C.mpc_prep(24, "pruned") * ANDS[H.name] * BITS_PER_AND / 8 / 1e12
        # rounded against the alternative: its cost up, the preprocessing it saves down
        print(f"threshold, every FORS instance at keygen (h=24, b=12, {H.name}): {math.ceil(instances * 100) / 100:.2f} TB per operator "
              f"once, against {math.floor(lifetime * 10) / 10:.1f} TB of preprocessing over the lifetime")
    att = Costs(HASHES[0], (FORS_TREES, FORS_HEIGHT)).grind_attempt(20, "pruned")
    print(f"hardware wallet: the device prepares max({PREPARED}, 2^h / 2^{HOST_GRIND.bit_length() - 1}) instances (2^h / 2^{HOST_GRIND_TOP.bit_length() - 1} at h = {max(HEIGHTS)}) and the host grinds "
          f"2^h / that many digests, {att} permutation{"s" if att > 1 else ""} each with Keccak-256 and FORS {FORS_TREES}x{FORS_HEIGHT} "
          f"({', '.join(f'h={h}: {wallet_prepared(h)} prepared, {fmt(2 ** h / wallet_prepared(h))} digests, '
          f'{2 ** h / wallet_prepared(h) * att / HOST_RATE["Keccak-256"]:.2g} s to prove' for h in HEIGHTS)});"
          f" the device verifies the STARK in about {fmt(STARK_VERIFY)} compressions, counted as {STARK_VERIFY_SECONDS} s")

if __name__ == "__main__":
    main()
