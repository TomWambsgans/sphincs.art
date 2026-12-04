#!/usr/bin/env python3
"""Sizes and hash costs of the leanSphincs candidate in its configurations (leanSPHINCS.tex).

Four choices make a configuration. The lifetime: about 2^24, 2^26, ..., 2^32 signatures. The shape: pruned
("Pruning" on the site), one tree of height h of which the key builds a kept subtree of 2^b leaves, b = h being
the full key, the signer grinding the randomizer into it; or layered ("Uniform" on the site), a hypertree whose
key builds the top layer only. The parameter set (Variant): signer-friendly (SIGNER), WOTS+C with 64 chains of
length 4, a pruned tree of height h = log2(lifetime) - 4 and a hypertree of height 24 to 28; or compact
(COMPACT), WOTS+C with 32 chains of length 16, a pruned tree of height h = min(log2(lifetime) - 2, 28) and a
hypertree of height 26 or 28, which gives smaller signatures for more hashes (the comment above COMPACT). The
security level: 127 bits, with hash values of n = 16 bytes (SIGNER and COMPACT; the Rust crate implements
SIGNER), or 159 bits with n = 20 and 191 bits with n = 24 (the comment above SIGNER_159), the same two sets
with more chains and more FORS trees. Without a flag and with --table the
script prints the signer-friendly set at 127 bits; --json gives every configuration of the six sets
(site/data.json).

The few-time signature is FORS. The hash is Keccak-256 (Ethereum's keccak256), laid out as FIPS 205's SHAKE
instance: every call hashes P (n bytes, FIPS 205's PK.seed) || ADRS (32 B, FIPS 205's address) || payload, and
l bytes cost floor(l / 136) + 1 Keccak-f permutations, the unit of every cost here.

The digest is FIPS 205's H_msg in counter mode with the randomizer last and the index first: every call is
P || root || m || BE32(i) || R, one permutation, and the index lies in call 0, so a grinding attempt costs one
permutation. A WOTS+C counter costs one permutation too. At n = 16 one derivation gives two secrets (the two
halves of its 32-byte output): two WOTS+C chain starts, or the secrets of two sibling FORS leaves; at n = 20
and 24 it gives one.

The lifetimes are the ones proved in Lean, from the tables of formal/sphincs/scripts/fors_certificates.py
(PARAMS and LAYERED for the signer-friendly set at 127 bits, COMPACT_PARAMS for the compact one, LEVEL_PARAMS for
the sets of 159 and 191 bits), and, for comparison, the cover attack they are measured against (ATTACK and
ATTACK_LIGHT, COMPACT_ATTACK, LEVEL_ATTACK); the site also shows the limits proved at the second target of each
level, 100, 127 and 159 bits (PARAMS_BITS, COMPACT_BITS, LEVEL_BITS). A configuration whose limit that generator
did not have would get an estimate, flagged as one: the cover attack's lifetime over MARGIN (`limits`). The
sizes and verification costs of the signer-friendly set at 127 bits are also pinned by the Rust tests
(crates/sphincs, `Config::verify_permutations`), those of every set by Lean theorems
(formal/sphincs/FORS/Configurations.lean), and the signature sizes and hash calls of every set by the EVM
verifiers (evm/gen.py, evm/gas.json).

A FORS instance is FIPS 205's FORS, as in leanVM's leanSPHINCS: k trees of height a hashed up to their roots,
which T_k compresses into the n-byte FORS key that the bottom WOTS+C key signs. In the signer-friendly set
k = 24, a = 10 for every pruned key, the fewest trees whose proved limit for the full key still reaches 2^(h+4)
signatures, so that verification does not depend on the pruning. A layered key is at least 24 high: at 2^24 and
2^26 signatures its instances are used fewer times, and it takes a lighter FORS (UNIFORM): 19x9 and 23x9. In the
compact set a pruned key has 13 trees of height 13 (16 at 2^32) and a layered key 13 to 21 trees of height 11.
"""

import argparse
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "formal", "sphincs", "scripts"))
import fors_certificates as vc
from fors_security import forgery_bits_exact

N = 16  # bytes per hash value at 127 bits (Variant.n: 20 at 159 bits, 24 at 191)
ADRS = 32  # FIPS 205's address; its PK.seed, P, is one hash value
LIFETIMES = (24, 26, 28, 30, 32)  # log2 of the nominal lifetime
HEIGHTS = (20, 22, 24, 26, 28)  # the pruned key of each lifetime: h = L - 4
LAYERED = {24: (10, 7, 7), 26: (10, 8, 8), 28: (10, 9, 9)}  # top layer first
PRUNED = (8, 10, 12, 13, 14, 20)  # kept subtree heights b < h with a certificate, besides b = h
# The layered key of each lifetime: (height, FORS (k, a)).
UNIFORM = {24: (24, (19, 9)), 26: (24, (23, 9)), 28: (24, (24, 10)), 30: (26, (24, 10)), 32: (28, (24, 10))}


RATE = 136  # bytes Keccak-256 absorbs per Keccak-f permutation


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(n, payload):
    """Keccak-f permutations of a tweakable hash call: P (n bytes) || ADRS || payload."""
    return cost(n + ADRS + payload)


# WOTS+C: 64 chains of length 4, target sum 128.
V, Q, T = 64, 4, 128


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
    """A parameter set: its name ("signer" or "compact") and security level in bits, the bytes n of a hash
    value, the WOTS+C code (v chains of length q, target sum t), the uniform key of each lifetime (its layers,
    top first, and FORS (k, a)), the pruned key of each lifetime (its height and its FORS shape) and the kept
    subtree heights b < h of a pruned key that have a configuration (`kept`), besides the full key."""

    def __init__(self, name, v, q, t, uniform, pruned_height, pruned_fors, n=N, level=127, kept=(12, 20)):
        assert q**v == 2 ** (8 * n), (name, level)  # the chains encode a hash value
        self.name, self.level, self.n, self.kept = name, level, n, kept
        self.v, self.q, self.t, self.uniform = v, q, t, uniform
        self.pruned_height, self.pruned_fors = pruned_height, pruned_fors
        self.secrets = 32 // n                      # the secrets one derivation gives: 2 at n = 16, else 1
        self.alpha = n_sum(v, q, t) / q**v          # probability that a counter gives sum t
        self.layer_bytes = 4 + v * n                # counter and chain values; the path adds h_l nodes
        # the layers of a uniform key by height, where the set has one layering at that height (at 159 bits the
        # signer-friendly keys of height 28 have two: 10 + 6 + 6 + 6 and 12 + 8 + 8)
        by_height = {}
        for lay, _ in uniform.values():
            by_height.setdefault(sum(lay), set()).add(lay)
        self.uniform_heights = set(by_height)
        self.layered = {h: next(iter(lays)) for h, lays in by_height.items() if len(lays) == 1}

    def layers(self, h, shape):
        """Layer heights of a key of height h, top first: those of the set's uniform key of that height (which
        must have one layering there: otherwise the caller gives the layers), or the one tree of a pruned key."""
        return self.layered[h] if shape == "layered" else (h,)

    def heights(self):
        """The height of every key of the set, pruned or uniform."""
        return {self.pruned_height(L) for L in LIFETIMES} | self.uniform_heights


# Signer-friendly: the first parameters.
SIGNER = Variant("signer", V, Q, T, {L: (LAYERED[h], ka) for L, (h, ka) in UNIFORM.items()}, lambda L: L - 4,
                 lambda L: (24, 10), kept=PRUNED)
# Compact: sized for the EVM after Glamsterdam (EIP-7976: a transaction pays at least 64 gas per calldata byte),
# where signature bytes cost more than verifier hashes. The search (cover model with a 20% margin, then the
# certificate generator; gas as in evm_gas) is over the chain length, the target sum, the layers and the FORS
# shape, for a Ledger signing in a minute (350K hashes) and generating a uniform key in at most 10, with trees at
# most 28 high as the signer-friendly ones (so that a host can still grind onto a prepared instance). Chains of
# length 16 are FIPS 205's and fit the 128-bit digest (32 chains). Against chains of length 8, each with its best
# shape, they cost 4 to 11% less under the calldata floor and 5 to 11% more above it; chains of length 32 save
# 2 to 6% more under the floor for 6 to 29% more above it. Target sum 301: about 1,000 counter tries per layer. A
# uniform key has FORS trees of height 11 under layers of 8. A pruned key is one tree two levels taller than a
# signer-friendly one (at most 28), with 13 FORS trees of height 13: the smallest whose full key reaches the
# lifetime with the margin. A shorter tree gives a signer that keeps a small subtree fewer landing bits: a Ledger
# keeping 2^12 leaves lasts about 39,000 signatures at 2^24 (55,000 at 2^28). At 2^32 the tree stays 28 high, so
# an instance signs 16 times and the keys take more FORS trees of the same heights: 21 of height 11 for a uniform
# key, 16 of height 13 for a pruned one (a Ledger signs in a little over the minute). Both parameter sets are
# proved in Lean (formal/sphincs/FORS/Main.lean).
COMPACT = Variant("compact", 32, 16, 301,
                  {24: ((10, 8, 8), (13, 11)), 26: ((12, 8, 8), (13, 11)), 28: ((12, 8, 8), (15, 11)),
                   30: ((12, 8, 8), (17, 11)), 32: ((12, 8, 8), (21, 11))},
                  lambda L: min(L - 2, 28), lambda L: (16, 13) if L == 32 else (13, 13))
# Two higher levels: 159 bits with hash values of n = 20 bytes, 191 bits with n = 24. Every hash value, node,
# secret, the randomizer and P are n bytes, and the public key P || root is 2 n; the seed and SK.prf stay 32
# bytes. A hash call still outputs 32 bytes, so a derivation gives one secret, and the randomizer is still one
# call: R_0 is its first n bytes and the step its other 32 - n, zero-extended, low bit set. Every call but the
# one-time key and T_k is still one permutation (the longest, a digest call of 3 n + 36 bytes, is 108 bytes at
# n = 24). The chains keep their lengths, so there are 8 n / log2(length) of them, with the target sums whose
# expected counter tries are nearest to those at 127 bits: 156 and 183 for chains of length 4, 367 and 432 for
# length 16. The keys are sized, as the compact set was, for the cover attack's lifetime over MARGIN: pruned keys
# of the same heights, with FORS trees of height 10 (signer-friendly) or 12 (compact); signer-friendly uniform
# keys with lower layers of 7 or 8 (one more FORS tree than the margin asks at 2^24, for the certificate
# generator), or with four layers, 10 + 6 + 6 + 6, where those are smaller and faster on every count (2^28 and
# 2^30 at 159 bits, 2^28 at 191 bits; one more tree than the margin asks at 2^28, again for the generator);
# compact uniform keys with lower layers of 7, and with four layers, 10 + 6 + 6 + 6, at 2^32
# (159 bits) and from 2^30 (191 bits), where a Ledger would take 86 to 105 s to sign with the layers 12 + 8 + 8
# of 127 bits (50 to 61 s with the four, for 804 or 1,156 more bytes). A pruned key has configurations for the
# full key and the kept subtrees of height 12 and 20.
SIGNER_159 = Variant("signer", 80, 4, 156,
                     {24: ((10, 7, 7), (26, 9)), 26: ((10, 7, 7), (30, 9)), 28: ((10, 6, 6, 6), (22, 10)),
                      30: ((10, 6, 6, 6), (21, 11)), 32: ((12, 8, 8), (32, 10))},
                     lambda L: L - 4, lambda L: (32, 10), n=20, level=159)
COMPACT_159 = Variant("compact", 40, 16, 367,
                      {24: ((12, 7, 7), (17, 11)), 26: ((12, 7, 7), (19, 11)), 28: ((12, 7, 7), (21, 11)),
                       30: ((12, 7, 7), (26, 11)), 32: ((10, 6, 6, 6), (26, 11))},
                      lambda L: min(L - 2, 28), lambda L: (22, 12) if L == 32 else (19, 12), n=20, level=159)
SIGNER_191 = Variant("signer", 96, 4, 183,
                     {24: ((10, 7, 7), (32, 9)), 26: ((10, 7, 7), (37, 9)), 28: ((10, 6, 6, 6), (27, 10)),
                      30: ((12, 8, 8), (31, 10)), 32: ((12, 8, 8), (39, 10))},
                     lambda L: L - 4, lambda L: (39, 10), n=24, level=191)
COMPACT_191 = Variant("compact", 48, 16, 432,
                      {24: ((12, 7, 7), (21, 11)), 26: ((12, 7, 7), (23, 11)), 28: ((12, 7, 7), (26, 11)),
                       30: ((10, 6, 6, 6), (26, 11)), 32: ((10, 6, 6, 6), (32, 11))},
                      lambda L: min(L - 2, 28), lambda L: (27, 12) if L == 32 else (23, 12), n=24, level=191)
# Every parameter set, by level: the two of 127 bits first.
VARIANTS = (SIGNER, COMPACT, SIGNER_159, COMPACT_159, SIGNER_191, COMPACT_191)
# The second target of a level, in bits: the site also shows the lifetime at which a key still has that much.
SECONDARY = {127: 100, 159: 127, 191: 159}
# The EVM after Glamsterdam. A transaction that sends no ETH has a base of 15,000 gas (EIP-2780) and pays at
# least 64 gas per calldata byte (the floor of EIP-7976), else 16 gas per non-zero byte, 4 per zero byte, and its
# execution. The execution of one verification is measured: evm/gas.json, the gas of a call to the verifier of
# each configuration (inline assembly, generated and tested by evm/gen.py, run with Foundry). The calldata is the
# ABI-encoded call: at n = 16, verify(pk, m, sig), 132 bytes, then the signature padded to 32 bytes; above, the
# key is two words, verify(P, root, m, sig), 164 bytes before the signature, P and the root each followed by
# 32 - n zero bytes. Its zero bytes: 61 in the offset and the length, those of the key, the padding, the two high
# bytes of each WOTS+C counter, and 1 in 256 of the rest.
GAS_BASE, GAS_FLOOR_BYTE, GAS_BYTE, GAS_ZERO_BYTE = 15_000, 64, 16, 4


def verifier_name(var, L, shape):
    """The EVM verifier of a configuration, its name in evm/gas.json: SignerP24, CompactU32, ..., and with the
    level above 127 bits: Signer159P24, Compact191U32, ..."""
    return var.name.capitalize() + (str(var.level) if var.level != 127 else "") + ("P" if shape == "pruned" else "U") + str(L)


def evm_gas(var, L, shape, nbytes, calls, d):
    """What a signature of `d` layers costs on the EVM: `calldata`, the bytes of the call to `verify`; `floor`,
    the least a transaction carrying it pays (base included); `execution`, of one verification (measured);
    `above`, what it adds to a transaction over the floor (its calldata and its verification, no base);
    `threshold`, the execution the rest of the transaction may add before the floor stops applying."""
    import json
    name = verifier_name(var, L, shape)
    measured = json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))["verifiers"][name]
    head, key_zeros = (132, 0) if var.n == 16 else (164, 2 * (32 - var.n))
    calldata = head + -(-nbytes // 32) * 32
    assert (measured["signature_bytes"], measured["calldata_bytes"], measured["hash_calls"]) == (nbytes, calldata, calls), name
    zeros = 61 + key_zeros + (calldata - head - nbytes) + 2 * d + (nbytes - 4 * d) // 256
    execution = measured["execution_gas"]
    floor = GAS_BASE + GAS_FLOOR_BYTE * calldata
    above = GAS_BYTE * (calldata - zeros) + GAS_ZERO_BYTE * zeros + execution
    return dict(calldata=calldata, floor=floor, above=above, execution=execution, threshold=floor - GAS_BASE - above)


def fors_log2_lifetime(h, b, a, k, level=127, n=N):
    """log2 of the FORS cover lifetime, at `level` bits with hash values of n bytes, of a key keeping 2^b of 2^h
    instances: the signatures spread over the 2^b instances, and a forger's digest must also land in the kept
    subtree (probability 2^(b - h))."""
    def ok(log2_q):
        return min(8 * n, (h - b) + forgery_bits_exact(log2_q, b, a, k)) >= level
    if not ok(0):
        return None
    lo, hi = 0.0, b + 14.0
    assert not ok(hi)
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


# The FORS of a signer-friendly key, k trees of height a: of every pruned key, and of the layered keys from 2^28
# on (UNIFORM has the others).
FORS_HEIGHT = 10
FORS_TREES = 24


def size(h, shape, ka, var=SIGNER, lay=None):
    """Signature bytes of a key of the parameter set `var`; `lay` the layers of a uniform key (by default those
    of the set's uniform key of height h)."""
    k, a = ka
    return var.n + k * (1 + a) * var.n + len(lay or var.layers(h, shape)) * var.layer_bytes + h * var.n


class Costs:
    """Per-call and per-component Keccak-f permutations, with a FORS of k trees of height a (`fts`), for a
    parameter set `var` and, for a uniform key, its layers `lay` (top first; by default those of the set's
    uniform key of its height)."""

    def __init__(self, fts, var=SIGNER, lay=None):
        self.fts, self.var, self.lay = fts, var, lay
        V, Q, n = var.v, var.q, var.n
        self.n = n
        self.derive, self.step, self.node = call(n, 32), call(n, n), call(n, 2 * n)
        self.wots_pk = call(n, V * n)
        # after leanVM's: PRF_msg over SK.prf || PK.seed || M' (77 + n bytes: 93 at n = 16), one call, which
        # gives the randomizer and its step; PK.seed and SK.prf hashed from SK.seed (44 bytes each); H_msg in
        # calls PK.seed || PK.root || M || BE32(i) || R of 3 n + 36 bytes (84 at n = 16);
        # one derivation per `var.secrets` WOTS+C chains (and FORS leaves, fts_sign): two at n = 16, one above
        self.rnd = cost(77 + n)
        self.digest = cost(3 * n + 36)
        self.wots_derive = -(-V // var.secrets) * self.derive
        self.keys = 2 * cost(44)
        self.leaf = self.wots_derive + V * (Q - 1) * self.step + self.wots_pk
        # FIPS 205's FORS: k trees hashed up to their roots, then T_k over the k roots, the n-byte key
        k, a = fts
        self.roots = call(n, k * n)
        # one derivation per two sibling leaves at n = 16 (the two halves of its output), per leaf above
        self.fts_sign = k * (2**a // var.secrets * self.derive + 2**a * self.step + (2**a - 1) * self.node) + self.roots
        self.fts_verify = k * (self.step + a * self.node) + self.roots

    def layers(self, h, shape):
        """Layer heights, top first."""
        return self.lay if self.lay and shape == "layered" else self.var.layers(h, shape)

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
        """Permutations of one grinding attempt: call 0, which holds the index."""
        assert self.fors_digest_bytes(h, shape)[1] <= 32
        return self.digest

    def encoding(self):
        """Permutations of the WOTS+C encoding of what a WOTS+C key signs, the FORS key or a root, n bytes, then
        the 4-byte counter: what the verifier pays, and the signer per counter it tries."""
        return call(self.n, self.n + 4)

    def verify(self, h, shape):
        var = self.var
        total = self.digest_calls(h, shape) * self.digest + self.fts_verify
        for height in reversed(self.layers(h, shape)):
            total += self.encoding() + ((var.q - 1) * var.v - var.t) * self.step + self.wots_pk + height * self.node
        return total

    def verify_calls(self, h, shape):
        """Hash calls of one verification, whatever their length."""
        var, (k, a) = self.var, self.fts
        d = len(self.layers(h, shape))
        return self.digest_calls(h, shape) + k * (a + 1) + 1 + d * (2 + (var.q - 1) * var.v - var.t) + h

    def wots_sign(self):
        return self.encoding() / self.var.alpha + self.wots_derive + self.var.t * self.step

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
    # recovering the FORS key from the opening, T_k's n-byte output, compared with the prepared one as it is.
    def ledger_prep(self, h, shape, b):
        ls = self.layers(h, shape)
        lower = sum(2**hl * self.leaf + (2**hl - 1) * self.node for hl in ls[1:])
        return (self.fts_sign + lower + len(ls) * self.wots_sign()
                + self.tree_cost(self.kept(h, shape, b), 16 * 1024 // self.n))

    def device_online(self):
        return self.fts[0] * self.derive + self.fts_verify

    def tree_cost(self, height, cache_nodes):
        """Per-signature work in a tree of 2^height leaves: the best of keeping one level c (rebuild the 2^c
        leaves below the cached node, hash the cached level up) or keeping every level >= c. The subtree below
        the cached node is rebuilt up to its two top nodes: its root is the cached node itself, and the root of
        the whole tree is the public key's."""
        if 2 ** (height + 1) - 1 <= cache_nodes:
            return 0
        best = 2**height * self.leaf + (2**height - 2) * self.node
        for c in range(1, height + 1):
            below = 2**c * self.leaf + (2**c - 2) * self.node
            if 2 ** (height - c + 1) - 1 <= cache_nodes:
                best = min(best, below)
            if 2 ** (height - c) <= cache_nodes:
                best = min(best, below + (2 ** (height - c) - 1) * self.node)
        return best

    def sign(self, h, shape, b, cache_bytes):
        """Expected permutations of one signature with a cache of the top tree's nodes, n bytes each."""
        ls = self.layers(h, shape)
        bb = self.kept(h, shape, b)
        attempt = self.grind_attempt(h, shape)
        # the randomizer is ground into the kept subtree (a pruned key)
        grind = 2 ** (h - bb if shape == "pruned" else 0) * attempt
        # the landing digest is computed once more in full, then the FORS instance is built
        total = self.rnd + grind + self.digest_calls(h, shape) * self.digest + self.fts_sign
        total += len(ls) * self.wots_sign()
        total += sum(2**hl * self.leaf + (2**hl - 1) * self.node for hl in ls[1:])  # the lower trees
        return total, grind, self.tree_cost(bb, cache_bytes // self.n)


def round3(x, up=True):
    """`x` at three significant digits, exactly: rounded up, as a cost is shown, or down with `up=False`, as a
    lifetime is (and every count of which more is better, such as the cover attack's)."""
    x = Fraction(x)
    if x == 0:
        return x
    step = Fraction(10) ** (math.floor(math.log10(x)) - 2)
    # math.log10 works on floats, so the step may be one decade off next to a power of ten
    step = step * 10 if x >= 1000 * step else step / 10 if x < 100 * step else step
    return (math.ceil(x / step) if up else math.floor(x / step)) * step


def fmt(x, up=True):
    """round3(x, up) as the text output writes it, in thousands (K), millions (M) or billions (B)."""
    v = round3(x, up)
    for dv, u in ((10**9, "B"), (10**6, "M"), (10**3, "K")):
        if v >= dv:
            return f"{float(v / dv):.3g}{u}"
    return f"{float(v):.3g}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lt", type=int, nargs="+", default=list(LIFETIMES), choices=LIFETIMES, help="log2 lifetimes")
    ap.add_argument("--pruned", type=int, nargs="+", default=[12, 20], help="log2 kept leaves of pruned keys")
    ap.add_argument("--cache-kib", type=float, nargs="+", default=[16, 1024], help="signer cache sizes (KiB)")
    ap.add_argument("--table", action="store_true", help="one line per configuration: size, verification, lifetime")
    ap.add_argument("--json", action="store_true", help="every figure of the site, as JSON (site/data.json)")
    x = ap.parse_args()
    chosen = [c for c in configurations() if c[0] in x.lt and (c[2] == "layered" or c[3] == c[1] or c[3] in x.pruned)]

    if x.json:
        import json
        print(json.dumps(site_data(), indent=1))
        return

    if x.table:
        print("2^L  h  shape                size  verify  keygen    proved N   (cover attack)")
        for L, h, shape, b, ka in chosen:
            C = Costs(ka)
            n, attack = proved(L, h, shape, b)
            label = f"layered {ka[0]}x{ka[1]}" if shape == "layered" else ("full" if b == h else f"pruned {b}")
            life = "not certified" if n is None else f"{n:>11,} ({fmt(attack, up=False) if attack else '?'})"
            print(f" {L:>2} {h:>2}  {label:<16} {size(h, shape, ka):>8,} {C.verify(h, shape):>7} "
                  f"{fmt(C.keygen(h, shape, b)):>7}  {life}")
        return

    print(f"leanSphincs candidate: FORS of {FORS_TREES} trees of height {FORS_HEIGHT} (19x9 and 23x9 for the layered "
          f"keys of 2^24 and 2^26) under WOTS+C with {V} chains of "
          f"length {Q} and T={T}; {math.log2(n_sum(V, Q, T)):.2f} bits of valid encodings, expected "
          f"{1 / ALPHA:.0f} counters; costs in Keccak-f permutations (Keccak-256)")
    C = Costs((FORS_TREES, FORS_HEIGHT))
    print(f"\nper call: derive {C.derive}, chain {C.step}, node {C.node}, WOTS+C leaf {C.wots_pk}, "
          f"digest {C.digest}, encoding of the FORS key or a root {C.encoding()} per counter")
    print(f"  FORS {FORS_TREES}x{FORS_HEIGHT}: {C.fts_verify} to verify, {fmt(C.fts_sign)} per instance to sign")
    for L, h, shape, b, ka in chosen:
        C = Costs(ka)
        if b == h:
            desc = ("one tree" if shape == "pruned" else
                    "layers " + "+".join(map(str, C.layers(h, shape))) + f", FORS {ka[0]}x{ka[1]}")
            print(f"  2^{L}, h={h} {shape} ({desc}): signature {size(h, shape, ka):,} B, verification {C.verify(h, shape)}")
        n, attack = proved(L, h, shape, b)
        life = ("not certified" if n is None else
                f"lifetime {fmt(n, up=False)} (cover attack {fmt(attack, up=False)})")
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
        for b in [h] + [bb for bb in var.kept if bb < h]:
            yield L, h, "pruned", b, var.pruned_fors(L), (h,)
        lay, ka = var.uniform[L]
        yield L, sum(lay), "layered", sum(lay), ka, lay


def proved(L, h, shape, b):
    """(proved in Lean, cover attack) of a signer-friendly configuration at 127 bits, None when not certified."""
    if shape == "layered":
        return vc.uniform_lifetime(L), vc.uniform_attack(L)
    return vc.lifetime(h, shape, b), vc.attack(h, shape, b)


# A lifetime that is not proved yet is estimated: the cover attack's lifetime over this, the margin the compact
# set was sized with. (The proved limits of 127 bits are 1.02 to 1.21 times under the cover attack's, but for
# the compact key of 2^32 that keeps 2^12 leaves, 1.38 times under it.)
MARGIN = 1.2


# The parameter sets whose limits are theorems of formal/sphincs/FORS/Main.lean.
PROVED_SETS = ("signer", "compact", "signer159", "compact159", "signer191", "compact191")


def certificate_set(var):
    """The name of a parameter set in the certificate generator (the `pset` of vc.lifetime, a key of vc.PSETS):
    "signer" and "compact" at 127 bits, "signer159", "compact159", "signer191", "compact191" at the other levels.
    None if the generator does not have the set."""
    name = var.name + ("" if var.level == 127 else str(var.level))
    return name if name in vc.PSETS else None


def cover_attack(var, h, shape, b, ka, bits):
    """The cover attack's lifetime at `bits` bits, rounded down; a layered key is attacked as the full key of
    its height and FORS shape."""
    return int(2 ** fors_log2_lifetime(h, h if shape == "layered" else b, ka[1], ka[0], bits, var.n))


def estimate(attack):
    """The estimated lifetime of a configuration with that cover attack: over MARGIN, rounded down to four
    significant digits as the proved limits are."""
    return vc.sig4(int(attack / MARGIN))


def limits(var, h, shape, b, ka):
    """The lifetimes of a configuration: `lifetime`, at the level of its parameter set, and `attack`, the cover
    attack's there; `lifetime100`, at the second target of the level (SECONDARY: 100 bits at 127). The flags
    `estimate` (for the lifetime) and `secondary_estimate` (for the one at the second target) say how a limit is
    known: False, proved in Lean (a limit pinned in the certificate generator, of a set of PROVED_SETS);
    "certified", pinned in the generator, which certifies it, with no Lean theorem yet; True, not pinned and
    estimated from the cover attack."""
    (k, a), pset, second = ka, certificate_set(var), SECONDARY[var.level]
    lifetime = attack = lifetime2 = None
    if pset:
        lifetime, attack = vc.lifetime(h, shape, b, k, a, pset=pset), vc.attack(h, shape, b, k, a, pset=pset)
        lifetime2 = vc.lifetime_bits(h, shape, b, k, a, bits=second, pset=pset)
    if attack is None:
        attack = cover_attack(var, h, shape, b, ka, var.level)
    pinned = False if pset in PROVED_SETS else "certified"
    out = dict(lifetime=lifetime, attack=attack, lifetime100=lifetime2,
               estimate=lifetime is None or pinned, secondary_estimate=lifetime2 is None or pinned)
    if lifetime is None:
        out["lifetime"] = estimate(attack)
    if lifetime2 is None:
        out["lifetime100"] = estimate(cover_attack(var, h, shape, b, ka, second))
    return out


def site_data():
    """Every configuration (parameter set and its level, lifetime, shape, kept subtree) with its figures, and
    the threshold and hardware-wallet figures, for the site. `levels`: per level, the bytes n of a hash value and
    the bits of its second target, the one of every `lifetime100` of the level (100 at 127 bits, hence the name).
    `margin`: of the lifetimes flagged as estimates (MARGIN)."""
    out = {"levels": {}, "margin": MARGIN, "configs": [], "threshold": [], "wallet": {}}
    for var in VARIANTS:
        out["levels"][str(var.level)] = dict(n=var.n, secondary_bits=SECONDARY[var.level])
        for L, h, shape, b, ka, lay in variant_configurations(var):
            C = Costs(ka, var, lay)
            lim = limits(var, h, shape, b, ka)
            lifetime, lifetime100 = lim["lifetime"], lim["lifetime100"]
            flags = dict(estimate=lim["estimate"], secondary_estimate=lim["secondary_estimate"])
            signs = {}
            for kib in (16, 1024, 16 * 1024):
                base, grind, tree = C.sign(h, shape, b, kib * 1024)
                signs[str(kib)] = round(base + tree)
            nbytes, calls = size(h, shape, ka, var, lay), C.verify_calls(h, shape)
            gas = evm_gas(var, L, shape, nbytes, calls, len(lay))
            out["configs"].append(dict(variant=var.name, level=var.level, lt=L, h=h, shape=shape, b=b,
                                       layers=list(lay), k=ka[0], a=ka[1],
                                       wots=dict(v=var.v, len=var.q, t=var.t, tries=round(1 / var.alpha)),
                                       size=nbytes, verify=C.verify(h, shape), verify_calls=calls, gas=gas,
                                       keygen=round(C.keygen(h, shape, b)), sign=signs,
                                       grind=2 ** (h - b if shape == "pruned" else 0),
                                       lifetime=lifetime, attack=lim["attack"], lifetime100=lifetime100, **flags))
            if shape == "pruned" and b == h:
                continue  # the full key is not for threshold signing
            keygen, prep = C.mpc_keygen(h, shape, b), C.mpc_prep(h, shape)
            # the Ledger signs with a 16 KiB cache: alone, or assisted from prepared instances
            base, grind, tree = C.sign(h, shape, b, 16 * 1024)
            attempt = C.grind_attempt(h, shape)
            np_ = ledger_prepared(h, C.device_online(), base + tree, b if shape == "pruned" else h, attempt)
            ands = KECCAK_ANDS[var.n]
            out["threshold"].append(dict(variant=var.name, level=var.level, lt=L, h=h, shape=shape, b=b,
                                         lifetime=lifetime, lifetime100=lifetime100, **flags,
                                         keygen=round(keygen), prep=round(prep),
                                         grind=2**h // THRESHOLD_PREPARED, grind_attempt=attempt, and_depth=AND_DEPTH,
                                         keygen_rounds=rounds(var.q - 1),
                                         prep_rounds=rounds(1 if shape == "pruned" else var.q - 1),
                                         ledger_prep=math.ceil(C.ledger_prep(h, shape, b)), device_online=C.device_online(),
                                         ledger_prepared=np_, ledger_grind=2**h // np_,
                                         keygen_gb=keygen * ands * BITS_PER_AND / 8 / 1e9,
                                         prep_mb=prep * ands * BITS_PER_AND / 8 / 1e6))
    out["committees"] = COMMITTEES
    out["rates"] = DEVICES
    out["wallet"] = dict(prepared=THRESHOLD_PREPARED, stark_verify=STARK_VERIFY, stark_verify_s=STARK_VERIFY_SECONDS,
                         host_rate=HOST_RATE, device_rate=DEVICE_RATE)
    return out


# Threshold signing (DKG, no dealer) and hardware wallets. The MPC builds the XMSS part only
# (the top layer, or the kept subtree); before a message it prepares a random instance (its FORS key,
# WOTS+C signatures, lower trees and path), one per signature, and online the signers grind onto it in the
# clear, about 2^h attempts (cheap in the clear), and open only the k FORS secrets the message selects.
THRESHOLD_PREPARED = 1
# The hardware wallet prepares at least PREPARED instances, and enough that the host grinds and proves at most
# HOST_GRIND digests (HOST_GRIND_TOP at the largest height, so that the device prepares 4 times fewer instances).
PREPARED = 16
HOST_GRIND = 2**20
HOST_GRIND_TOP = 2**22
MAX_HEIGHT = max(h for var in VARIANTS for h in var.heights())  # the tallest key of both parameter sets: 28


def wallet_prepared(h):
    return max(PREPARED, 2**h // (HOST_GRIND_TOP if h == MAX_HEIGHT else HOST_GRIND))


def shown_time(s):
    """A time as the site writes it, rounded up, to one decimal under 10 and to a whole number from 10 (2.8 min,
    42 s, 445 µs), in h, min, s, ms or µs (the site's `time`)."""
    def num(v):
        return str(math.ceil(v - 1e-9)) if v >= 10 else f"{math.ceil(v * 10 - 1e-9) / 10:.1f}".removesuffix(".0")
    units = [(3600, "h", math.inf), (60, "min", 60), (1, "s", 60), (1e-3, "ms", 1000), (1e-6, "µs", 1000)]
    i = 0
    while i < len(units) - 1 and s < units[i][0]:
        i += 1
    if i > 0 and float(num(s / units[i][0])) >= units[i][2]:
        i -= 1
    return num(s / units[i][0]) + " " + units[i][1]


def ledger_prepared(h, device_online, alone, instance_bits, attempt):
    """The instances the Ledger prepares for a configuration: wallet_prepared(h), doubled while assisted signing is
    slower online than the Ledger signing alone, if it can win visibly at all (`device_online` and `alone`, in
    permutations; the STARK verification alone takes STARK_VERIFY_SECONDS), up to the 2^instance_bits instances
    there are (2^b for a pruned key, 2^h for a layered one). The host proves `attempt` permutations per digest it
    grinds (Costs.grind_attempt: call 0, which holds the index)."""
    rate = DEVICES["Ledger Nano S+"]
    p = min(wallet_prepared(h), 2**instance_bits)
    o, a = device_online, alone
    if not (STARK_VERIFY_SECONDS + o / rate < a / rate
            and shown_time(STARK_VERIFY_SECONDS + o / rate) != shown_time(a / rate)):
        return p
    def slower(p):  # not faster as the site shows the two times (shown_time)
        online = max(1, round(2**h / p)) * attempt / HOST_RATE + STARK_VERIFY_SECONDS + o / rate
        return online >= a / rate or shown_time(online) == shown_time(a / rate)
    while p < 2**instance_bits and slower(p):
        p *= 2
    return p

# AND gates of one Keccak-f[1600] call with a public part and a truncated output, by the bytes n of a hash value:
# 36,288 for a 16-byte secret after P || ADRS, 36,640 for 20 bytes and 36,992 for 24 (scripts/keccak_circuit.py),
# rounded up.
KECCAK_ANDS = {16: 36_300, 20: 36_700, 24: 37_000}
AND_DEPTH = 24  # of one Keccak-f call: one layer of AND gates per round (XOR and rotations are free)
# Traffic of honest-majority MPC with malicious security (with abort), per AND gate and per operator: about 1 bit,
# the semi-honest cost of replicated sharing among three parties (Araki et al., CCS 2016), the malicious check
# being sublinear (Boyle et al., CCS 2019; Goyal and Song, CRYPTO 2020).
BITS_PER_AND = 1


# The committees t-of-(2t - 1) the site shows. Replicated sharing over GF(2) generalizes to n = 2t - 1 operators
# through one collector, at (n - 1) + (t - 1) bits per AND gate in all, so ((n - 1) + (t - 1)) / n per operator
# (1 for 2-of-3, 1.2 for 3-of-5), and at two rounds per layer of AND gates instead of one from 3-of-5 on. The
# traffic and the rounds of a threshold entry are those of 2-of-3: a committee multiplies the traffic by its
# bits_per_and, and the rounds per layer of AND gates (all but the round that opens) by its rounds_per_layer.
def committee(t):
    n = 2 * t - 1
    return dict(t=t, n=n, bits_per_and=(n - 1 + t - 1) / n, rounds_per_layer=1 if t == 2 else 2)


COMMITTEES = [committee(2), committee(3)]
assert COMMITTEES[0]["bits_per_and"] == BITS_PER_AND


# Communication rounds of the MPC: one per layer of AND gates, the hash chains of every key in parallel and their
# steps one after another (Q - 1 at key generation; in preprocessing, 1 for the FORS leaves of a pruned key,
# Q - 1 with the lower layers of a layered key), then one to open.
def rounds(steps):
    return steps * AND_DEPTH + 1
STARK_VERIFY = 10_000  # permutations to verify the STARK of a least grinding index on the device
STARK_VERIFY_SECONDS = 3  # assumed time of that verification on the device
# Keccak-f permutations per second a STARK prover proves: the host's proof of the grinding, and signature aggregation
HOST_RATE = 500_000
DEVICE_RATE = 5.8e3  # Keccak-f permutations per second of a Ledger Nano S+ (hwbench)

# Keccak-f permutations per second of each device. The Ledger Nano S+ is measured (hwbench:
# github.com/TomWambsgans/hardware-wallet-benchmark); the CPUs are a laptop and a server, all cores.
DEVICES = {"Ledger Nano S+": DEVICE_RATE, "laptop": 2**27, "server": 2**29}


def threshold(lts):
    print("threshold: the k FORS secrets the message selects opened per signature")
    for L in lts:
        for shape in ("pruned", "layered"):
            h, ka = (L - 4, (FORS_TREES, FORS_HEIGHT)) if shape == "pruned" else UNIFORM[L]
            b = 12 if shape == "pruned" else h
            C = Costs(ka)
            keygen, prep = C.mpc_keygen(h, shape, b), C.mpc_prep(h, shape)
            ledger = C.ledger_prep(h, shape, b)
            gb = keygen * KECCAK_ANDS[N] * BITS_PER_AND / 8 / 1e9
            pm = prep * KECCAK_ANDS[N] * BITS_PER_AND / 8 / 1e6
            label = f"pruned b={b}" if shape == "pruned" else f"layered, FORS {ka[0]}x{ka[1]}"
            print(f"  2^{L}, h={h} {label}: keygen MPC {fmt(keygen)} permutations ({fmt(gb)} GB per operator); "
                  f"preprocessing {fmt(prep)} per signature ({math.ceil(pm)} MB; on a hardware wallet, which also "
                  f"signs with WOTS+C, {fmt(ledger)}); online grinding {fmt(2 ** h / THRESHOLD_PREPARED)} attempts")
    # The alternative for a pruned key: every FORS instance of the kept subtree prepared at key generation, once.
    C = Costs((FORS_TREES, FORS_HEIGHT))
    instances = 2**12 * (C.mpc_prep(24, "pruned") - C.step) * KECCAK_ANDS[N] * BITS_PER_AND / 8 / 1e12
    lifetime = vc.lifetime(24, "pruned", 12) * C.mpc_prep(24, "pruned") * KECCAK_ANDS[N] * BITS_PER_AND / 8 / 1e12
    # rounded against the alternative: its cost up, the preprocessing it saves down
    print(f"threshold, every FORS instance at keygen (h=24, b=12): {math.ceil(instances * 100) / 100:.2f} TB per operator "
          f"once, against {math.floor(lifetime * 10) / 10:.1f} TB of preprocessing over the lifetime")
    att = C.grind_attempt(20, "pruned")
    print(f"hardware wallet: the device prepares max({PREPARED}, 2^h / 2^{HOST_GRIND.bit_length() - 1}) instances (2^h / 2^{HOST_GRIND_TOP.bit_length() - 1} at h = {MAX_HEIGHT}) and the host grinds "
          f"2^h / that many digests, {att} permutation{"s" if att > 1 else ""} each with FORS {FORS_TREES}x{FORS_HEIGHT} "
          f"({', '.join(f'h={h}: {wallet_prepared(h)} prepared, {fmt(2 ** h / wallet_prepared(h))} digests, '
          f'{shown_time(2 ** h / wallet_prepared(h) * att / HOST_RATE)} to prove' for h in HEIGHTS)});"
          f" the device verifies the STARK in about {fmt(STARK_VERIFY)} permutations, counted as {STARK_VERIFY_SECONDS} s")

if __name__ == "__main__":
    main()
