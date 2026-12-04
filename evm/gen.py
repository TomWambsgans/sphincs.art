#!/usr/bin/env python3
"""EVM verifiers of every configuration of the site, with test vectors, and their measured gas.

For each configuration (scripts/scheme.py: three security levels, both parameter sets, every lifetime, pruned
and uniform) this
writes src/<Name>.sol, a verifier in inline assembly with the parameters as literals, and test/<Name>.t.sol,
a Foundry test that checks a valid signature, logs the gas of one verification, and checks that tampered
signatures are rejected (a bit of every byte, every bit of the key, the message and the counters, other
lengths, a signature whose bottom layer is signed at a sum that is not the target, and signatures made for a
root that differs in one bit). A
verifier does not depend on the subtree a pruned key keeps. The signatures come from the reference signer
below (Python, slow, any parameter set) and, for the signer-friendly configurations, from crates/sphincs as
well (vectors/<Name>.json, written by its example evm_vectors), so those verifiers are checked against the
Rust implementation.

The scheme is the one of crates/sphincs (Th = Keccak-256(P || ADRS || payload) truncated
to n bytes, FIPS 205's 32-byte address; the digest calls are P || root || m || BE32(i) || R, read index
first), with the WOTS+C code as a parameter: chains of 2^w positions (8n / w chains) and target sum T.

The hash size n is a parameter too: 16 bytes (127 bits, crates/sphincs), 20 (159 bits) or 24 (191 bits). Every
hash value, node, secret, the randomizer R and P are n bytes, the digits of a WOTS+C code are the first 8n bits
of its encoding hash, most significant digit first, a digest call still gives 32 bytes, and
the public key P || root is 2n bytes. At n = 16 the key is one word, `verify(bytes32 pk, bytes32 m, bytes sig)`;
at n > 16 it is two, `verify(bytes32 P, bytes32 root, bytes32 m, bytes sig)`, P and the root left-aligned, and
the 32 - n low bytes of each word must be zero: the verifier returns false otherwise, so a key has one
encoding. (The signer's derivations, which a verifier does not see: at n = 16 one derivation gives two
secrets, at n > 16 one.) The Rust crate has n = 16 only: the other verifiers are checked against the Python
reference.

    cargo run --release --example evm_vectors -- evm/vectors
    python3 evm/gen.py                 writes src/ and test/ (needs pycryptodome)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json, which scripts/scheme.py reads

The gas of a verifier is that of a call to it from the test contract, the address warm: the same for every
signature within about 0.5% (the target sum fixes the number of chain steps); gas.json keeps the largest of its
test vectors.
"""

import json
import os
import re
import subprocess
import sys
from multiprocessing import Pool

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "scripts"))
import scheme

WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF, WOTS_ENC, SURROGATE = 0, 1, 2, 3, 4, 5, 6, 7, 11


def H(data):
    return keccak.new(digest_bits=256, data=data).digest()


def adrs(layer, tree, typ, keypair=0, word2=0, word3=0):
    return (layer.to_bytes(4, "big") + tree.to_bytes(12, "big") + typ.to_bytes(4, "big")
            + keypair.to_bytes(4, "big") + word2.to_bytes(4, "big") + word3.to_bytes(4, "big"))


def th(P, address, payload):
    """The tweakable hash, truncated to n bytes: the length of P."""
    return H(P + address + payload)[:len(P)]


class Scheme:
    """layers: the layer heights, bottom first; kept: the height of the top layer's kept subtree; n: the bytes
    of a hash value."""

    def __init__(self, name, layers, w, T, k, a, kept=None, note="", n=16):
        assert w in (2, 4) and n in (16, 20, 24)
        self.name, self.layers, self.w, self.T, self.k, self.a, self.note = name, layers, w, T, k, a, note
        self.n = n
        self.d, self.c, self.v = len(layers), 1 << w, 8 * n // w
        self.h, self.h0, self.top = sum(layers), layers[0], layers[-1]
        self.kept = self.top if kept is None else kept
        self.tb, self.lb = -(-(self.h - self.h0) // 8), -(-self.h0 // 8)
        self.calls = -(-(8 * (self.tb + self.lb) + k * a) // 256)
        self.sig_size = n + k * (a + 1) * n + sum(4 + n * self.v + n * hl for hl in layers)

    def below(self, layer):
        return sum(self.layers[:layer])

    # WOTS+C
    def wots_secrets(self, layer, tree, leaf):
        if self.n > 16:                         # one derivation, one secret
            return [H(self.P + adrs(layer, tree, WOTS_PRF, leaf, i) + self.seed)[:self.n] for i in range(self.v)]
        out = []
        for t in range((self.v + 1) // 2):
            o = H(self.P + adrs(layer, tree, WOTS_PRF, leaf, 2 * t) + self.seed)
            out += [o[:16], o[16:]]
        return out[:self.v]

    def chain(self, layer, tree, leaf, i, start, steps, value):
        prefix = self.P + adrs(layer, tree, WOTS_HASH, leaf, i)[:-4]
        for j in range(start, start + steps):
            value = H(prefix + j.to_bytes(4, "big") + value)[:self.n]
        return value

    def wots_leaf(self, layer, tree, leaf):
        secrets = self.wots_secrets(layer, tree, leaf)
        ends = b"".join(self.chain(layer, tree, leaf, i, 0, self.c - 1, secrets[i]) for i in range(self.v))
        return th(self.P, adrs(layer, tree, WOTS_PK, leaf), ends)

    def digits(self, h32):
        bits = int.from_bytes(h32, "big")
        return [(bits >> (256 - self.w * (i + 1))) & (self.c - 1) for i in range(self.v)]

    def codeword(self, h32):
        x = self.digits(h32)
        return x if sum(x) == self.T else None

    def wots_sign(self, layer, tree, leaf, message, total=None):
        """`total`: the sum of the digits signed, the target sum unless a test asks for a signature to reject."""
        counter, prefix = 0, self.P + adrs(layer, tree, WOTS_ENC, leaf) + message
        while sum(x := self.digits(H(prefix + counter.to_bytes(4, "big")))) != (self.T if total is None else total):
            counter += 1
        secrets = self.wots_secrets(layer, tree, leaf)
        return counter.to_bytes(4, "big") + b"".join(
            self.chain(layer, tree, leaf, i, 0, x[i], secrets[i]) for i in range(self.v))

    def levels(self, layer, tree, leaves, first=0):
        out = [leaves]
        for level in range(1, len(leaves).bit_length()):
            below, f = out[-1], first >> level
            out.append([th(self.P, adrs(layer, tree, TREE, 0, level, f + j), below[2 * j] + below[2 * j + 1])
                        for j in range(len(below) // 2)])
        return out

    # FORS
    def fors(self, tree, keypair, leaves):
        a, roots, opening = self.a, [], b""
        for c, s in enumerate(leaves):
            secrets = []
            for u in range(1 << (a - 1) if self.n == 16 else 0):    # one derivation, two secrets
                o = H(self.P + adrs(0, tree, FORS_PRF, keypair, 0, (c << a) + 2 * u) + self.seed)
                secrets += [o[:16], o[16:]]
            if self.n > 16:                     # one derivation, one secret
                secrets = [H(self.P + adrs(0, tree, FORS_PRF, keypair, 0, (c << a) + j) + self.seed)[:self.n]
                           for j in range(1 << a)]
            lv = [[th(self.P, adrs(0, tree, FORS_TREE, keypair, 0, (c << a) + j), secrets[j]) for j in range(1 << a)]]
            for z in range(1, a + 1):
                below = lv[-1]
                lv.append([th(self.P, adrs(0, tree, FORS_TREE, keypair, z, (c << (a - z)) + j),
                              below[2 * j] + below[2 * j + 1]) for j in range(len(below) // 2)])
            roots.append(lv[a][0])
            opening += secrets[s] + b"".join(lv[z][(s >> z) ^ 1] for z in range(a))
        return th(self.P, adrs(0, tree, FORS_ROOTS, keypair), b"".join(roots)), opening

    # the digest
    def digest(self, P, root, m, R):
        return b"".join(H(P + root + m + i.to_bytes(4, "big") + R) for i in range(self.calls))

    def fields(self, D):
        tb, lb, o = self.tb, self.lb, 8 * (self.tb + self.lb)
        tree = int.from_bytes(D[:tb], "big") & ((1 << (self.h - self.h0)) - 1) if tb else 0
        leaf = int.from_bytes(D[tb:tb + lb], "big") & ((1 << self.h0) - 1)
        bits, total = int.from_bytes(D, "big"), 8 * len(D)
        leaves = [(bits >> (total - o - self.a * (c + 1))) & ((1 << self.a) - 1) for c in range(self.k)]
        return (tree << self.h0) | leaf, leaves

    # Gen, Sign, Ver
    def keygen(self, seed):
        self.seed, self.P = seed, H(b"leanSPHINCS" + seed + b"\x00")[:self.n]
        t, b, top = self.top, self.kept, self.d - 1
        self.start = (int.from_bytes(self.P[:8], "little") & ((1 << (t - b)) - 1)) << b
        self.top_levels = self.levels(top, 0, [self.wots_leaf(top, 0, self.start + j) for j in range(1 << b)], self.start)
        node, self.surrogates = self.top_levels[b][0], []
        for level in range(b, t):
            surrogate = th(self.P, adrs(0, 0, SURROGATE, 0, level), seed)
            self.surrogates.append(surrogate)
            j = self.start >> level
            left, right = (node, surrogate) if j & 1 == 0 else (surrogate, node)
            node = th(self.P, adrs(top, 0, TREE, 0, level + 1, j >> 1), left + right)
        self.root = node
        return self.P + self.root

    def sign(self, m, off_sum=False, root=None):
        """For the tests, signatures to reject. `off_sum`: the bottom layer is signed at the sum T - 1, which only
        the sum check rejects. `root`: the digest takes this root, so the signature is one of the key (P, root),
        which only the comparison with the root rejects."""
        below_top, i = self.below(self.d - 1), 0
        while True:
            R = H(b"R" + self.seed + m + i.to_bytes(8, "big"))[:self.n]
            idx, leaves = self.fields(self.digest(self.P, root or self.root, m, R))
            if (idx >> below_top) >> self.kept == self.start >> self.kept:
                break
            i += 1
        message, opening = self.fors(idx >> self.h0, idx & ((1 << self.h0) - 1), leaves)
        sig = R + opening
        for layer, height in enumerate(self.layers):
            e = idx >> self.below(layer)
            tree, leaf = e >> height, e & ((1 << height) - 1)
            sig += self.wots_sign(layer, tree, leaf, message, self.T - 1 if off_sum and layer == 0 else None)
            if layer == self.d - 1:
                local = leaf - self.start
                path = [self.top_levels[z][(local >> z) ^ 1] if z < self.kept else self.surrogates[z - self.kept]
                        for z in range(height)]
                message = self.root
            else:
                lv = self.levels(layer, tree, [self.wots_leaf(layer, tree, j) for j in range(1 << height)])
                path, message = [lv[z][(leaf >> z) ^ 1] for z in range(height)], lv[height][0]
            sig += b"".join(path)
        assert len(sig) == self.sig_size
        return sig

    def verify(self, pk, m, sig):
        """The reference verifier; also returns the number of hash calls. `pk` is P || root, 2n bytes."""
        n = self.n
        if len(sig) != self.sig_size or len(pk) != 2 * n:
            return False, 0
        P, root, at, calls = pk[:n], pk[n:], n, self.calls
        idx, leaves = self.fields(self.digest(P, root, m, sig[:n]))
        tree, keypair, roots = idx >> self.h0, idx & ((1 << self.h0) - 1), []
        for c, s in enumerate(leaves):
            node = th(P, adrs(0, tree, FORS_TREE, keypair, 0, (c << self.a) + s), sig[at:at + n])
            for z in range(1, self.a + 1):
                sibling = sig[at + n * z:at + n * z + n]
                left, right = (node, sibling) if (s >> (z - 1)) & 1 == 0 else (sibling, node)
                node = th(P, adrs(0, tree, FORS_TREE, keypair, z, (c << (self.a - z)) + (s >> z)), left + right)
            roots.append(node)
            at += n * (self.a + 1)
            calls += self.a + 1
        message = th(P, adrs(0, tree, FORS_ROOTS, keypair), b"".join(roots))
        calls += 1
        for layer, height in enumerate(self.layers):
            e = idx >> self.below(layer)
            tree, leaf = e >> height, e & ((1 << height) - 1)
            x = self.codeword(H(P + adrs(layer, tree, WOTS_ENC, leaf) + message + sig[at:at + 4]))
            if x is None:
                return False, calls
            at += 4
            ends = b""
            for i in range(self.v):
                value, prefix = sig[at:at + n], P + adrs(layer, tree, WOTS_HASH, leaf, i)[:-4]
                for j in range(x[i], self.c - 1):
                    value = H(prefix + j.to_bytes(4, "big") + value)[:n]
                ends += value
                at += n
            node = th(P, adrs(layer, tree, WOTS_PK, leaf), ends)
            calls += 2 + self.v * (self.c - 1) - self.T
            for level in range(height):
                sibling = sig[at:at + n]
                left, right = (node, sibling) if (leaf >> level) & 1 == 0 else (sibling, node)
                node = th(P, adrs(layer, tree, TREE, 0, level + 1, leaf >> (level + 1)), left + right)
                at += n
            calls += height
            message = node
        return message == root, calls


def defined(n, v, q, t, layers, k, a):
    """What the definition of the scheme gives for a configuration (`layers` top first), whatever the code
    below does: (the bytes of a signature, the hash calls of a verification).

    A signature is R, k FORS openings (a secret and a path of a nodes), and per layer a 4-byte counter, v chain
    values and a path. A verification hashes the digest (32 bytes a call: the index of the bottom tree and of
    its leaf, each in whole bytes, then k leaves of a bits), k FORS leaves and their paths, the FORS key, and
    per layer the encoding, the chain steps left after the target sum, the one-time key and the path."""
    h, d = sum(layers), len(layers)
    size = n + k * (1 + a) * n + sum(4 + v * n + hl * n for hl in layers)
    digest_bytes = -(-(h - layers[-1]) // 8) + -(-layers[-1] // 8) + -(-(k * a) // 8)
    calls = -(-digest_bytes // 32) + k * (1 + a) + 1 + d * (1 + (q - 1) * v - t + 1) + h
    return size, calls


def configs():
    """A Scheme per configuration of scripts/scheme.py (every parameter set of every level; a pruned key's kept
    subtree aside), its sizes and hash calls counted again here (`defined`). The reference signer keeps a subtree
    of height 8 of a pruned key."""
    out = []
    for var in scheme.VARIANTS:
        n = var.n
        assert var.q in (4, 16) and var.v * (var.q.bit_length() - 1) == 8 * n, (var.name, var.level)
        code = "WOTS+C %d chains of length %d, target sum %d" % (var.v, var.q, var.t)
        level = "" if var.level == 127 else "%d bits (hash values of %d bytes), " % (var.level, n)
        for L, h, shape, b, (k, a), lay in scheme.variant_configurations(var):
            if shape == "pruned" and b != h:
                continue
            # "layered" is the name scripts/scheme.py and gas.json give a uniform key
            note = level + ("pruned 2^%d: one tree of height %d" % (L, h) if shape == "pruned" else
                            "uniform 2^%d: layers %s" % (L, "+".join(map(str, lay)))) + ", FORS %dx%d; %s" % (k, a, code)
            s = Scheme(scheme.verifier_name(var, L, shape), list(lay)[::-1], var.q.bit_length() - 1, var.t, k, a,
                       kept=8 if shape == "pruned" else None, note=note, n=n)
            s.variant, s.lifetime, s.shape, s.level = var.name, L, shape, var.level
            C = scheme.Costs((k, a), var, lay)
            assert (s.v, s.c) == (var.v, var.q) and s.sig_size == scheme.size(h, shape, (k, a), var, lay), s.name
            s.expected_calls = C.verify_calls(h, shape)
            assert (s.sig_size, s.expected_calls) == defined(n, var.v, var.q, var.t, lay, k, a), s.name
            out.append(s)
    assert len(out) == 60 and len({s.name for s in out}) == 60
    return out


CONFIGS = configs()


def verifier_source(s):
    """The Solidity source of the verifier of a parameter set: inline assembly, loops unrolled.

    Memory, n being the bytes of a hash value: P at 0x00, the 32-byte address after it, the payload after
    that, so a chain step or a FORS leaf hashes 2n + 32 bytes from 0 and a node 3n + 32:

         n    address   payload   keccak256(0, .) of a step   of a node   chain, step (mstore8)
        16     0x10      0x30              0x40                 0x50          0x2b, 0x2f
        20     0x14      0x34              0x48                 0x5c          0x2f, 0x33
        24     0x18      0x38              0x50                 0x68          0x33, 0x37

    A hash value stays a 32-byte word whose first n bytes count: `mstore(payload, h)` puts it where the next
    hash reads it (the 32 - n bytes written after it are either overwritten or past the hashed length), so no
    value is shifted or masked. An address is written whole (one `mstore` after P, which also covers what a
    32-byte write of P left after its n bytes) or by its low bytes (`mstore8`): the chain, the step.

    A node of a path hashes the value and its sibling, the value on the left or on the right by the low bit
    of its index: the value is written first, as a word, and the sibling is then copied from the calldata,
    n bytes exactly, on the other side (on the right it overwrites the tail of the value; on the left the
    tail of the value is past the hashed length). At n = 16 the two places differ by a shift of that bit. At
    n > 16 they do not (20 and 24 are not powers of two), and the place is read in a constant instead:
    `byte(bit, payload | payload + n | 0...)`, 6 gas where a multiplication by n would take 8.

    The digest input is P | root | m | BE32(i) | R at 0, n, 2n, 2n + 32, 2n + 36: P, the root and m are words
    written in that order, each over the tail of the one before (at n = 16 P | root is the one word `pk`),
    and the counter with R is one word, the first 28 bytes of the signature after 4 zero bytes; 3n + 36 bytes
    are hashed.

    Three regions: the scratch space above, up to 0x80 (the last byte written is at 2n + 63); LEAF, the input
    of a one-time key (P | ADRS | the chain ends); ROOTS, the input of the FORS key (P | ADRS | the roots).
    Chain ends and roots are stored as words at steps of n bytes, each over the tail of the one before; the
    tail of the last is in the gap left before the next region.

    The digits of a WOTS+C code are the first 8n bits of its encoding hash; their sum is taken in lanes over
    the whole code. With chains of length 4 at n = 24 the 24 byte lanes (at most 12 each) could carry into one
    another in the final multiplication, so they are folded once more, into 12 lanes of 16 bits.

    At n > 16 the key is the two words P and root, left-aligned, whose 32 - n low bytes must be zero: those of
    the root because the root computed, masked to its n bytes, is compared with the whole word; those of P by
    one `shl` in the result. (Neither enters a hash: an address or m is written over them.)"""
    A, K, W, V, C1, N = s.a, s.k, s.w, s.v, s.c - 1, s.n
    AD, PL = N, N + 32                          # where the address and the payload start
    STEP, NODE = PL + N, PL + 2 * N             # the bytes hashed by a chain step or a FORS leaf, and by a node
    # The address is assembled by `or` without masks, and the sum is checked in lanes: the fields must fit.
    assert max(s.layers) <= 32 and K << A <= 1 << 32 and V <= 256 and s.T < (1 << 8 if W == 2 else 1 << 16)
    o = 8 * (s.tb + s.lb)                       # the bit where the FORS leaves start in the digest
    LEAF = 0x80                                 # P | ADRS(WOTS_PK) | the chain ends
    ROOTS = (LEAF + PL + N * V + 0x20 + 31) // 32 * 32             # P | ADRS(FORS_ROOTS) | the roots
    assert 2 * N + 64 <= LEAF                   # the scratch space: a node's value on the right, the digest's R
    fail = "{ mstore(0, 0) return(0, 32) }"

    def step(j):
        return "mstore8(%#x, %s) mstore(%#x, keccak256(0, %#x))" % (AD + 31, j, PL, STEP)

    if s.c <= 8:                                # nested tests that fall through: the steps from position x
        steps = "if iszero(x) { %s }" % step(0)
        for j in range(1, C1):
            steps = "if lt(x, %d) { %s %s }" % (j + 1, steps, step(j))
    else:                                       # the c - 1 - x steps from position x, by the bits of their number
        blocks, bit = [], s.c >> 1
        while bit:
            body = " ".join(step("j" if i == 0 else "add(j, %d)" % i) for i in range(bit))
            blocks.append("if and(n, %d) { %s%s }" % (bit, body, " j := add(j, %d)" % bit if bit > 1 else ""))
            bit >>= 1
        steps = "let n := sub(%d, x) let j := x\n                    " % C1 + "\n                    ".join(blocks)
    chains = ""
    for i in range(V):
        chains += f"""                {{
                    let x := {"and(shr(%d, digits), %#x)" % (256 - W * (i + 1), C1) if i else "shr(%d, digits)" % (256 - W)}
                    calldatacopy({PL:#x}, add(p, {4 + N * i}), {N})
                    mstore8({AD + 27:#x}, {i})
                    {steps}
                    mstore({LEAF + PL + N * i:#x}, mload({PL:#x}))
                }}
"""

    def level(index, z, offset):
        if N == 16:
            return f"""                {{
                    let b := shl(4, and({index}, 1))
                    {index} := shr(1, {index})
                    mstore(add(0x30, b), h)
                    calldatacopy(sub(0x40, b), add(p, {offset}), 16)
                    mstore(0x10, or(or(base, {z << 32:#x}), {index}))
                    h := keccak256(0, 0x50)
                }}
"""
        # `b`: where the value goes, the payload's first or second place; the sibling goes to the other
        return f"""                {{
                    let b := byte(and({index}, 1), {(PL << 8 | PL + N) << 240:#x})
                    {index} := shr(1, {index})
                    mstore(b, h)
                    calldatacopy(sub({2 * PL + N:#x}, b), add(p, {offset}), {N})
                    mstore({AD:#x}, or(or(base, {z << 32:#x}), {index}))
                    h := keccak256(0, {NODE:#x})
                }}
"""

    # The sum of the digits, in parallel over the 8n-bit codeword.
    ones = lambda lane, n: sum(1 << (lane * i) for i in range(n))
    if W == 2 and 12 * N < 256:                 # byte lanes of at most 12: their sum fits a byte
        sum_code = f"""                {{
                    let d := shr({256 - 8 * N}, digits)
                    d := add(and(d, {ones(4, 2 * N) * 3:#x}), and(shr(2, d), {ones(4, 2 * N) * 3:#x}))
                    d := and(add(d, shr(4, d)), {ones(8, N) * 15:#x})
                    if iszero(eq(and(shr({8 * N - 8}, mul(d, {ones(8, N):#x})), 0xff), {s.T})) {fail}
                }}"""
    elif W == 2:                                # one more fold: 16-bit lanes of at most 24
        sum_code = f"""                {{
                    let d := shr({256 - 8 * N}, digits)
                    d := add(and(d, {ones(4, 2 * N) * 3:#x}), and(shr(2, d), {ones(4, 2 * N) * 3:#x}))
                    d := and(add(d, shr(4, d)), {ones(8, N) * 15:#x})
                    d := and(add(d, shr(8, d)), {ones(16, N // 2) * 255:#x})
                    if iszero(eq(and(shr({8 * N - 16}, mul(d, {ones(16, N // 2):#x})), 0xffff), {s.T})) {fail}
                }}"""
    else:                                       # 16-bit lanes of at most 60
        sum_code = f"""                {{
                    let d := shr({256 - 8 * N}, digits)
                    d := add(and(d, {ones(8, N) * 15:#x}), and(shr(4, d), {ones(8, N) * 15:#x}))
                    d := add(and(d, {ones(16, N // 2) * 255:#x}), and(shr(8, d), {ones(16, N // 2) * 255:#x}))
                    if iszero(eq(and(shr({8 * N - 16}, mul(d, {ones(16, N // 2):#x})), 0xffff), {s.T})) {fail}
                }}"""
    assert N % 2 == 0 and V * C1 < (1 << 8 if W == 2 and 12 * N < 256 else 1 << 16)       # no lane carries

    fors_levels = "".join(level("t", z, N * z) for z in range(1, A + 1))
    paths = ""
    for height in sorted(set(s.layers)):
        paths += f"""
            /// The root of a tree of height {height} from its leaf `e` (hash `h`) and the path at `p`; `base` is its TREE address.
            function path{height}(h0, e, p, base) -> h {{
                h := h0
{"".join(level("e", z, N * (z - 1)) for z in range(1, height + 1))}            }}
"""

    def digest_bits(at, n):
        """The n digest bits from bit `at`, as an expression."""
        mask = (1 << n) - 1
        if at + n <= 256:
            return "and(shr(%d, d0), %#x)" % (256 - at - n, mask)
        if at >= 256:
            return "and(shr(%d, d1), %#x)" % (512 - at - n, mask)
        return "and(or(shl(%d, d0), shr(%d, d1)), %#x)" % (at + n - 256, 512 - at - n, mask)

    trees = ""
    for c in range(K):
        trees += "            mstore(%#x, fors(or(%#x, %s), add(p, %d), base))\n" % (
            ROOTS + PL + N * c, c << A, digest_bits(o + A * c, A), N + N * (A + 1) * c)
    at = N + N * (A + 1) * K
    layer_code = ""
    for layer, height in enumerate(s.layers):
        if layer:
            layer_code += f"""            leaf := and(tree, {(1 << height) - 1:#x})
            tree := shr({height}, tree)
            lay := or({layer << 224:#x}, shl(128, tree))
"""
        layer_code += f"""            h := wots(h, add(p, {at}), or(lay, shl(64, leaf)))
            h := path{height}(h, leaf, add(p, {at + 4 + N * V}), or(lay, {TREE << 96:#x}))
"""
        at += 4 + N * V + N * height
    assert at == s.sig_size and s.calls <= 2
    digest = "            let d0 := keccak256(0, %#x)\n" % (3 * N + 36)
    if s.calls == 2:
        digest += "            mstore8(%#x, 1)\n            let d1 := keccak256(0, %#x)\n" % (2 * N + 35, 3 * N + 36)
    tree_field = digest_bits(0, 8 * s.tb).replace("%#x" % ((1 << (8 * s.tb)) - 1), "%#x" % ((1 << (s.h - s.h0)) - 1)) if s.tb else "0"
    if N == 16:
        doc = "`pk` is P (16 bytes) then the root (16 bytes)."
        key, key_stores = "bytes32 pk", "            mstore(0x00, pk)\n            mstore(0x20, m)\n"
        P, result = "pk", "eq(shr(128, h), and(pk, %#x))" % ((1 << 128) - 1)
    else:
        doc = (f"`P` and `root` are the halves of the public key, {N} bytes each, at the start of\n"
               f"/// their words: the {32 - N} bytes after them must be zero, or the signature is rejected.")
        key = "bytes32 P, bytes32 root"
        key_stores = f"            mstore(0x00, P)\n            mstore({N:#x}, root)\n            mstore({2 * N:#x}, m)\n"
        P = "P"
        result = "and(eq(and(h, %#x), root), iszero(shl(%d, P)))" % (((1 << 8 * N) - 1) << (256 - 8 * N), 8 * N)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. {s.note}.
pragma solidity ^0.8.24;

/// Verifies a {s.sig_size}-byte signature. {doc}
contract {s.name} {{
    function verify({key}, bytes32 m, bytes calldata sig) external pure returns (bool) {{
        assembly {{
            // Memory: P at 0x00, the address at {AD:#x}, the payload from {PL:#x} (see evm/gen.py). The block uses memory
            // from 0 without allocating, free-memory pointer included, and always ends in `return`: not to be inlined.
            // {LEAF:#x}: the input of a one-time leaf. {ROOTS:#x}: the input of the FORS key.

            /// The root of the FORS tree of the leaf of tree index `t`, whose secret and path are at `p`.
            function fors(t, p, base) -> h {{
                calldatacopy({PL:#x}, p, {N})
                mstore({AD:#x}, or(base, t))
                h := keccak256(0, {STEP:#x})
{fors_levels}            }}

            /// The leaf of the WOTS+C key of address `base` from its signature of `M` at `p`.
            function wots(M, p, base) -> h {{
                mstore({AD:#x}, or(base, {WOTS_ENC << 96:#x}))
                mstore({PL:#x}, M)
                calldatacopy({STEP:#x}, p, 4)
                let digits := keccak256(0, {STEP + 4:#x})
                mstore({LEAF + AD:#x}, or(base, {WOTS_PK << 96:#x}))
                mstore({AD:#x}, base)
{sum_code}
{chains}
                h := keccak256({LEAF:#x}, {PL + N * V})
            }}
{paths}
            if iszero(eq(sig.length, {s.sig_size})) {fail}
            let p := sig.offset
            // the digest: keccak256(P | root | m | BE32(i) | R)
{key_stores}            mstore({2 * N + 32:#x}, shr(32, calldataload(p)))
{digest}            let tree := {tree_field}
            let leaf := {digest_bits(8 * s.tb, 8 * s.lb).replace("%#x" % ((1 << (8 * s.lb)) - 1), "%#x" % ((1 << s.h0) - 1))}
            let lay := shl(128, tree)                    // layer 0, the bottom tree
            // FORS, at the address of the bottom one-time key
            mstore({LEAF:#x}, {P})
            mstore({ROOTS:#x}, {P})
            mstore({ROOTS + AD:#x}, or(lay, or({FORS_ROOTS << 96:#x}, shl(64, leaf))))
            let base := or(lay, or({FORS_TREE << 96:#x}, shl(64, leaf)))
{trees}            let h := keccak256({ROOTS:#x}, {PL + N * K})
{layer_code}            mstore(0, {result})
            return(0, 32)
        }}
    }}
}}
"""


def test_source(s, vectors, rejected):
    """The test of a verifier. `vectors` and `rejected`: (label, pk, m, signature), pk being P || root."""
    N = s.n
    if N == 16:
        key_types, key_names, at_sig = "bytes32 pk", "pk", 132
        literal = lambda pk: "0x" + pk.hex()
    else:                                       # two words, P and the root at the start of theirs
        key_types, key_names, at_sig = "bytes32 P, bytes32 root", "P, root", 164
        literal = lambda pk: "0x%s, 0x%s" % (pk[:N].ljust(32, b"\0").hex(), pk[N:].ljust(32, b"\0").hex())
    cases = ""
    for label, pk, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {literal(pk)}, 0x{m.hex()},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        (bool ok,) = run(abi.encodeCall(v.verify, ({literal(pk)}, 0x{m.hex()},
            hex"{sig.hex()}")));
        require(!ok, "{label}: accepted");
    }}
"""
    counters, at = [], N + N * (s.a + 1) * s.k
    for height in s.layers:
        counters.append(at)
        at += 4 + N * s.v + N * height
    if N == 16:
        key_checks = """        // the calldata: selector, pk at 4, m at 36, offset, length, the signature at 132
        for (uint256 i = 0; i < 512; i++) flipped(cd, 4 + i / 8, i % 8);                 // every bit of pk and m
"""
    else:
        key_checks = f"""        // the calldata: selector, P at 4, root at 36, m at 68, offset, length, the signature at 164
        // every bit of P, of the root and of m: for P and the root, of their {N} bytes and of the {32 - N} that must be zero
        for (uint256 i = 0; i < 768; i++) flipped(cd, 4 + i / 8, i % 8);
        // the {32 - N} low bytes of P, of the root, of both: anything but zero is rejected
        for (uint256 which = 1; which < 4; which++) {{
            bytes32 low = bytes32(uint256(type(uint{8 * (32 - N)}).max));
            (ok,) = run(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m, sig)));
            require(!ok, "a key with low bytes set is accepted");
            for (uint256 i = {N}; i < 32; i++) {{
                low = bytes32(uint256(0x5a) << (8 * (31 - i)));
                (ok,) = run(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m, sig)));
                require(!ok, "a key with a low byte set is accepted");
            }}
        }}
"""
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.24;

import {{{s.name}}} from "../src/{s.name}.sol";

contract {s.name}Test {{
    event log_named_uint(string key, uint256 val);

    {s.name} v = new {s.name}();

    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {{
        address a = address(v);
        uint256 g = gasleft();
        assembly {{
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }}
        used = g - gasleft();
    }}

    /// The call with one bit of its calldata flipped (byte `at`, bit `bit`) is rejected.
    function flipped(bytes memory cd, uint256 at, uint256 bit) internal view {{
        cd[at] ^= bytes1(uint8(1 << bit));
        (bool ok,) = run(cd);
        require(!ok, "a tampered call is accepted");
        cd[at] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, {key_types}, bytes32 m, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, ({key_names}, m, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
{key_checks}        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {at_sig} + i, i % 8);            // a bit of every byte
        uint256[{len(counters)}] memory counters = [{", ".join(("uint256(%d)" if i == 0 else "%d") % c for i, c in enumerate(counters))}];
        for (uint256 c = 0; c < counters.length; c++) {{
            for (uint256 i = 0; i < 32; i++) flipped(cd, {at_sig} + counters[c] + i / 8, i % 8);   // every bit of a counter
        }}
        (ok,) = run(cd);
        require(ok);
        // other lengths: one byte more, one byte less
        (ok,) = run(abi.encodeCall(v.verify, ({key_names}, m, bytes.concat(sig, hex"00"))));
        require(!ok, "a longer signature is accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        (ok,) = run(abi.encodeCall(v.verify, ({key_names}, m, sig)));
        require(!ok, "a shorter signature is accepted");
    }}
{cases}}}
"""


def build(s):
    m = bytes((3 * i + 1) & 0xff for i in range(32))
    pk = s.keygen(bytes([7]) * 32)
    sig = s.sign(m)
    ok, calls = s.verify(pk, m, sig)
    assert ok and calls == s.expected_calls and len(pk) == 2 * s.n, s.name
    off_sum = s.sign(m, off_sum=True)
    assert not s.verify(pk, m, off_sum)[0] and len(off_sum) == len(sig)
    rejected = [("python_off_sum", pk, m, off_sum)]
    for bit in (0, 8 * s.n - 1):                # the key (P, the root with one bit flipped), signed as that key
        other = (int.from_bytes(s.root, "big") ^ (1 << bit)).to_bytes(s.n, "big")
        forged = s.sign(m, root=other)
        assert not s.verify(s.P + other, m, forged)[0]
        rejected.append(("python_root_bit%d" % bit, s.P + other, m, forged))
    vectors = [("python", pk, m, sig)]
    if s.variant == "signer" and s.n == 16:     # the Rust crate: 127 bits only
        r = json.load(open(os.path.join(HERE, "vectors", s.name + ".json")))
        rpk, rm, rsig = (bytes.fromhex(r[x]) for x in ("pk", "m", "sig"))
        assert s.verify(rpk, rm, rsig)[0], "the reference verifier rejects the Rust signature of " + s.name
        vectors.append(("rust", rpk, rm, rsig))
    os.makedirs(os.path.join(HERE, "src"), exist_ok=True)
    os.makedirs(os.path.join(HERE, "test"), exist_ok=True)
    open(os.path.join(HERE, "src", s.name + ".sol"), "w").write(verifier_source(s))
    open(os.path.join(HERE, "test", s.name + ".t.sol"), "w").write(test_source(s, vectors, rejected))
    return s.name, s.sig_size, calls


def measure():
    """Runs the tests and writes gas.json: per verifier, its configuration and the gas of a call (the largest
    over its test vectors). A verifier above 127 bits also has its level and n, the bytes of a hash value."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    run = subprocess.run([forge, "test", "-vv"], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    solc = re.search(r'^solc *= *"(.*)"', open(os.path.join(HERE, "foundry.toml")).read(), re.M).group(1)
    logs = {}
    for block in run.stdout.split("\nRan ")[1:]:
        found = re.match(r"\d+ tests? for test/(\w+)\.t\.sol", block)
        if found:
            logs[found.group(1)] = {
                key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), block)]
                for key in ("signature bytes", "calldata bytes", "execution gas (call, warm)")}
    out = {}
    for s in CONFIGS:
        log = logs[s.name]
        gas = log["execution gas (call, warm)"]
        assert len(gas) == (2 if s.variant == "signer" and s.n == 16 else 1) and set(log["signature bytes"]) == {s.sig_size}, s.name
        out[s.name] = dict(variant=s.variant, lifetime=s.lifetime, shape=s.shape, layers=s.layers[::-1],
                           fors=[s.k, s.a], wots=[s.v, s.c, s.T], signature_bytes=s.sig_size,
                           calldata_bytes=log["calldata bytes"][0], hash_calls=s.expected_calls,
                           execution_gas=max(gas))
        if s.n != 16:
            out[s.name].update(level=s.level, n=s.n)
        print(f"{s.name}: {max(gas)} gas ({' '.join(map(str, gas))}), {s.sig_size} bytes, {s.expected_calls} hash calls")
    lines = ",\n".join('  "%s": %s' % (name, json.dumps(row)) for name, row in out.items())
    open(os.path.join(HERE, "gas.json"), "w").write(
        '{\n "forge": "%s",\n "solc": "%s",\n "verifiers": {\n%s\n }\n}\n' % (version, solc, lines))


def main():
    argv = sys.argv[1:]
    if argv == ["--measure"]:
        return measure()
    todo = [s for s in CONFIGS if not argv or s.name in argv]
    with Pool(min(10, len(todo))) as pool:
        for name, size, calls in pool.imap_unordered(build, todo):
            print(f"{name}: {size} bytes, {calls} hash calls", flush=True)


if __name__ == "__main__":
    main()
