#!/usr/bin/env python3
"""Generate FORS/Certificates/H*.lean: exact rational certificates for the FORS lifetimes.

A configuration is a parameter set (PSETS: `signer`, the signer-friendly WOTS+C of 64 chains of length 4, or
`compact`, 32 chains of length 16; the set fixes the hash calls of key generation per leaf, 226 or 498, and the
layers of a layered key), a total height H (20, 22, 24, 26, 28), a shape (pruned: one tree with a kept subtree
of height B; layered: the hypertree of the set's splits, nothing pruned, B = H), its FTS, FORS with `k` trees of
height `a`, and a signature limit N. In the signer-friendly set FORS is 24 trees of height 10 except in the
uniform keys of the lifetimes 2^24 and 2^26, both at H = 24: 19 and 23 trees of height 9 (SW_LAYERED, LAYERED;
`scripts/scheme.py`). The compact set has 20 configurations (COMPACT_PARAMS, COMPACT_BITS): pruned keys of 13 or 16
trees of height 13, layered keys of 13 to 21 trees of height 11.

Usage (from formal/sphincs; needs numpy and scipy, for the float searches that choose the parameters):
    python3 scripts/fors_certificates.py regen [ROOT] [--jobs N]  # every generated file: H*.lean, H*SW.lean,
                                                                  # Lifetimes.lean, Bits100/H*.lean, Lifetimes100.lean,
                                                                  # and those of the compact set: Compact/H*.lean,
                                                                  # Compact/Bits100/H*.lean, Compact.lean (under
                                                                  # FORS/Certificates), LifetimesCompact.lean,
                                                                  # LifetimesCompact100.lean
    python3 scripts/fors_certificates.py check H SHAPE B N LX [K A]   # check one parameter set (exit 1 if it fails)
    python3 scripts/fors_certificates.py emit [ROOT]            # write FORS/Certificates/H*.lean, H*SW.lean (under ROOT)
                                                                # and their modules (H*/, H*SW/: write_layout)
    python3 scripts/fors_certificates.py emit-lifetimes [ROOT]  # and FORS/Lifetimes.lean
    python3 scripts/fors_certificates.py emit-bits BITS [ROOT]  # FORS/Certificates/BitsBITS/H*.lean, LifetimesBITS.lean
(emit, emit-lifetimes, emit-bits and regen write the files of both parameter sets, or of one with `--set signer` or
 `--set compact`; check, maxn and maxn-bits work in the signer-friendly set unless `--set compact` is given, with
 K A then. They run in parallel tasks, --jobs N, default every core, the same files as
 --jobs 1; the float searches' choices are cached in scripts/.fors_cache.json, FORS_CERT_CACHE= to turn it off;
 the SW chain of SW_LAYERED is replayed from scripts/sw_chains.json and searched again only if it fails.)
    python3 scripts/fors_certificates.py maxn H SHAPE B N0 [STEP LXLO LXHI [K A]]   # search the largest N above N0
    python3 scripts/fors_certificates.py scan H SHAPE B N LX... # the terms of the small route at several lx
    python3 scripts/fors_certificates.py sw H K A N [LX] [--cover Opt|F]  # three routes (small, SW, large) of a layered key
    python3 scripts/fors_certificates.py sw-emit H K A N [LX] [--root ROOT]   # and write FORS/Certificates/H<H>SW.lean
    python3 scripts/fors_certificates.py relayout FILE [--single]   # cut a certificate file into its modules (write_layout)
    python3 scripts/fors_certificates.py sw-scan H K A N LX0 LX1 [--cover Opt|F]   # SW slack per unit, entries 2^(1/16)
    python3 scripts/fors_certificates.py sw-maxn H K A N0 N1 [--cover Opt|F]       # the largest N of the three routes
(--cover Opt, the default: OptF or OptJ, the smaller bound; --cover F: OptF only; LX defaults to the small route's
 largest on the 1/8 grid.)
SHAPE is `pruned` or `layered` (then B = H); K A default to 24 10. Then `lake build FORS.Lifetimes` (the kernel re-checks every
certificate). `maxn` is a search: its result counts only once `check` accepts it and it is in PARAMS or LAYERED.

For each parameter set (b, N, lx), with qh = floor(2^(128 + lx)):
  * a Poisson table at rate N/2^b + (2M - 1) qtop / (M denB 2^b), M = 2^(TOTAL - b), qtop the largest budget
    it serves (rate_of; checkPT, checkRate);
  * the small route at qh: an option at baseline rho/2^128 (checkOpt: one Chernoff factor, checkOptF, or the split
    by big indices with the class law, checkOptJ; the lower bound is kept), the near certificate
    (checkOptN) and the rational check checkSmallF (SmallBudget/Closing.lean);
  * the large route: a cover of every budget q' in [qh + 1, 2^127] at the survival-weighted baseline
    (checkCoverW, LargeBudget/Covers.lean).
Everything below mirrors the Lean checkers exactly (Fractions); floats only choose parameters.
The Lean file stores the scalars of each table, option and near certificate; the Lean functions poisOf,
buildOpt and buildOptN (Certificates/Build.lean) rebuild their lists as fill_poisT, fill_opt and make_optN
do here (in integers, from the numerators P1L, P2L of the moment tables), and a rebuilt
table, option or near certificate passes its checker by construction (checkPT_poisOf, checkOptF_build,
checkOptN_build): the kernel evaluates the construction and a few scalar conditions. An option of the split by
big indices (OptJ) stores its scalars and its bound, and the kernel evaluates checkOptJ (fill_optJ here).
A layered configuration whose certificate is the full key's but for the keygen credit reuses it (`reuses`).
The moment tables P1tab, P2tab (CoverBound/MomentTable.lean) are the closed forms of the FORS moments
(CoverBound/MomentBounds.lean), computed here by the same integer recipe as the Lean kernel.
"""
from fractions import Fraction as Fr
import math, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# ---------------- the search cache ----------------
#
# The float searches (options, near options, tail certificates) only choose scalars; the exact objects are rebuilt
# from them (fill_opt, fill_optJ, fill_optNB, the tail checks), so a cached choice gives the same certificate as the
# search. The cache maps (what the search reads: the configuration, the table's scalars, the threshold, ...) to the
# chosen scalars; it is keyed further by the source of the search code (search_tag), so that a change of the search
# starts afresh. A changed constant that the searches do not read (the keygen credit K, the limits N of other
# configurations) reuses every choice. CERT_CACHE = '' turns it off.

import json, hashlib

CERT_CACHE = os.environ.get('FORS_CERT_CACHE', os.path.join(HERE, '.fors_cache.json'))
_CACHE, _CACHE_NEW = {}, {}

def fr_s(x):
    x = Fr(x)
    return '%d/%d' % (x.numerator, x.denominator)

def s_fr(v): return Fr(*map(int, v.split('/')))

def cache_load(path=None):
    path = CERT_CACHE if path is None else path
    if path and os.path.exists(path):
        with open(path) as f:
            _CACHE.update(json.load(f))

def cache_save(path=None):
    path = CERT_CACHE if path is None else path
    if path and _CACHE_NEW:
        _CACHE.update(_CACHE_NEW)
        tmp = path + '.tmp%d' % os.getpid()
        with open(tmp, 'w') as f:
            json.dump(_CACHE, f, sort_keys=True, indent=0)
        os.replace(tmp, path)
        _CACHE_NEW.clear()

def cache_take():
    """the entries added in this process since the last call (a worker returns them to the parent)"""
    out = dict(_CACHE_NEW)
    _CACHE.update(_CACHE_NEW)
    _CACHE_NEW.clear()
    return out

_TAGS = {}

def search_tag(*objs):
    """a hash of the source of the search code (functions, classes) and of the constants it reads"""
    import inspect
    key = tuple(id(o) for o in objs)
    if key not in _TAGS:
        h = hashlib.sha256()
        for o in objs:
            h.update((inspect.getsource(o) if callable(o) or inspect.isclass(o) else repr(o)).encode())
        _TAGS[key] = h.hexdigest()[:16]
    return _TAGS[key]

def cache_key(kind, tag, *parts):
    return '%s|%s|%s' % (kind, tag, '|'.join(fr_s(p) if isinstance(p, Fr) else repr(p) for p in parts))

def cache_get(key):
    if not CERT_CACHE: return None
    return _CACHE_NEW.get(key, _CACHE.get(key))

def cache_put(key, val):
    if CERT_CACHE: _CACHE_NEW[key] = val

def tab_key(t): return (t.m, t.P, t.J, t.n1)

# ---------------- exact helpers (Base/SplitCert.lean) ----------------

def rdown(x, P): return Fr((x.numerator * 2 ** P) // x.denominator, 2 ** P)
def rup(x, P): return Fr(-((-x.numerator * 2 ** P) // x.denominator), 2 ** P)

def sqUp(P, s, x):
    for _ in range(s):
        x = rup(x * x, P)
    return x

def expUp(u, s, P): return sqUp(P, s, rup(1 / (1 - u / 2 ** s), P))

def expLow(u, J, P):
    j, t, acc = 0, Fr(1), Fr(0)
    for _ in range(J):
        t, acc = rdown(t * u / (j + 1), P), acc + t
        j += 1
    return acc + t

ELOW = Fr(27182818283, 10 ** 10)
TOTAL = 24          # tree height: the full key keeps all 2^TOTAL instances (set_config)
KQ = Fr(1, 2 ** TOTAL)
LAYERED_TOP = None  # the top layer's height of a layered key, None for a pruned key (set_config)
SHAPE = "pruned"
FA = 10             # a: the height of a FORS tree (set_config)
FK = 24             # k: the number of FORS trees (set_config)

# The layer split of a layered key, top layer first (crates/sphincs `layered_heights`).
SPLITS = {24: (10, 7, 7), 26: (10, 8, 8), 28: (10, 9, 9)}

# The parameter sets (`scripts/scheme.py`, SIGNER and COMPACT). A set fixes the WOTS+C code, v chains of length w,
# hence the hash calls of key generation per leaf of the top tree, `leaf` = v / 2 + v (w - 1) + 2 (the chain starts,
# two per derivation, the chain steps, the leaf hash and its tree node), and the layers of its layered keys,
# `splits` (top layer first). `signer`: 64 chains of length 4, the parameters every command works at unless told
# otherwise; `compact`: 32 chains of length 16 (16 derivations, 480 chain steps). The configurations of a set and
# their limits are below (`configs`, `configs_bits`); those of the compact set have other FORS shapes (k, a).
PSETS = {
    'signer': dict(leaf=226, splits=SPLITS),
    'compact': dict(leaf=498, splits={26: (10, 8, 8), 28: (12, 8, 8)}),
}
PSET = 'signer'     # the parameter set (set_config)

def set_config(h, shape='pruned', b=None, k=24, a=10, pset='signer'):
    """Select the height, the shape, the FORS shape (k, a) and the parameter set every function below works at."""
    global TOTAL, KQ, LAYERED_TOP, SHAPE, FK, FA, P1, P2, PSET
    assert shape in ('pruned', 'layered') and pset in PSETS
    TOTAL, KQ, SHAPE, PSET = h, Fr(1, 2 ** h), shape, pset
    LAYERED_TOP = PSETS[pset]['splits'][h][0] if shape == 'layered' else None
    FK, FA = k, a
    P1, P2 = moment_tables(a)

def num_layers():
    return len(PSETS[PSET]['splits'][TOTAL]) if SHAPE == 'layered' else 1

def kcredit(b):
    """Key generation, in hash calls: `leaf` per leaf of the kept subtree (32 + 64 * 3 + 2 = 226 for the signer-friendly
    set: its secrets, two chain starts per derivation, its chains, its leaf hash and its tree node; 498 for the
    compact set), 2 per surrogate and 1 more (`keygenHashCost`); a layered key builds its top layer, with no
    surrogate."""
    leaf = PSETS[PSET]['leaf']
    if LAYERED_TOP is not None:
        return leaf * 2 ** LAYERED_TOP + 1
    return leaf * 2 ** b + 2 * (TOTAL - b) + 1
def betaWQ(qb): return Fr(2 * (2 ** 128 - qb) + 1, 2 ** 256)

# ---------------- the moment tables ----------------

# The moment tables are the closed forms of the FORS moments (CoverBound/MomentBounds.lean), with the
# numerators over 2^128 the Lean kernel computes (p1N, p2N; CoverBound/MomentTable.lean reads no literal).

def cdiv(x, y):
    """ceil(x / y) for y > 0 (cdiv on ℕ, cdivZ on ℤ)"""
    return -((-x) // y)

def p1N(a, n):
    """the numerator of the bound of Ψ1(n) over 2^128 (p1N)"""
    A = 2 ** a
    return cdiv(2 ** 128 * (A ** n - (A - 1) ** n), A ** n)

def z2N(a, n):
    """the exact numerator of Ψ2(n) over A^(n+1) (z2N)"""
    A = 2 ** a
    return A ** (n + 1) - 2 * A * (A - 1) ** n + (A - 1) ** n + (A - 1) * (A - 2) ** n

def p2N(a, n):
    """the numerator of the bound of Ψ2(n) over 2^128 (p2N, an `Int.toNat`)"""
    return max(0, cdiv(2 ** 128 * z2N(a, n), (2 ** a) ** (n + 1)))

def moment_tabs(a):
    """P1tab, P2tab for trees of height a, n <= NMAX = 255 (CoverBound/MomentTable.lean)"""
    return ([Fr(p1N(a, n), 2 ** 128) for n in range(NMAX + 1)],
            [Fr(p2N(a, n), 2 ** 128) for n in range(NMAX + 1)])

NMAX = 255   # the moment tables cover n <= NMAX

_TABS = {}

def moment_tables(a):
    """moment_tabs(a), computed once per tree height"""
    if a not in _TABS:
        _TABS[a] = moment_tabs(a)
        assert all(len(x) == NMAX + 1 for x in _TABS[a])
    return _TABS[a]

P1, P2 = moment_tables(FA)

def getD(lst, n): return lst[n] if 0 <= n < len(lst) else Fr(0)

# ---------------- the Poisson table (CoverBound/HTermCertificate.lean) ----------------

class PoisT:
    def __init__(self, m, P, J, pm):
        self.m, self.P, self.J, self.pm = m, P, J, pm
        self.mu = Fr(m, 2 ** 64)
        self.n1 = len(pm) - 2
        self.r = self.mu / (self.n1 + 2)
    def pb(self, n): return Fr(self.pm[n] if 0 <= n < len(self.pm) else 0, 2 ** self.P)

def scanMb(b): return 2 ** (TOTAL - b)
def lmaxB(b, q): return 65 * ((q + 64 * scanMb(b) - 1) // (64 * scanMb(b))) + 2 ** 15
def denB(b, q): return 2 ** 128 - (q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q))
def fair_ok(b, q): return q + 2 ** 32 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** 128
def rate_of(b, N, qtop): return Fr(N, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denB(b, qtop) * 2 ** b)

def denHB(b, q): return 2 ** 128 - (q // 2 + (scanMb(b) - 1) * lmaxB(b, q))
def fairH_ok(b, q): return q // 2 + (scanMb(b) - 1) * lmaxB(b, q) + (2 * scanMb(b) - 1) <= 2 ** 128
def rateH_of(b, N, qtop): return Fr(N + 1, 2 ** b) + Fr((2 * scanMb(b) - 1) * qtop, scanMb(b) * denHB(b, qtop) * 2 ** b)
def checkRateH(b, N, qtop, t): return fairH_ok(b, qtop) and rateH_of(b, N, qtop) <= t.mu

def fill_poisT(m, P, J, n1):
    """the table of rate m / 2^64 from its scalars (poisOf, Certificates/Build.lean, is given pm[0])"""
    x = Fr(2 ** P) / expLow(Fr(m, 2 ** 64), J, P)
    pm = [-((-x.numerator) // x.denominator)]
    for n in range(n1 + 1):
        d = (n + 1) * 2 ** 64
        pm.append((pm[-1] * m + (d - 1)) // d)
    return PoisT(m, P, J, pm)

def make_poisT(b, N, qtop, n1=150, P=220, heavy=False):
    assert fairH_ok(b, qtop) if heavy else fair_ok(b, qtop)
    num = (rateH_of(b, N, qtop) if heavy else rate_of(b, N, qtop)) * 2 ** 64
    m = -((-num.numerator) // num.denominator)
    J = int(float(Fr(m, 2 ** 64)) + 14 * math.sqrt(float(Fr(m, 2 ** 64))) + 60)
    return fill_poisT(m, P, J, n1)

def checkPT(t):
    if not len(t.pm) >= 2: return False
    if not Fr(2 ** t.P) <= t.pm[0] * expLow(t.mu, t.J, t.P): return False
    for n in range(len(t.pm) - 1):
        if not t.pm[n] * t.m <= t.pm[n + 1] * ((n + 1) * 2 ** 64): return False
    return t.r < 1

def checkRate(b, N, qtop, t):
    return fair_ok(b, qtop) and rate_of(b, N, qtop) <= t.mu

def checkLeaf(tab, J):
    if not len(tab) >= 2: return False
    if not tab[0] >= 0: return False
    for n in range(len(tab) - 1):
        if not tab[n] <= tab[n + 1]: return False
    for n in range(len(tab) - 2):
        if not 2 * tab[n + 1] <= tab[n] + tab[n + 2]: return False
    return tab[-1] - tab[-2] <= J

def tailSum(t, tab, J):
    r = t.r
    return sum((t.pb(n) * tab[n] for n in range(t.n1 + 1)), Fr(0)) + \
        t.pb(t.n1 + 1) * (tab[t.n1] / (1 - r) + J / (1 - r) ** 2)

def convexify(xs):
    h = [xs[0]]
    for n in range(1, len(xs)):
        if n == 1: h.append(max(xs[1], h[0]))
        else: h.append(max(xs[n], 2 * h[-1] - h[-2]))
    return h

# ---------------- options (CoverBound/HTermOption.lean) ----------------

class OptF:
    kind = 'F'

def gBound(o, n): return min(KQ * getD(P1, n) ** FK, KQ ** 2 * getD(P2, n) ** FK / (4 * o.c1))
def hBound(o, n): return min(o.eC - 1, o.th * KQ * getD(P1, n) ** FK + o.A2 * KQ ** 2 * getD(P2, n) ** FK)

def optB(b, t, o):
    return 2 ** b * o.Eg + sqUp(t.P, b, 1 + o.Ee) / (expLow(o.th * o.cthr, t.J, t.P) * ELOW * o.th)

def checkOptF(b, t, o):
    n1 = t.n1
    if not (0 < o.c1 and 0 < o.th and 0 <= o.cthr and o.th * o.c1 < 2 ** o.s): return False
    if not expUp(o.th * o.c1, o.s, t.P) <= o.eC: return False
    if not (o.eC - 1 - o.th * o.c1) / o.c1 ** 2 <= o.A2: return False
    if not (n1 <= NMAX and len(o.gt) == n1 + 1 and len(o.ht) == n1 + 1): return False
    if not (checkLeaf(o.gt, o.Jg) and checkLeaf(o.ht, o.Jh)): return False
    for n in range(n1 + 1):
        if not gBound(o, n) <= o.gt[n]: return False
        if not hBound(o, n) <= o.ht[n]: return False
    if not KQ <= o.gt[n1] + o.Jg: return False
    if not o.eC - 1 <= o.ht[n1] + o.Jh: return False
    if not tailSum(t, o.gt, o.Jg) <= o.Eg: return False
    if not tailSum(t, o.ht, o.Jh) <= o.Ee: return False
    if not optB(b, t, o) <= o.B: return False
    return 0 <= o.Eg and 0 <= o.Ee

PG = 64

def fill_opt(b, t, c1, th, s, cthr):
    """the option from its scalars (buildOpt, Certificates/Build.lean)"""
    o = OptF()
    o.c1, o.th, o.s, o.cthr = c1, th, s, cthr
    n1 = t.n1
    o.eC = expUp(th * c1, s, t.P)
    o.A2 = rup((o.eC - 1 - th * c1) / c1 ** 2, 2 * 127 + PG)
    gs = [gBound(o, n) for n in range(n1 + 1)]
    hs = [hBound(o, n) for n in range(n1 + 1)]
    o.gt = convexify([rup(x, PG + 127) for x in gs])
    o.ht = convexify([rup(x, PG + 64) for x in hs])
    o.Jg = max(o.gt[-1] - o.gt[-2], KQ - o.gt[-1], Fr(0))
    o.Jh = max(o.ht[-1] - o.ht[-2], o.eC - 1 - o.ht[-1], Fr(0))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), PG + 127 + 2 * b)
    o.Ee = rup(tailSum(t, o.ht, o.Jh), PG + 2 * b)
    o.B = rup(optB(b, t, o), PG + 127)
    return o

class FModel:
    """float model in units 2^-127"""
    def __init__(self, t):
        self.mu = float(t.mu)
        n1 = t.n1
        self.ps = [math.exp(-self.mu + n * math.log(self.mu) - math.lgamma(n + 1)) if n > 0 else math.exp(-self.mu)
                   for n in range(n1 + 1)]
        self.m1 = [2.0 ** (127 - TOTAL) * float(P1[n]) ** FK for n in range(n1 + 1)]
        self.m2 = [2.0 ** (2 * (127 - TOTAL)) * float(P2[n]) ** FK for n in range(n1 + 1)]
    def H(self, L, c1, th, c):
        A = (math.exp(th * c1) - 1 - th * c1) / c1 ** 2
        eh = sum(p * min(a, b2 / (4 * c1)) for p, a, b2 in zip(self.ps, self.m1, self.m2))
        ee = sum(p * min(math.exp(th * c1), 1 + th * a + A * b2) for p, a, b2 in zip(self.ps, self.m1, self.m2))
        v = L * math.log(ee) - th * c - 1 - math.log(th)
        return L * eh + math.exp(min(v, 700))
    def best(self, L, c):
        """the grid minimum of H; the same floats as calling H at each grid point (best_slow), the sums over n
        vectorized across theta (fsum_like reproduces the builtin sum)"""
        import numpy as np
        if not hasattr(self, '_arr'):
            self._arr = [np.array(x) for x in (self.ps, self.m1, self.m2)]
        best = (1e300, None, None)
        for f in [0.3 + 0.05 * i for i in range(15)]:
            c1 = f * c
            ths = []
            for e in range(-32, 400, 2):
                th = 2.0 ** (e / 16)
                if th * c1 > 600: break
                ths.append(th)
            if not ths: continue
            eh = sum(p * min(a, b2 / (4 * c1)) for p, a, b2 in zip(self.ps, self.m1, self.m2))
            E = [math.exp(th * c1) for th in ths]
            A = np.array([(E[i] - 1 - th * c1) / c1 ** 2 for i, th in enumerate(ths)])
            E, TH = np.array(E), np.array(ths)
            ps, m1, m2 = self._arr
            ee = fsum_like(ps[n] * np.where(1 + TH * m1[n] + A * m2[n] < E, 1 + TH * m1[n] + A * m2[n], E)
                           for n in range(len(ps)))
            for th, eev in zip(ths, ee.tolist()):
                v = L * math.log(eev) - th * c - 1 - math.log(th)
                v = L * eh + math.exp(min(v, 700))
                if v < best[0]: best = (v, c1, th)
        return best
    def best_slow(self, L, c):
        best = (1e300, None, None)
        for f in [0.3 + 0.05 * i for i in range(15)]:
            c1 = f * c
            for e in range(-32, 400, 2):
                th = 2.0 ** (e / 16)
                if th * c1 > 600: break
                v = self.H(L, c1, th, c)
                if v < best[0]: best = (v, c1, th)
        return best

def dyadic_down(x, bits):
    e = math.floor(math.log2(x)) - bits
    return Fr(math.floor(x / 2.0 ** e)) * Fr(2) ** e

def dyadic(x, bits=24):
    e = math.floor(math.log2(x)) - bits
    return Fr(round(x / 2.0 ** e)) * Fr(2) ** e

def make_optF(b, t, fm, cthr):
    """an option of one Chernoff factor at the exact threshold cthr (absolute units)"""
    key = cache_key('optF', search_tag(FModel, make_optF, dyadic), TOTAL, FK, FA, b, tab_key(t), Fr(cthr))
    v = cache_get(key)
    if v is not None:
        o = fill_opt(b, t, s_fr(v['c1']), s_fr(v['th']), v['s'], cthr)
        o.seed = tuple(v['seed'])
        return o, v['H']
    o, H = make_optF_search(b, t, fm, cthr)
    cache_put(key, dict(c1=fr_s(o.c1), th=fr_s(o.th), s=o.s, seed=list(o.seed), H=H))
    return o, H

def make_optF_search(b, t, fm, cthr):
    L = 2 ** b
    H, c1s, ths = fm.best(L, float(cthr * 2 ** 127))
    c1 = dyadic(c1s, 24) * Fr(1, 2 ** 127)
    th = dyadic(ths, 24) * 2 ** 127
    u = float(th * c1)
    s = max(0, math.ceil(math.log2(u + 1e-300)) + 12)
    o = fill_opt(b, t, c1, th, s, cthr)
    o.seed = (c1s, ths)
    return o, H

# ---------------- the option of the split by big indices (CoverBound/HTermOptionJ.lean) ----------------

# An option OptJ: the cap c1, the Chernoff parameters th = [th_0, ..., th_m], the threshold cthr, s squarings, the
# big-index count nb (c2 = U(nb) = nb^k / 2^(H + a k) <= c1), the counts nx read through the class law with
# overflow T, and the bound B. Everything here mirrors the Lean definitions of HTermOptionJ.lean, in integers
# (checkOptJ evaluates them directly): the per-index tables are the support bound, the class law on nx and the
# moment tables elsewhere, made convex, and B = BJ is their bound rounded up.

M_TERMS = 2          # m: the terms j = 0..m of the split
TCL = 8              # T: the overflow of the class law
NX_LEN = 5           # nx = nb, ..., nb + NX_LEN - 1

def sqUpN(P, s, x):
    for _ in range(s):
        x = (x * x + (2 ** P - 1)) // 2 ** P
    return x

def expUpN(un, ud, s, P):
    d = 2 ** s * ud
    assert un < d
    return sqUpN(P, s, (2 ** P * d + (d - un - 1)) // (d - un))

def expQN(u, s, P):
    u = Fr(u)
    assert u >= 0
    return expUpN(u.numerator, u.denominator, s, P)

def expAtN(th, cap, E, Y, s, P):
    th, cap = Fr(th), Fr(cap)
    return expUpN(th.numerator * min(Y * cap.denominator, cap.numerator * 2 ** E), th.denominator * 2 ** E * cap.denominator, s, P)

def chooseF(n, r): return math.factorial(n) // (math.factorial(r) * math.factorial(n - r))

def descF(A, n):
    out = 1
    for i in range(n): out *= A - i
    return out

_LAWZ = {}

def lawZ(k, a, n, T):
    """the classes (w, v), v <= w < T, as (lawWt, lawY), and the overflow ((2^a)^(n k) - lawMass, lawY k n T 0)"""
    key = (k, a, n, T)
    if key not in _LAWZ:
        A = 2 ** a
        W0 = descF(A, n)
        W1 = n * (n - 1) // 2 * descF(A, n - 1)
        W2 = A ** n - W0 - W1
        assert W2 >= 0
        sts = []
        for w in range(T):
            for v in range(w + 1):
                wt = chooseF(k, w) * chooseF(w, v) * W0 ** (k - w) * W1 ** (w - v) * W2 ** v
                sts.append((wt, n ** (k - w) * (n - 1) ** (w - v) * (n - 2) ** v))
        mass = sum(wt for wt, _ in sts)
        over = A ** (n * k) - mass
        assert over >= 0
        _LAWZ[key] = (sts, (over, n ** (k - T) * (n - 1) ** T))
    return _LAWZ[key]

def lawSumN(k, a, n, T, f):
    sts, (over, Yo) = lawZ(k, a, n, T)
    return sum(wt * f(Y) for wt, Y in sts) + over * f(Yo)

class OptJ:
    kind = 'J'

def c2Q(nb): return Fr(nb ** FK, 2 ** (TOTAL + FA * FK))

def optJ_m(o): return len(o.th) - 1

def capQ(o, j): return c2Q(o.nb) if j < optJ_m(o) else o.c1

def tabJ(n1, f):
    return convexify([f(n) for n in range(n1 + 1)])

def leafJ(n1, tab, cap):
    return max(tab[n1] - tab[n1 - 1], cap - tab[n1], Fr(0))

def fill_optJ(b, t, c1, ths, s, cthr, nb, nx, T=TCL):
    """the option from its scalars, B = BJ (checkOptJ, CoverBound/HTermOptionJ.lean)"""
    H, k, a = TOTAL, FK, FA
    E = H + a * k
    o = OptJ()
    o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T = Fr(c1), [Fr(x) for x in ths], s, Fr(cthr), nb, list(nx), T
    m, n1, P = optJ_m(o), t.n1, t.P
    c1 = o.c1
    c1n, c1d = c1.numerator, c1.denominator
    def gEntry(n):
        if n ** k * c1d <= c1n * 2 ** E: return 0
        if n in o.nx:
            return cdiv(2 ** 191 * lawSumN(k, a, n, T, lambda Y: max(0, Y * c1d - c1n * 2 ** E)), (2 ** a) ** (n * k) * (2 ** E * c1d))
        return min(cdiv(p1N(a, n) ** k * 2 ** 191, 2 ** (H + 128 * k)),
                   cdiv(p2N(a, n) ** k * c1d * 2 ** 191, 2 ** (2 * H + 128 * k) * 4 * c1n))
    def lawEN(n, th, cap):
        return cdiv(2 ** 128 * lawSumN(k, a, n, T, lambda Y: expAtN(th, cap, E, Y, s, P)), (2 ** a) ** (n * k) * 2 ** P)
    gk = tabJ(n1, gEntry)
    o.gt = [Fr(x, 2 ** 191) for x in gk]
    o.Jg = leafJ(n1, o.gt, Fr(1, 2 ** H))
    o.Eg = rup(tailSum(t, o.gt, o.Jg), 64 + 127 + 2 * b)
    o.at, o.Ja, o.Ea, o.ht, o.Jh, o.Eh = [], [], [], [], [], []
    for j in range(m + 1):
        th, cap = o.th[j], capQ(o, j)
        eA = expQN(th * c1, s, P)
        eH = expQN(th * cap, s, P)
        eH1 = cdiv(2 ** 128 * (eH - 2 ** P), 2 ** P)
        def aEntry(n):
            if n <= o.nb: return 0
            if n in o.nx: return lawEN(n, th, c1)
            return cdiv(2 ** 128 * eA, 2 ** P)
        def hEntry(n):
            if j < m and o.nb < n: return eH1
            if n in o.nx: return max(0, lawEN(n, th, cap) - 2 ** 128)
            # the quadratic bound with the cap z = U(n) when it is below cap (y <= U(n) with n views): zQ, A2Jn
            z = c2Q(n) if 1 <= n and c2Q(n) < cap else cap
            A2n = rup((Fr(expQN(th * z, s, P), 2 ** P) - 1 - th * z) / z ** 2, 2 * 127 + 64)
            return min(eH1, cdiv((th.numerator * A2n.denominator * p1N(a, n) ** k * 2 ** H +
                                  A2n.numerator * th.denominator * p2N(a, n) ** k) * 2 ** 128,
                                 th.denominator * A2n.denominator * 2 ** (2 * H + 128 * k)))
        at = [Fr(x, 2 ** 128) for x in tabJ(n1, aEntry)]
        Ja = leafJ(n1, at, Fr(eA, 2 ** P))
        ht = [Fr(x, 2 ** 128) for x in tabJ(n1, hEntry)]
        Jh = leafJ(n1, ht, Fr(eH, 2 ** P) - 1)
        o.at.append(at); o.Ja.append(Ja); o.Ea.append(rup(tailSum(t, at, Ja), 64 + 2 * b))
        o.ht.append(ht); o.Jh.append(Jh); o.Eh.append(rup(tailSum(t, ht, Jh), 64 + 2 * b))
    o.B = rup(optBJ(b, t, o), 64 + 127)
    return o

def optBJ(b, t, o):
    """2^b Eg + sum_j C(2^b, j) Ea_j^j sqUp(1 + Eh_j) / (expLow(th_j cthr) e th_j)"""
    tot = 2 ** b * o.Eg
    for j in range(optJ_m(o) + 1):
        th = o.th[j]
        tot += Fr(descF(2 ** b, j) // math.factorial(j)) * o.Ea[j] ** j * sqUp(t.P, b, 1 + o.Eh[j]) / \
            (expLow(th * o.cthr, t.J, t.P) * ELOW * th)
    return tot

def okJ(b, t, o):
    H, k, a = TOTAL, FK, FA
    c1 = o.c1
    m = optJ_m(o)
    return (0 < c1 and len(o.th) >= 1 and all(0 < th and th * c1 < 2 ** o.s for th in o.th) and 0 <= o.cthr and
            1 <= o.nb and o.nb ** k * c1.denominator <= c1.numerator * 2 ** (H + a * k) and o.T <= k and
            all(2 <= n for n in o.nx) and 1 <= t.n1 <= NMAX and 0 <= o.gt[0] and
            all(0 <= o.at[j][0] and 0 <= o.ht[j][0] for j in range(m + 1)) and 0 <= o.Eg and
            all(0 <= o.Ea[j] and 0 <= o.Eh[j] for j in range(m + 1)))

def checkOptJ(b, t, o):
    again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
    return okJ(b, t, again) and optBJ(b, t, again) <= o.B

def Uq(n): return Fr(min(n, 2 ** FA) ** FK, 2 ** (TOTAL + FA * FK))

def class_law_f(k, a, n, T):
    """the class law in floats: [(y 2^H A^k / ..., P)] as (Y, P) with y = Y / 2^(H + a k)"""
    sts, (over, Yo) = lawZ(k, a, n, T)
    den = (2 ** a) ** (n * k)
    return [(Y, float(Fr(wt, den))) for wt, Y in sts] + [(Yo, float(Fr(over, den)))]

def conv_np(v):
    h = [v[0]]
    for i in range(1, len(v)):
        h.append(max(v[1], h[0]) if i == 1 else max(v[i], 2 * h[-1] - h[-2]))
    return h

def conv_fast(v):
    """np.array(conv_np(list(v))) for a float array v, bit for bit: the recurrence runs only from a point where the
    convex hull leaves v (found vectorized) until it rejoins v at two consecutive points"""
    import numpy as np
    v = np.asarray(v, dtype=float)
    n = len(v)
    if n < 2: return v
    viol = np.zeros(n, dtype=bool)
    viol[1] = v[0] > v[1]
    if n > 2: viol[2:] = 2 * v[1:-1] - v[:-2] > v[2:]
    idx = np.flatnonzero(viol)
    if len(idx) == 0: return v
    vl = v.tolist()
    h = list(vl)
    i = int(idx[0])
    while True:
        x = h[0] if i == 1 else 2 * h[i - 1] - h[i - 2]
        if x > vl[i]: h[i] = x
        i += 1
        if i >= n: break
        if h[i - 1] is vl[i - 1] and h[i - 2] is vl[i - 2]:      # back on v: the next point leaving it
            k = int(np.searchsorted(idx, i))
            if k == len(idx): break
            i = int(idx[k])
    return np.array(h)

def _sum_is_compensated():
    return sum([1.0, 1e100, 1.0, -1e100]) == 2.0

SUM_COMPENSATED = _sum_is_compensated()    # Python >= 3.12: the builtin sum of floats is Neumaier's

def fsum_like(terms):
    """the builtin sum (from the int 0) of a sequence of float arrays, elementwise and bit for bit"""
    import numpy as np
    it = iter(terms)
    f = 0.0 + next(it)
    if not SUM_COMPENSATED:
        for x in it: f = f + x
        return f
    c = np.zeros_like(f)
    for x in it:
        t = f + x
        c = c + np.where(np.abs(f) >= np.abs(x), (f - t) + x, (x - t) + f)
        f = t
    return np.where((c != 0) & np.isfinite(c), f + c, f)

class JModel:
    """float model of BJ in units 2^-127"""
    def __init__(self, t, nb, nx):
        import numpy as np
        self.np = np
        H, k, a = TOTAL, FK, FA
        self.t, self.nb, self.nx = t, nb, [n for n in nx if n <= t.n1]
        mu = float(t.mu)
        ps = [math.exp(-mu + n * math.log(mu) - math.lgamma(n + 1)) for n in range(t.n1 + 1)]
        # the float model stops where the Poisson weights vanish (the tables are convexified from the left)
        n1 = max([n for n in range(t.n1 + 1) if ps[n] > 1e-60 * max(ps)] + [min(t.n1, nb + NX_LEN + 1)])
        self.ps = np.array(ps[:n1 + 1])
        sc = 2.0 ** 127
        self.m1 = np.array([sc * 2.0 ** -H * float(P1[n]) ** k for n in range(n1 + 1)])
        self.m2 = np.array([(sc * 2.0 ** -H) ** 2 * float(P2[n]) ** k for n in range(n1 + 1)])
        self.U = np.array([sc * float(Uq(n)) for n in range(n1 + 1)])
        scY = sc * 2.0 ** -(H + a * k)
        self.laws = {}
        for n in self.nx:
            law = class_law_f(k, a, n, TCL)
            self.laws[n] = (np.array([scY * float(Y) for Y, _ in law]), np.array([p for _, p in law]))
        self.ns = np.arange(n1 + 1)
    def pmean(self, v):
        return float(self.np.sum(self.ps * conv_fast(v)))
    def B(self, L, c, c1, ths):
        np = self.np
        nb = self.nb
        c2 = self.U[nb]; m = len(ths) - 1
        if c1 < c2: return 1e300
        g = np.where(self.U <= c1, 0.0, np.minimum(self.m1, self.m2 / (4 * c1)))
        for n, (y, p) in self.laws.items():
            if self.U[n] > c1: g[n] = np.sum(p * np.maximum(y - c1, 0))
        tot = L * self.pmean(g)
        for j, th in enumerate(ths):
            cap = c1 if j == m else c2
            if th * c1 > 600: return 1e300
            eA, eH = math.exp(th * c1), math.exp(th * cap)
            capn = np.minimum(self.U, cap); capn = np.where(capn > 0, capn, cap)
            A2 = (np.exp(th * capn) - 1 - th * capn) / capn ** 2
            h = np.minimum(eH - 1, th * self.m1 + A2 * self.m2)
            if j < m: h = np.where(self.ns > nb, eH - 1, h)
            av = np.where(self.ns > nb, eA, 0.0)
            for n, (y, p) in self.laws.items():
                if not (j < m and n > nb): h[n] = np.sum(p * np.exp(th * np.minimum(y, cap))) - 1
                if n > nb: av[n] = np.sum(p * np.exp(th * np.minimum(y, c1)))
            Eh = self.pmean(h)
            Ea = self.pmean(av) if j > 0 else 1.0
            if Ea <= 0: return 1e300
            lt = math.lgamma(L + 1) - math.lgamma(j + 1) - math.lgamma(L - j + 1) + j * math.log(Ea) + \
                L * math.log1p(Eh) - th * c - 1 - math.log(th)
            tot += math.exp(min(lt, 700))
        return tot
    def best(self, L, c, seeds=()):
        """Nelder-Mead over (log c1, log th_0, ..., log th_m) from a few starts: three relative to the threshold c
        and the seeds (c1, th), absolute (one Chernoff factor: every th_j = th)"""
        from scipy.optimize import minimize
        np = self.np
        c2 = self.U[self.nb]
        def f(z):
            c1 = math.exp(z[0]); ths = list(np.exp(z[1:]))
            if c1 <= c2 * (1 + 1e-6): return 1e300
            return self.B(L, c, c1, ths)
        best = None
        starts = [np.log(np.array(s0[:M_TERMS + 2]) * np.array([c / 2] + [2 / c] * (M_TERMS + 1)))
                  for s0 in ([1.77, 8.0, 2.6, 0.5], [1.6, 8.0, 3.0, 0.6], [1.9, 8.0, 2.3, 0.45])]
        starts += [np.log(np.array([c1] + [th] * (M_TERMS + 1))) for c1, th in seeds]
        for x0 in starts:
            x0[0] = max(x0[0], math.log(c2 * 1.01 + 1e-300))
            r = minimize(f, x0, method='Nelder-Mead', options=dict(maxiter=4000, xatol=1e-6, fatol=1e-13))
            if best is None or r.fun < best.fun: best = r
        z = best.x
        return best.fun, math.exp(z[0]), list(np.exp(z[1:]))

def nb_of(c):
    """the largest count of views n with U(n) <= c (absolute units)"""
    n = 1
    while n + 1 <= 150 and Uq(n + 1) <= c: n += 1
    return n

_JM = {}

def make_optJ(b, t, cthr, seeds=()):
    """the best option of the split by big indices at the threshold cthr, None if none is found; seeds: float
    parameters (c1, th) of one Chernoff factor in units 2^-127, 2^127 (FModel.best)"""
    key = cache_key('optJ', search_tag(JModel, make_optJ, conv_np, class_law_f, nb_of, Uq, dyadic, M_TERMS, TCL, NX_LEN),
                    TOTAL, FK, FA, b, tab_key(t), Fr(cthr), tuple(tuple(x) for x in seeds))
    v = cache_get(key)
    if v is not None:
        if v == 'none': return None
        return fill_optJ(b, t, s_fr(v['c1']), [s_fr(x) for x in v['th']], v['s'], cthr, v['nb'], v['nx'])
    o = make_optJ_search(b, t, cthr, seeds)
    cache_put(key, 'none' if o is None else
              dict(c1=fr_s(o.c1), th=[fr_s(x) for x in o.th], s=o.s, nb=o.nb, nx=list(o.nx)))
    return o

def make_optJ_search(b, t, cthr, seeds=()):
    L = 2 ** b
    c = float(cthr * 2 ** 127)
    best = None
    nb0 = nb_of(cthr)
    for nb in (nb0 - 1, nb0):
        if nb < 1 or Uq(nb) == 0: continue
        key = (id(t), nb)
        if key not in _JM:
            _JM[key] = JModel(t, nb, range(max(2, nb), nb + NX_LEN))
        jm = _JM[key]
        val, c1s, ths = jm.best(L, c, seeds)
        if not val < 1e299: continue
        c1 = dyadic(c1s, 24) * Fr(1, 2 ** 127)
        while Uq(nb) > c1: c1 += Fr(1, 2 ** 127) * Fr(2) ** (math.floor(math.log2(c1s)) - 24)
        thq = [dyadic(x, 24) * 2 ** 127 for x in ths]
        s = max(0, math.ceil(math.log2(float(max(thq) * c1) + 1e-300)) + 12)
        o = fill_optJ(b, t, c1, thq, s, cthr, nb, jm.nx)
        if okJ(b, t, o) and (best is None or o.B < best.B): best = o
    return best

USE_J = True         # also try the option of the split by big indices; the smaller bound is kept

def make_opt(b, t, fm, cthr):
    """the option of the smaller bound at the exact threshold cthr: one Chernoff factor (OptF) or the split by
    big indices (OptJ)"""
    o, H = make_optF(b, t, fm, cthr)
    if USE_J:
        oj = make_optJ(b, t, cthr, seeds=[o.seed])
        if oj is not None and oj.B < o.B:
            return oj, H
    return o, H

def checkOpt(b, t, o):
    return checkOptJ(b, t, o) if o.kind == 'J' else checkOptF(b, t, o)

# ---------------- the near certificate (CoverBound/NearOption.lean) ----------------

class OptN:
    pass

def nBound(n): return FK * KQ * getD(P1, n) ** (FK - 1)

def make_optN(b, t):
    """the near certificate of a table (buildOptN, Certificates/Build.lean)"""
    o = OptN()
    n1 = t.n1
    o.nt = convexify([rup(x, PG + 127) for x in [nBound(n) for n in range(n1 + 1)]])
    o.Jn = max(o.nt[-1] - o.nt[-2], FK * KQ - o.nt[-1], Fr(0))
    o.En = rup(tailSum(t, o.nt, o.Jn), PG + 127 + 2 * b)
    return o

def checkOptN(t, o):
    n1 = t.n1
    if not (n1 <= NMAX and len(o.nt) == n1 + 1 and checkLeaf(o.nt, o.Jn)): return False
    for n in range(n1 + 1):
        if not nBound(n) <= o.nt[n]: return False
    if not FK * KQ <= o.nt[n1] + o.Jn: return False
    return tailSum(t, o.nt, o.Jn) <= o.En

# ---------------- the small route (SmallBudget/Closing.lean) ----------------

def checkSmallF(b, N, qh, rho, cthr, B, c):
    x = Fr(qh, 2 ** 128)
    rate = Fr(N, 2 ** b * 2 ** FA)
    conds = [Fr(3, 2) <= rho, rho <= 2, 1 + 4032 * (2 - rho) * x <= rho, 1 + 66 * x <= rho, 64 * x <= 1,
             qh <= 2 ** 127, N <= 2 ** 70, cthr <= rho / 2 ** 128, 0 <= B, 0 <= c, rate <= rho - 1 - x]
    if not all(conds): return False
    lhs = rho + 2 ** 128 * B + Fr((2 * scanMb(b) - 1) * qh, scanMb(b) * 2 ** 129) + (2 - rho + x + rate) * qh * c + Fr(1, 2 ** 60)
    return lhs <= 2

def small_lhs(b, N, qh, rho, B, c):
    x = Fr(qh, 2 ** 128)
    rate = Fr(N, 2 ** b * 2 ** FA)
    return rho + 2 ** 128 * B + Fr((2 * scanMb(b) - 1) * qh, scanMb(b) * 2 ** 129) + (2 - rho + x + rate) * qh * c + Fr(1, 2 ** 60)

def choose_rho(qh):
    x = Fr(qh, 2 ** 128)
    xf = float(x)
    r = max(1.5, 2 - 1 / (1 + 4032 * xf), 1 + 66 * xf)
    rho = Fr(math.ceil(r * 2 ** 40), 2 ** 40)
    while not (1 + 4032 * (2 - rho) * x <= rho and 1 + 66 * x <= rho and Fr(3, 2) <= rho):
        rho += Fr(1, 2 ** 40)
    return rho

# ---------------- the large route (LargeBudget/Covers.lean) ----------------

def entry_ok(b, N, o, qa, qb):
    if not (2 * qb <= 2 ** 128): return False
    if not (o.cthr <= betaWQ(qb)): return False
    lhs = qb * o.B + Fr(qb + kcredit(b) + N, 2 ** 200)
    rhs = Fr(qa, 2 ** 128) ** 2 + Fr(kcredit(b), 2 ** 127)
    return lhs <= rhs

GRID = 64

class Builder:
    def __init__(self, b, N, t, fm, maker=None):
        self.b, self.N, self.t, self.fm = b, N, t, fm
        self.maker = maker      # None: make_opt (the SW route's model mode passes another option maker)
        self.opts = {}
    def opt_for(self, key):
        if key not in self.opts:
            xg = Fr(2) ** Fr(key, GRID) if False else 2.0 ** (key / GRID)
            # the threshold betaWQ(qb) >= 2^-127 (1 - qb/2^128) > 2^-127 (1 - xg) for every qb <= xg 2^128
            cthr = dyadic_down((1 - xg) * (1 - 1e-9), 40) * Fr(1, 2 ** 127)
            o, _ = (self.maker or make_opt)(self.b, self.t, self.fm, cthr)
            self.opts[key] = o
        return self.opts[key]
    def key_of(self, qb):
        return math.ceil(math.log2(qb / 2.0 ** 128) * GRID)
    def ok(self, qa, qb):
        if 2 * qb > 2 ** 128: return None
        k = self.key_of(qb)
        return k if entry_ok(self.b, self.N, self.opt_for(k), qa, qb) else None
    def build(self, qstart, TOP=2 ** 127, maxint=400):
        qa = qstart
        out = []
        while True:
            if len(out) >= maxint: return None
            if self.ok(qa, qa) is None: return None
            k = self.ok(qa, TOP)
            if k is not None:
                out.append((qa, TOP, k))
                return out
            def qb_of(i): return min(TOP, int(qa * 2.0 ** (i / 256.0)))
            lo, i = 0, 1
            while qb_of(i) < TOP and self.ok(qa, qb_of(i)) is not None:
                lo = i
                i *= 2
            hi = i
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if self.ok(qa, qb_of(mid)) is not None: lo = mid
                else: hi = mid
            qb = qb_of(lo)
            if lo == 0:
                a, z = qa, qb_of(1)
                while z - a > 1:
                    mm = (a + z) // 2
                    if self.ok(qa, mm) is not None: a = mm
                    else: z = mm
                qb = a
            k = self.ok(qa, qb)
            if k is None: return None
            out.append((qa, qb, k))
            qa = qb + 1

def chainF(b, N, qtop, opts, last, entries):
    for (qa, qb, j) in entries:
        if not (qa <= last): return False
        if not (j < len(opts) and entry_ok(b, N, opts[j], qa, qb)): return False
        last = qb + 1
    return qtop < last

def segments(b, qh):
    """budget ranges of the covers: each has its own table (rate fixed by its top)"""
    top = 2 ** 127 - 1 - kcredit(b)
    if b == TOTAL:
        return [2 ** 127]
    qlight = (64 * 2 ** 128 - 2 ** 60) // 257
    return [q for q in (2 ** 124, qlight) if q > qh]

# ---------------- one parameter set ----------------

def small_route(b, N, lx, verbose=True):
    """the small route at qh = floor(2^(128 + lx)): its table, rate, option and near certificate, None if
    checkSmallF fails"""
    qh = int(2 ** (128 + lx))
    t = make_poisT(b, N, qh)
    assert checkPT(t) and checkRate(b, N, qh, t)
    fm = FModel(t)
    rho = choose_rho(qh)
    cthr = rho / 2 ** 128
    o, _ = make_opt(b, t, fm, cthr)
    assert checkOpt(b, t, o)
    on = make_optN(b, t)
    assert checkOptN(t, on)
    c = (2 ** b * on.En) / 2
    lhs = small_lhs(b, N, qh, rho, o.B, c)
    ok_small = checkSmallF(b, N, qh, rho, o.cthr, o.B, c)
    if verbose:
        print('b %d N %d lx %s: rho %.6f 2^128B %.5f small lhs %.6f %s' % (b, N, lx, float(rho), float(2 ** 128 * o.B),
              float(lhs), 'OK' if ok_small else 'FAIL'), flush=True)
    if not ok_small:
        return None
    return dict(qh=qh, rho=rho, t=t, o=o, on=on)

def cover_segs(b, qh, qstart):
    """the segments (qtop, heavy, qstart) of the large route from qstart: each starts where the previous one stops,
    so that they can be built independently (large_covers, regen)"""
    out = []
    for qtop, hv in [(qtop, False) for qtop in segments(b, qh)] + ([] if b == TOTAL else [(2 ** 127, True)]):
        out.append((qtop, hv, qstart))
        qstart = qtop + 1
    return out

def cover_segment(b, N, qtop, hv, qstart, verbose=True, maker=None):
    """the cover of the budgets [qstart, qtop] (heavy: one heavy message), None if it fails"""
    tc = make_poisT(b, N, qtop, heavy=hv)
    assert checkPT(tc) and (checkRateH(b, N, qtop, tc) if hv else checkRate(b, N, qtop, tc))
    B = Builder(b, N, tc, FModel(tc), maker)
    raw = B.build(qstart, TOP=qtop)
    if raw is None:
        if verbose: print('  large route FAIL in [2^%.3f, 2^%.3f]' % (math.log2(qstart), math.log2(qtop)), flush=True)
        return None
    keys = sorted(set(k for (_, _, k) in raw))
    idx = {k: i for i, k in enumerate(keys)}
    opts = [B.opts[k] for k in keys]
    entries = [(qa, qb, idx[k]) for (qa, qb, k) in raw]
    assert all(checkOpt(b, tc, oo) for oo in opts)
    assert chainF(b, N, qtop, opts, qstart, entries)
    if verbose: print('  cover up to 2^%.4f OK: %d entries, %d options' % (math.log2(qtop), len(entries), len(opts)), flush=True)
    return dict(qtop=qtop, qstart=qstart, t=tc, opts=opts, entries=entries)

def assemble_covers(b, segs, results):
    """(covers, heavy, complete) from the segments and their covers, None if one failed"""
    covers, heavy, qstart = [], [], None
    for (qtop, hv, _), cv in zip(segs, results):
        if cv is None: return None
        (heavy if hv else covers).append(cv)
        qstart = qtop + 1
    return covers, heavy, 2 ** 127 <= qstart + kcredit(b)

def large_covers(b, N, qh, qstart, verbose=True, maker=None):
    """the large route's covers of every budget from qstart (segments above qh), None if a cover fails"""
    segs = cover_segs(b, qh, qstart)
    results = []
    for qtop, hv, qs in segs:
        cv = cover_segment(b, N, qtop, hv, qs, verbose, maker)
        if cv is None: return None
        results.append(cv)
    covers, heavy, complete = assemble_covers(b, segs, results)
    qstart = segs[-1][0] + 1
    if verbose and not complete:
        print('  covers stop at 2^%.4f: the heavy range is not certified' % math.log2(qstart - 1), flush=True)
    return covers, heavy, complete

def certify(b, N, lx, verbose=True):
    s = small_route(b, N, lx, verbose)
    if s is None:
        return None
    r = large_covers(b, N, s['qh'], s['qh'] + 1, verbose)
    if r is None:
        return None
    covers, heavy, complete = r
    return dict(set=PSET, h=TOTAL, shape=SHAPE, d=num_layers(), K=kcredit(b), b=b, k=FK, a=FA, N=N, lx=lx, qh=s['qh'],
                rho=s['rho'], t=s['t'], o=s['o'], on=s['on'], covers=covers, heavy=heavy, complete=complete)

# ---------------- Lean output ----------------

def q(x):
    x = Fr(x)
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)

# The Lean file stores only the scalars of a table, an option and a near certificate: `poisOf`,
# `buildOpt` and `buildOptN` (Certificates/Build.lean) rebuild the lists, as fill_poisT, fill_opt and make_optN do here.

OPT_FIELDS = ('c1', 'th', 'cthr', 's', 'eC', 'A2', 'gt', 'Jg', 'ht', 'Jh', 'Eg', 'Ee', 'B')

def opt_sig(o):
    """what identifies an option: its scalars and its bound"""
    if o.kind == 'J':
        return ('J', o.c1, tuple(o.th), o.cthr, o.s, o.nb, tuple(o.nx), o.T, o.B)
    return ('F',) + tuple(getattr(o, f) for f in OPT_FIELDS)

def lean_opt(b, tab, t, o):
    if o.kind == 'J':
        again = fill_optJ(b, t, o.c1, o.th, o.s, o.cthr, o.nb, o.nx, o.T)
        assert okJ(b, t, again) and again.B == o.B, 'the scalars do not give the bound'
        return '.J ⟨%s,\n    [%s],\n    %s, %d, %d, [%s], %d,\n    %s⟩' % (
            q(o.c1), ', '.join(q(x) for x in o.th), q(o.cthr), o.s, o.nb, ', '.join(str(n) for n in o.nx), o.T, q(o.B))
    again = fill_opt(b, t, o.c1, o.th, o.s, o.cthr)
    assert all(getattr(again, f) == getattr(o, f) for f in OPT_FIELDS), 'the scalars do not rebuild the option'
    return '.F (buildOpt %d %d %d %d %s\n    (%s) %s %d\n    (%s))' % (TOTAL, b, FK, FA, tab, q(o.c1), q(o.th), o.s, q(o.cthr))

def lean_opt_proof(o):
    """the proof of the check of an option: by construction (OptF) or evaluated (OptJ)"""
    return 'by decide +kernel' if o.kind == 'J' else None

def lean_optN(b, tab, t, on):
    again = make_optN(b, t)
    assert (again.nt, again.Jn, again.En) == (on.nt, on.Jn, on.En), 'the table does not rebuild the near certificate'
    return 'buildOptN %d %d %d %d %s' % (TOTAL, b, FK, FA, tab)

def lean_tab(t):
    again = fill_poisT(t.m, t.P, t.J, t.n1)
    assert (again.m, again.P, again.J, again.pm) == (t.m, t.P, t.J, t.pm), 'the scalars do not rebuild the table'
    return 'poisOf %d %d %d %d\n    %d' % (t.m, t.P, t.J, t.n1, t.pm[0])

def light(c):
    """FORS other than 24 trees of height 10"""
    return (c['k'], c['a']) != (24, 10)

def upper1(s): return s[:1].upper() + s[1:]

def cset(c):
    """the parameter set of a configuration (a key of PSETS)"""
    return c.get('set', 'signer')

def splits_of(c): return PSETS[cset(c)]['splits'][c['h']]

def tag_of(c):
    """The tag of a configuration in the Lean names and the module paths. Signer-friendly set: `h<h>_b<b>`, `h<h>_L`,
    `h<h>_Lk<k>` (a layered key with lighter FORS). Compact set, where a height and a shape come with several
    numbers of FORS trees: `c<h>_b<b>k<k>`, `c<h>_Lk<k>` (the trees are 13 high in a pruned key, 11 in a layered
    one: check_tags)."""
    if cset(c) == 'compact':
        return 'c%d_%s' % (c['h'], 'Lk%d' % c['k'] if c['shape'] == 'layered' else 'b%dk%d' % (c['b'], c['k']))
    return 'h%d_%s' % (c['h'], ('Lk%d' % c['k'] if light(c) else 'L') if c['shape'] == 'layered' else 'b%d' % c['b'])

def describe(c):
    if cset(c) == 'compact':
        fors = '%d FORS trees of height %d, %s signatures' % (c['k'], c['a'], format(c['N'], ','))
        if c['shape'] == 'layered':
            return 'compact, height %d, layered (%s), %s' % (c['h'], ' + '.join(map(str, splits_of(c))), fors)
        if c['b'] == c['h']:
            return 'compact, height %d, full key, %s' % (c['h'], fors)
        return 'compact, height %d, kept subtree height %d, %s' % (c['h'], c['b'], fors)
    if c['shape'] == 'layered':
        return 'height %d, layered (%s)%s, %s signatures' % (c['h'], ' + '.join(map(str, splits_of(c))),
            ', %d FORS trees of height %d' % (c['k'], c['a']) if light(c) else '', format(c['N'], ','))
    if c['b'] == c['h']:
        return 'height %d, full key, %s signatures' % (c['h'], format(c['N'], ','))
    return 'height %d, kept subtree height %d, %s signatures' % (c['h'], c['b'], format(c['N'], ','))

HEADER = '''import FORS.Certificates.Build

/-! Certificates for the proved FORS lifetimes at total height %d (generated by
`scripts/fors_certificates.py`, checked by the kernel with `decide +kernel`, exact rational
arithmetic, no `native_decide`). For each configuration: a Poisson table, the small-route option at
baseline `ρ / 2^128`, the near certificate and `checkSmallF` at `qh ≈ 2^(128 + lx)`, and a cover of
every larger budget up to `2^127` at the survival-weighted baseline. The tables, the options and the
near certificates are rebuilt from their scalars (`poisOf`, `buildOpt`, `buildOptN`) and pass their
checkers by construction (`checkPT_poisOf`, `checkOptB_build`, `checkOptN_build`, `Build.lean`); an option
of the split by big indices (`.J`, `CoverBound/HTermOptionJ.lean`) stores its scalars and its bound and is
checked directly (`checkOptJ`); a cover is checked from its options and its table (`checkCoverW_of_pt`). The layered key reuses the full key's
certificate and checks again only its cover chains, where its keygen credit enters. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false
'''

HEADER_FIRST = 'Certificates for the proved FORS lifetimes at total height %d (generated by\n'
HEADER_REUSE = (" The layered key reuses the full key's\n"
                'certificate and checks again only its cover chains, where its keygen credit enters.')
assert HEADER_FIRST in HEADER and HEADER_REUSE in HEADER

def header_of(pset, h):
    """the header of the certificates of one height of a parameter set"""
    if pset == 'signer':
        return HEADER % h
    assert pset == 'compact'
    return HEADER.replace(HEADER_FIRST, 'Certificates for the FORS lifetimes of the compact parameter set at total height %%d '
                          '(WOTS+C of 32 chains of\nlength 16: key generation makes %d hash calls per leaf, which the '
                          'keygen credit `K` of the cover chains\ncounts; generated by\n' % PSETS[pset]['leaf']
                          ).replace(HEADER_REUSE, '') % h

def same_cover(a, b):
    """Two covers with the same budgets, table and options (their entries may differ)."""
    return (a['qtop'], a['qstart'], a['t'].pm, a['t'].m, a['t'].P, a['t'].J) == \
        (b['qtop'], b['qstart'], b['t'].pm, b['t'].m, b['t'].P, b['t'].J) and len(a['opts']) == len(b['opts']) and \
        all(opt_sig(x) == opt_sig(y) for x, y in zip(a['opts'], b['opts']))

def reuses(c, f):
    """A layered configuration whose certificate is the full key's but for the keygen credit K, which enters
    only the cover chains (checkEntryF): the same table, small-route option, near certificate and covers."""
    return f is not None and cset(c) == cset(f) and (c['k'], c['a']) == (f['k'], f['a']) and \
        (c['b'], c['N'], c['qh'], c['rho']) == (f['b'], f['N'], f['qh'], f['rho']) and \
        (c['t'].m, c['t'].P, c['t'].J, c['t'].pm) == (f['t'].m, f['t'].P, f['t'].J, f['t'].pm) and \
        opt_sig(c['o']) == opt_sig(f['o']) and \
        (c['on'].nt, c['on'].Jn, c['on'].En) == (f['on'].nt, f['on'].Jn, f['on'].En) and \
        len(c['covers']) == len(f['covers']) and len(c['heavy']) == len(f['heavy']) and \
        all(same_cover(a, b) for a, b in zip(c['covers'] + c['heavy'], f['covers'] + f['heavy']))

def cover_def(name, qtop, tab, opts, entries, base=None):
    ents = ',\n    '.join('(%d, %d, %d)' % e for e in entries)
    if base is not None:
        return 'def %s : CoverW := { %s with\n  entries := [\n    %s] }\n' % (name, base, ents)
    return 'def %s : CoverW where\n  qtop := %d\n  tab := %s\n  opts := [%s]\n  entries := [\n    %s]\n' % (
        name, qtop, tab, ', '.join(opts), ents)

def emit(certs, path):
    """The certificates of the configurations of one height. A layered configuration that `reuses` the full key's
    certificate gets only its cover chains (and the full key's names in Lifetimes.lean: c['base'], c['cover_names'])."""
    out = [header_of(cset(certs[0]), certs[0]['h'])]
    full = None
    for c in certs:
        full = emit_one(out, c, full)
    out.append('end FORS.Security.H0\n')
    write_layout(path, '\n'.join(out))

def emit_one(out, c, full, middle=None):
    """Append the certificate of one configuration to out; return the full key's certificate seen so far.
    middle(out, c, tag), if given, appends more definitions after the small route (the SW route's cover); the
    large covers then start at c['large_start'] (default qh + 1)."""
    set_config(c['h'], c['shape'], c['b'], c['k'], c['a'], cset(c))
    b, N, K, H, k, a = c['b'], c['N'], c['K'], c['h'], c['k'], c['a']
    tag = tag_of(c)
    base = full if c['shape'] == 'layered' and reuses(c, full) else None
    c['base'] = tag_of(base) if base else tag
    if base is None:
        out.append('/-- Poisson table of the small route, %s. -/' % describe(c))
        out.append('def tab_%s : PoisT := %s\n' % (tag, lean_tab(c['t'])))
        out.append('theorem tab_%s_ok : checkPT tab_%s = true := checkPT_poisOf (by decide +kernel)\n' % (tag, tag))
        out.append('theorem rate_%s_ok : checkRate %d %d %d %d tab_%s = true := by decide +kernel\n'
                   % (tag, H, b, N, c['qh'], tag))
        out.append('/-- The small-route option at baseline `ρ / 2^128`. -/')
        out.append('def small_%s : Opt := %s\n' % (tag, lean_opt(b, 'tab_' + tag, c['t'], c['o'])))
        out.append('theorem small_%s_ok : checkOpt %d %d %d %d tab_%s small_%s = true :=\n    %s\n'
                   % (tag, H, b, k, a, tag, tag, lean_opt_proof(c['o']) or 'checkOptF_build (by decide +kernel)'))
        on = c['on']
        out.append('/-- The near certificate. -/')
        out.append('def near_%s : OptN := %s\n' % (tag, lean_optN(b, 'tab_' + tag, c['t'], on)))
        out.append('theorem near_%s_ok : checkOptN %d %d %d tab_%s near_%s = true :=\n    checkOptN_build (by decide +kernel)\n'
                   % (tag, H, k, a, tag, tag))
        out.append('/-- The plain rate `ρ`. -/')
        out.append('def rho_%s : ℚ := %s\n' % (tag, q(c['rho'])))
        out.append('theorem check_%s_ok : ForsPotential.checkSmallF %d %d %d %d %d rho_%s small_%s.cthr small_%s.B\n'
                   '    ((2 ^ %d * near_%s.En : ℚ) / 2) = true := by decide +kernel\n'
                   % (tag, H, b, a, N, c['qh'], tag, tag, tag, b, tag))
    else:
        out.append('/-! %s: the certificate of the %s (table, small-route option, near certificate, '
                   'cover tables and options), checked again only where the keygen credit `K = %d` enters: the '
                   'cover chains. -/\n' % (upper1(describe(c)), describe(base), K))
    if middle is not None:
        middle(out, c, tag)
    names = {'': [], 'h': []}
    for kind, lst, chk, of in (('', c['covers'], 'checkCoverW', 'checkCoverW_of_pt'),
                               ('h', c['heavy'], 'checkCoverH', 'checkCoverH_of_pt')):
        for ci, cv in enumerate(lst):
            own = 'cover%s_%s_%d' % (kind, tag, ci)
            if base is None:
                otag = tag
                out.append('/-- Poisson table of %scover %d (budgets up to %d). -/' % ('heavy ' if kind else '', ci, cv['qtop']))
                out.append('def tabc%s_%s_%d : PoisT := %s\n' % (kind, tag, ci, lean_tab(cv['t'])))
                out.append('theorem tabc%s_%s_%d_ok : checkPT tabc%s_%s_%d = true := checkPT_poisOf (by decide +kernel)\n'
                           % (kind, tag, ci, kind, tag, ci))
                for oi, o in enumerate(cv['opts']):
                    out.append('/-- Option %d of %scover %d. -/' % (oi, 'heavy ' if kind else '', ci))
                    name, tabn = 'large%s_%s_%d_%d' % (kind, tag, ci, oi), 'tabc%s_%s_%d' % (kind, tag, ci)
                    out.append('def %s : Opt := %s\n' % (name, lean_opt(b, tabn, cv['t'], o)))
                    out.append('/-- Its threshold and its bound. -/')
                    out.append('def %s_cB : ℚ × ℚ :=\n    (%s,\n     %s)\n' % (name, q(o.cthr), q(o.B)))
                    out.append('theorem %s_ok : checkOptB %d %d %d %d %s %s %s_cB = true :=\n    %s\n'
                               % (name, H, b, k, a, tabn, name, name,
                                  lean_opt_proof(o) or 'checkOptB_build (by decide +kernel)'))
                opts = ['large%s_%s_%d_%d' % (kind, tag, ci, oi) for oi in range(len(cv['opts']))]
                out.append('/-- %s %d: every budget from %d to %d. -/' % (
                    'Heavy cover (one heavy message, one spare slot)' if kind else 'Cover', ci, cv['qstart'], cv['qtop']))
                out.append(cover_def(own, cv['qtop'], 'tabc%s_%s_%d' % (kind, tag, ci), opts, cv['entries']))
                cname = own
            else:
                otag = c['base']
                bcv = (base['heavy'] if kind else base['covers'])[ci]
                cname = 'cover%s_%s_%d' % (kind, otag, ci)
                if cv['entries'] != bcv['entries']:
                    out.append('/-- %s %d with the entries of this keygen credit. -/' % ('Heavy cover' if kind else 'Cover', ci))
                    out.append(cover_def(own, None, None, None, cv['entries'], base=cname))
                    cname = own
            onames = ['large%s_%s_%d_%d' % (kind, otag, ci, oi) for oi in range(len(cv['opts']))]
            names[kind].append(cname)
            out.append('theorem %s_ok : %s %d %d %d %d %d %d %d %s = true :='
                       % (own, chk, H, b, k, a, K, N, cv['qstart'], cname))
            out.append('  %s [%s]\n    (%s)\n    tabc%s_%s_%d_ok\n    (by decide +kernel)\n' %
                       (of, ', '.join(n + '_cB' for n in onames),
                        ' <| '.join(['.cons %s_ok' % n for n in onames] + ['.nil']), kind, otag, ci))
    assert c['complete'], tag
    c['cover_names'] = names
    out.append('/-- The covers reach every budget below `2^127`. -/')
    out.append('theorem covers_%s_ok : ForsPotential.checkCoversH %d %d %d %d %d %d %d [%s] [%s] = true := by'
               % (tag, H, b, k, a, K, N, c.get('large_start', c['qh'] + 1), ', '.join(names['']), ', '.join(names['h'])))
    lems = ', '.join(['cover_%s_%d_ok' % (tag, ci) for ci in range(len(c['covers']))] +
                     ['coverh_%s_%d_ok' % (tag, ci) for ci in range(len(c['heavy']))])
    out.append('  simp only [ForsPotential.checkCoversH, ForsPotential.checkCoversHeavy, Bool.and_eq_true]')
    out.append('  exact ⟨%s, by decide +kernel⟩\n' % lems)
    if c['shape'] == 'pruned' and b == H:
        full = c
    return full

# ---------------- Module layout ----------------
# The certificates of one height are written as many small modules, so that the kernel checks build in parallel
# and start as soon as the checkers are built (`FORS/Checkers/*.lean`, through `Certificates/Build.lean`), not after
# the proofs. `H<h>.lean` is the text of `emit` (its header and its declarations) cut into modules by name: for a
# configuration with tag T (`h22_b22`, `h24_L`, ...; `c22_b12k13`, `c28_Lk21`, ... in the compact set: tag_of), in
# `H<h>/<T'>/` (T' = `B22`, `L`, ...; `B12k13`, `Lk21`, ...):
#   * Data.lean: every definition (tables, options and their thresholds and bounds, near certificates, rates,
#     covers, the SW cover), no check;
#   * Small.lean: the checks of the tables and of the small route (`tab*_ok`, `rate_ok`, `small_ok`, `near_ok`,
#     `check_ok`);
#   * Checks<i>.lean: the checks of the cover options (`large*_ok`), cut where the estimated kernel time of a
#     module would pass OPT_CHUNK seconds (OPT_COST: an option of the split by big indices, `.J`, takes about 2.2 s,
#     an option of one Chernoff factor, `.F`, about 0.7 s);
#   * SW.lean: the check of the SW cover (`sw_ok`);
#   * H<h>/<T'>.lean: the checks of the covers (`cover*_ok`, `covers_ok`), importing the modules above.
# `H<h>.lean` keeps the header's documentation and imports the configurations. A module imports the modules that
# declare the names it uses. With single=True (Bits<bits>/H<h>.lean, a few checks per configuration) each
# configuration is one module H<h>/<T'>.lean.
OPT_COST = {'J': 2.2, 'F': 0.7}
OPT_CHUNK = 9.0

CERT_NAME = re.compile(r'^([a-z]+\d*)_(h\d+_(?:b\d+|Lk\d+|L)|c\d+_(?:b\d+k\d+|Lk\d+))(_.*)?$')

def cert_items(text):
    """the header (up to the options) and the declarations (paragraphs) of a certificate file"""
    head, body = text.split('set_option Elab.async false\n', 1)
    body = body.strip('\n')
    assert body.endswith('end FORS.Security.H0'), 'not a certificate file'
    items = [p for p in body[:-len('end FORS.Security.H0')].strip('\n').split('\n\n')]
    return head + 'set_option Elab.async false\n', items

def item_name(p):
    m = re.search(r'^(def|theorem) (\S+)', p, re.M)
    return (m.group(1), m.group(2)) if m else (None, None)

def write_layout(path, text, single=False):
    """write the text of a certificate file (`emit`, `emit_sw`, `emit_bits`) at `path` as its modules"""
    import shutil
    head, items = cert_items(text)
    d = path[:-len('.lean')]
    parts = d.split(os.sep)
    base = '.'.join(parts[len(parts) - 1 - parts[::-1].index('FORS'):])
    heads = [l.split()[1] for l in head.split('\n') if l.startswith('import ')]
    rest = '\n'.join(l for l in head.split('\n') if not l.startswith('import ')).lstrip('\n')
    doc, opts = rest.split('namespace FORS.Security.H0\n', 1)
    # assign each declaration to a configuration and a module
    configs, mods, owner = [], {}, {}
    pending, kind_of, cost = [], {}, {}
    for p in items:
        kind, name = item_name(p)
        if kind is None:                 # a comment: it goes with the next declaration
            pending.append(p)
            continue
        m = CERT_NAME.match(name)
        assert m, name
        pre, tag, suf = m.group(1), m.group(2), m.group(3) or ''
        if tag not in mods:
            configs.append(tag)
            mods[tag] = {}
        sub = upper1(tag.split('_', 1)[1])
        if single:
            part = ''
        elif kind == 'def':
            part = 'Data'
            if pre.startswith('large') and not suf.endswith('_cB'):
                kind_of[name] = 'J' if ':= .J' in p else 'F'
        elif suf.endswith('_ok') and pre.startswith('large'):
            part = 'Checks'
        elif pre == 'sw':
            part = 'SW'
        elif pre.startswith('cover'):
            part = ''
        else:
            part = 'Small'
        if part == 'Checks':
            c = OPT_COST[kind_of[name[:-len('_ok')]]]
            i, acc = cost.get(tag, (0, 0.0))
            if acc > 0 and acc + c > OPT_CHUNK:
                i, acc = i + 1, 0.0
            cost[tag] = (i, acc + c)
            part = 'Checks%d' % i
        mod = base + '.' + sub + ('.' + part if part else '')
        mods[tag].setdefault(mod, []).extend(pending + [p])
        pending = []
        owner[name] = mod
    assert not pending
    ident = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    files = {}
    def module_text(mod, ps, imports, what):
        out = ['\n'.join('import %s' % i for i in imports), '',
               '/-! %s -/' % what, '', 'namespace FORS.Security.H0\n' + opts.rstrip('\n'), '']
        out.append('\n\n'.join(ps))
        out.append('\nend FORS.Security.H0\n')
        return '\n'.join(out)
    hname = base.split('.', 2)[2].replace('.', '/') + '.lean'
    for tag in configs:
        sub = upper1(tag.split('_', 1)[1])
        top = base + '.' + sub
        for mod, ps in mods[tag].items():
            uses = {w for p in ps for w in ident.findall(p)}
            deps = sorted({owner[w] for w in uses if w in owner and owner[w] != mod})
            part = mod[len(top) + 1:]
            if mod == top:
                deps = sorted(set(deps) | {m for m in mods[tag] if m != top})
            if part == 'Data' or single:
                deps = heads + [x for x in deps if x not in heads]
            what = {
                'Data': 'The certificate `%s` (`Certificates/%s`): its definitions, checked in the modules beside this one.',
                'Small': 'The certificate `%s` (`Certificates/%s`): the checks of its Poisson tables and of its small route.',
                'SW': 'The certificate `%s` (`Certificates/%s`): the check of its SW cover.',
                '': 'The certificate `%s` (`Certificates/%s`): the checks of its covers.' if not single else
                    'The certificate `%s` (`Certificates/%s`).',
            }.get(part, 'The certificate `%%s` (`Certificates/%%s`): the checks of its cover options, part %s.' %
                  part[len('Checks'):]) % (tag, hname)
            files[mod] = module_text(mod, ps, deps, what)
    # the height: the documentation of the header, and the configurations
    doc = doc.rstrip('\n')
    assert doc.endswith(' -/')
    eg = '`B12k13` for `c22_b12k13`, `Lk21` for\n`c28_Lk21`' if configs[0].startswith('c') else '`B22` for `h22_b22`, `L` for\n`h24_L`'
    doc = doc[:-3] + ('\n\nEach configuration is a module `%s/T.lean` (`T` from its tag: %s)%s; the modules build in parallel. -/' % (
                          hname[:-len('.lean')], eg, '' if single else ', which imports the modules\n'
                          '`Data`, `Small`, `Checks*` and `SW` beside it'))
    files[base] = '\n'.join(['import %s.%s' % (base, upper1(t.split('_', 1)[1])) for t in configs]) + '\n\n' + doc + '\n'
    if os.path.isdir(d):
        shutil.rmtree(d)
    for mod, txt in files.items():
        p = os.path.join(os.path.dirname(d), *mod.split('.')[len(base.split('.')) - 1:]) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w').write(txt)
    return sorted(files)

# Attack lifetimes of the FORS FTS in the cover model (one expected cover per 2^127 digest
# queries), by height and kept subtree height (`scripts/scheme.py` `fors_log2_lifetime(h, b, a, k)` at
# a = 10 and k = 24, rounded down). A layered key is attacked as the full key of the same height; with
# lighter FORS, by (h, k, a) in ATTACK_LIGHT.
ATTACK = {
    20: {20: 18798990, 14: 371851, 13: 193219, 12: 100380, 10: 27078, 8: 7303},
    22: {22: 75195938, 20: 20356598, 14: 401494, 13: 208531, 12: 108288, 10: 29187, 8: 7865},
    24: {24: 300783729, 20: 22020747, 14: 433126, 13: 224867, 12: 116724, 10: 31437, 8: 8465},
    26: {26: 1203134891, 20: 23797932, 14: 466871, 13: 242292, 12: 125721, 10: 33835, 8: 9104},
    28: {28: 4812539541, 20: 25695072, 14: 502859, 13: 260873, 12: 135314, 10: 36392, 8: 9786},
}


ATTACK_LIGHT = {(24, 19, 9): 19630036, (24, 23, 9): 82781654}

HEIGHTS = (20, 22, 24, 26, 28)

def pname(c):
    """the name of a configuration's theorem (with `_bits`, `_bits100`) in Lifetimes*.lean; in the compact set, whose
    theorems are in the namespace `FORS.LifetimesCompact`, every name ends with the number of FORS trees"""
    if cset(c) == 'compact':
        return ('h%d_layered' % c['h'] if c['shape'] == 'layered' else
                'h%d_full' % c['h'] if c['b'] == c['h'] else 'h%d_pruned%d' % (c['h'], c['b'])) + '_k%d' % c['k']
    if c['shape'] == 'layered':
        return 'h%d_layered' % c['h'] + ('_k%d' % c['k'] if light(c) else '')
    return 'h%d_full' % c['h'] if c['b'] == c['h'] else 'h%d_pruned%d' % (c['h'], c['b'])

def set_name(pset):
    """'' for the signer-friendly set, 'Compact' for the compact one: the directory of its certificates under
    FORS/Certificates and the suffix of its files FORS/Lifetimes<set>.lean, FORS/Lifetimes<set><bits>.lean"""
    return '' if pset == 'signer' else upper1(pset)

def cert_module(pset): return 'FORS.Certificates' + ('.' + set_name(pset) if set_name(pset) else '')

def cert_dir(root, pset): return os.path.join(root, *cert_module(pset).split('.'))

def lifetimes_path(root, pset, bits=None):
    return os.path.join(root, 'FORS', 'Lifetimes%s%s.lean' % (set_name(pset), '' if bits is None else '%d' % bits))

LIFETIMES_HEADER = '''%s

/-! **Proofs of the proved lifetimes** (generated by `scripts/fors_certificates.py`): one theorem per
configuration, `ForsPotential.det_bitsFH` applied to the configuration's certificates
(`Certificates/H*.lean`). `Main.lean` states each of them again, independently of this file, and
proves it with the theorem here. Small budgets use the linear potential, the one-coin cover
potential at baseline `ρ / 2^128` and the contact bound A4 of the FORS leaves; large budgets use the
one-coin covers at the survival-weighted baseline. A key of `Certificates/H*SW.lean` takes three routes
(`ForsPotential.det_bitsF3`): the survival-weighted route `SWRoute.detSW` between the small and the large one. -/

namespace FORS.Lifetimes

open Security ForsPotential
'''

LIFETIMES_COMPACT_HEADER = '''%s

/-! **Proofs of the lifetimes of the compact parameter set** (generated by `scripts/fors_certificates.py`):
one theorem per configuration (`Params.compactPruned`, `Params.compactLayered`: WOTS+C of 32 chains of length
16, so key generation makes 498 hash calls per leaf of the top tree), `ForsPotential.det_bitsFH` applied to the
configuration's certificates (`Certificates/Compact/H*.lean`), as in `Lifetimes.lean`. `Main.lean` states each
of them again, independently of this file, and proves it with the theorem here. -/

namespace FORS.LifetimesCompact

open Security ForsPotential
'''

def lean_params(c):
    """The configuration as a `Params` term (`Params.pruned`, `Params.layered`, Scheme.lean; `Params.compactPruned`,
    `Params.compactLayered` in the compact set, with the same arguments): the FORS shape (k, a) is part of it."""
    pruned, layered = ('.compactPruned', '.compactLayered') if cset(c) == 'compact' else ('.pruned', '.layered')
    if c['shape'] == 'layered':
        return '%s %d %d %d %d %d %d' % (layered, c['h'], c['d'], splits_of(c)[1], c['k'], c['a'], c['N'])
    return '%s %d %d %d %d %d' % (pruned, c['h'], c['b'], c['k'], c['a'], c['N'])

def lifetimes_order(c):
    """the order of Lifetimes.lean: by height, pruned keys (in PARAMS order) before layered keys, more trees first;
    in the compact set fewer trees first (the order of the lifetimes: `configs`)"""
    if cset(c) == 'compact':
        return (c['h'], c['shape'] == 'layered', c['k'])
    return (c['h'], c['shape'] == 'layered', -c['k'] if c['shape'] == 'layered' else 0)

def emit_lifetimes(certs, path):
    certs = sorted(certs, key=lifetimes_order)
    pset = cset(certs[0])
    assert all(cset(c) == pset for c in certs)
    heights = sorted({c['h'] for c in certs if not c.get('sw')})
    swh = sorted({c['h'] for c in certs if c.get('sw')})
    out = [(LIFETIMES_HEADER if pset == 'signer' else LIFETIMES_COMPACT_HEADER) % '\n'.join(
        ['import FORS.Certificates.Closing'] +
        ['import %s.H%d' % (cert_module(pset), h) for h in heights] +
        ['import FORS.Certificates.H%dSW' % h for h in swh] +
        (['import FORS.SWRoute.Closing', 'import FORS.SWRoute.Proof'] if swh else []))]
    for c in certs:
        b, N, H, K, k, a = c['b'], c['N'], c['h'], c['K'], c['k'], c['a']
        tag, name, P = tag_of(c), pname(c), lean_params(c)
        att = attack(H, c['shape'], b, k, a, pset)
        out.append("/-- %s (%.1f%% of the cover attack's %.4g). -/" % (upper1(describe(c)), 100.0 * N / att, att))
        bt = c['base']
        names = ', '.join('H0.' + n for n in c['cover_names'][''])
        hnames = ', '.join('H0.' + n for n in c['cover_names']['h'])
        out.append('theorem %s_bits : SecurityBits (%s) 127 :=' % (name, P))
        if c.get('sw'):
            # det_bitsF3 (SWRoute/Closing.lean): hSW hb0 H b k a K N, then hH hb hk ha hK hN, qh, the small route,
            # the SW cover and the large route
            out.append('  @det_bitsF3 (%s) (@SWRoute.detSW (%s)) (by decide)\n    %d %d %d %d %d %d\n'
                       '    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) %d\n'
                       '    H0.rho_%s H0.tab_%s H0.small_%s H0.near_%s H0.tab_%s_ok H0.rate_%s_ok\n'
                       '    H0.small_%s_ok H0.near_%s_ok H0.check_%s_ok\n'
                       '    H0.sw_%s H0.sw_%s_ok\n'
                       '    [%s] [%s] H0.covers_%s_ok\n'
                       % (P, P, H, b, k, a, K, N, c['qh'], bt, bt, bt, bt, bt, bt, bt, bt, bt, tag, tag, names, hnames, tag))
            continue
        # the explicit arguments of det_bitsFH (Certificates/Closing.lean): H b k a K N, then hH hb hk ha hK hN, then qh
        out.append('  @det_bitsFH (%s) (by decide) %d %d %d %d %d %d\n'
                   '    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) %d\n'
                   '    H0.rho_%s H0.tab_%s H0.small_%s H0.near_%s H0.tab_%s_ok H0.rate_%s_ok H0.small_%s_ok\n'
                   '    H0.near_%s_ok H0.check_%s_ok [%s] [%s] H0.covers_%s_ok\n'
                   % (P, H, b, k, a, K, N, c['qh'], bt, bt, bt, bt, bt, bt, bt, bt, bt, names, hnames, tag))
    out.append('end FORS.Lifetimes%s\n' % set_name(pset))
    open(path, 'w').write('\n'.join(out))

# Parameter sets of pruned keys, by height: (b, N, lx), b = h being the full key. N is the largest limit that
# `maxn` certified on the grid of lx (step 1/8), rounded down to four significant digits.
PARAMS = {
    20: [
        (20, 17650000, -8.5),
        (14, 327400, -7.375),
        (13, 168300, -7.25),
        (12, 86430, -7.125),
        (10, 22850, -7.0),
        (8, 6036, -6.875),
    ],
    22: [
        (22, 72220000, -8.875),
        (20, 19240000, -8.5),
        (14, 356000, -7.5),
        (13, 182800, -7.375),
        (12, 93890, -7.25),
        (10, 24790, -7.0),
        (8, 6547, -6.875),
    ],
    24: [
        (24, 293000000, -9.125),
        (20, 20920000, -8.625),
        (14, 387200, -7.5),
        (13, 198700, -7.375),
        (12, 101900, -7.25),
        (10, 26860, -7.0),
        (8, 7099, -6.875),
    ],
    26: [
        (26, 1182000000, -9.375),
        (20, 22750000, -8.625),
        (14, 419700, -7.625),
        (13, 215400, -7.375),
        (12, 110500, -7.25),
        (10, 29130, -7.125),
        (8, 7677, -7.0),
    ],
    28: [
        (28, 4731000000, -11.25),
        (20, 24710000, -8.75),
        (14, 455600, -7.625),
        (13, 233500, -7.5),
        (12, 119800, -7.375),
        (10, 31600, -7.125),
        (8, 8313, -7.0),
    ],
}

# Parameter sets of layered keys, by height and FORS shape (h, k, a): (N, lx). The index is not ground (b = h);
# with 24 trees of height 10 the smaller keygen credit of the top layer alone does not move the largest N, which
# is the full key's. The uniform keys of the lifetimes 2^24 and 2^26 are at h = 24 with lighter FORS (the 2^24 key
# in SW_LAYERED).
LAYERED = {
    (24, 23, 9): (73380000, -7.875),
    (24, 24, 10): (293000000, -9.125),
    (26, 24, 10): (1182000000, -9.375),
    (28, 24, 10): (4731000000, -11.25),
}

# Layered keys proved through three routes (det_bitsF3: the small route up to 2^(128 + lx), the SW cover, the large
# route; `sw-emit`, Certificates/H<h>SW.lean), by (h, k, a): (N, lx). 19 trees of height 9 reach 2^24 only this
# way (the two routes alone certify about 15.2 million).
SW_LAYERED = {
    (24, 19, 9): (16777216, -8.75),
}

# The configurations of the compact parameter set (`scripts/scheme.py`, COMPACT), in the order of the generated
# files: (h, shape, b, k, a) -> (N, lx), by height, the pruned keys (per FORS shape: the full key, then b = 20 and 12)
# before the layered keys (10 + 8 + 8 at h = 26, 12 + 8 + 8 at h = 28: PSETS), fewer trees first. The pruned key of
# the lifetime 2^L is at h = L - 2 with 13 trees of height 13, but 2^32 at h = 28 with 16 trees; the layered keys of
# 2^24, ..., 2^32 are (26; 13, 11), (28; 13, 11), (28; 15, 11), (28; 17, 11), (28; 21, 11). N is the largest limit that
# both routes certify at the split lx with the key generation of this set (bisection to 1 part in 2000, rounded down
# to four significant digits; `maxn ... --set compact` searches further), `scripts/scheme.py` COMPACT_BITS127.
COMPACT_PARAMS = {
    (22, 'pruned', 22, 13, 13): (21550000, -13.0),
    (22, 'pruned', 20, 13, 13): (6274000, -12.5),
    (22, 'pruned', 12, 13, 13): (39830, -11.0),
    (24, 'pruned', 24, 13, 13): (86380000, -13.0),
    (24, 'pruned', 20, 13, 13): (7404000, -12.5),
    (24, 'pruned', 12, 13, 13): (47120, -11.0),
    (26, 'pruned', 26, 13, 13): (345500000, -13.0),
    (26, 'pruned', 20, 13, 13): (8626000, -12.5),
    (26, 'pruned', 12, 13, 13): (55120, -11.0),
    (26, 'layered', 26, 13, 11): (17950000, -12.0),
    (28, 'pruned', 28, 13, 13): (1382000000, -13.0),
    (28, 'pruned', 20, 13, 13): (9997000, -13.0),
    (28, 'pruned', 12, 13, 13): (64190, -11.0),
    (28, 'pruned', 28, 16, 13): (7116000000, -12.0),
    (28, 'pruned', 20, 16, 13): (41810000, -11.0),
    (28, 'pruned', 12, 16, 13): (179200, -7.0),
    (28, 'layered', 28, 13, 11): (78380000, -12.5),
    (28, 'layered', 28, 15, 11): (543300000, -12.5),
    (28, 'layered', 28, 17, 11): (1648000000, -11.0),
    (28, 'layered', 28, 21, 11): (6122000000, -13.0),
}

# The cover attack's lifetimes of the compact configurations (`scripts/scheme.py` `fors_log2_lifetime(h, b, a, k)`,
# rounded down; a layered key is attacked as the full key of its height and FORS shape).
COMPACT_ATTACK = {
    (22, 'pruned', 22, 13, 13): 22355604,
    (22, 'pruned', 20, 13, 13): 6558521,
    (22, 'pruned', 12, 13, 13): 46480,
    (24, 'pruned', 24, 13, 13): 89422404,
    (24, 'pruned', 20, 13, 13): 7659122,
    (24, 'pruned', 12, 13, 13): 53449,
    (26, 'pruned', 26, 13, 13): 357689608,
    (26, 'pruned', 20, 13, 13): 8905027,
    (26, 'pruned', 12, 13, 13): 61276,
    (26, 'layered', 26, 13, 11): 21034789,
    (28, 'pruned', 28, 13, 13): 1430758420,
    (28, 'pruned', 20, 13, 13): 10312083,
    (28, 'pruned', 12, 13, 13): 70057,
    (28, 'pruned', 28, 16, 13): 7276064800,
    (28, 'pruned', 20, 16, 13): 42718612,
    (28, 'pruned', 12, 16, 13): 246759,
    (28, 'layered', 28, 13, 11): 84139150,
    (28, 'layered', 28, 15, 11): 564328647,
    (28, 'layered', 28, 17, 11): 1693939816,
    (28, 'layered', 28, 21, 11): 6234457366,
}

def check_tags(pset):
    """the tags (tag_of) and the theorem names (pname) of the configurations of a set are distinct"""
    cs = [dict(set=pset, h=h, shape=shape, b=b, k=k, a=a) for (h, shape, b, _, _, k, a) in configs(pset)]
    assert len({tag_of(c) for c in cs}) == len(cs) == len({pname(c) for c in cs}), 'two configurations share a name'

def lifetime(h, shape, b=None, k=24, a=10, pset='signer'):
    """The proved signature limit of a configuration, None if it has no certificate here."""
    if pset == 'compact':
        return COMPACT_PARAMS.get((h, shape, h if shape == 'layered' else b, k, a), (None,))[0]
    if shape == 'layered':
        return (LAYERED.get((h, k, a)) or SW_LAYERED.get((h, k, a)) or (None,))[0]
    if (k, a) != (24, 10):
        return None
    return next((n for (bb, n, _) in PARAMS.get(h, []) if bb == b), None)

def attack(h, shape, b=None, k=24, a=10, pset='signer'):
    """The cover attack's lifetime of a configuration, None if not computed."""
    if pset == 'compact':
        return COMPACT_ATTACK.get((h, shape, h if shape == 'layered' else b, k, a))
    if (k, a) != (24, 10):
        return ATTACK_LIGHT.get((h, k, a)) if shape == 'layered' else None
    return ATTACK.get(h, {}).get(h if shape == 'layered' else b)

# The uniform (layered) key of each lifetime 2^L: (h, k, a).
UNIFORM = {24: (24, 19, 9), 26: (24, 23, 9), 28: (24, 24, 10), 30: (26, 24, 10), 32: (28, 24, 10)}

def uniform_lifetime(L):
    """The proved signature limit of the uniform key of the lifetime 2^L, None if not certified here."""
    return lifetime(*UNIFORM[L][:1], 'layered', None, *UNIFORM[L][1:])

def uniform_attack(L):
    """The cover attack's lifetime of the uniform key of the lifetime 2^L."""
    return attack(*UNIFORM[L][:1], 'layered', None, *UNIFORM[L][1:])

def configs(pset='signer'):
    """Every configuration of a parameter set (PSETS) with a limit: (h, shape, b, N, lx, k, a)."""
    if pset == 'compact':
        return [(h, shape, b, N, lx, k, a) for (h, shape, b, k, a), (N, lx) in COMPACT_PARAMS.items()]
    out = []
    for h in HEIGHTS:
        for (b, N, lx) in PARAMS.get(h, []):
            out.append((h, 'pruned', b, N, lx, 24, 10))
        for (hh, k, a), v in sorted(LAYERED.items(), key=lambda e: (e[0][0], -e[0][1])):
            if hh == h and v is not None:
                out.append((h, 'layered', h, v[0], v[1], k, a))
    return out

def sw_configs():
    """Every configuration of the three routes: (h, N, lx, k, a)."""
    return [(h, N, lx, k, a) for (h, k, a), (N, lx) in sorted(SW_LAYERED.items())]

def certify_config(h, shape, b, N, lx, verbose=True, k=24, a=10, pset='signer'):
    set_config(h, shape, b, k, a, pset)
    if shape == 'layered':
        assert b == h, 'a layered key keeps every index: B = H'
    return certify(b, N, lx, verbose)

# ---------------- the SW route (SWRoute/ClosingReal.lean, SWRoute/Closing.lean) ----------------
#
# Three routes (det_bitsF3, SWRoute/Closing.lean): the small route up to qh, a SW cover of every budget in
# [qh + 1, qtop] and the large route's covers from qtop + 1. A SW cover (CoverSW) is a Poisson table at qtop, cover
# options (Opt: OptF or OptJ), near options at a baseline (OptNB, scripts/fors_sw_near.py) and entries
# (qa, qb, rho, beta, delta, m, Pb, ic, in, itl): qb <= qtop, the tail certificate itl gives Pb at (qb, m)
# (checkTail, SWRoute/ForecastCert.lean), at x = qb / 2^128 the side conditions checkNumSW with the contact
# coefficient cU = N/2^(b+a) + m, the digest payment cthr(cover) + delta cthr(near) <= beta / 2^128 and
#   satUp(rho, qa / 2^128) + qb B_c + delta qb B_n + coin(qb) + x_b Pb + (qb + K + N) / 2^200 <= 2 qa / 2^128 + K / 2^127.
# Per entry: rho is the least dyadic (2^-SW_PR) passing the rho conditions of checkNumSW but E3 (all monotone in rho
# on [3/2, 2]) with m > 0; m is the E3 cap at rho (so E3 does not move rho; rework/F2/verdict.md, route3.mOf); beta the
# largest dyadic (2^-SW_PB) below its five bounds; delta the least dyadic (2^-SW_PD) above the arming bound; the chain
# is built with Pb from F2's float model (pi.py, excess form, 2^-10 cushion: TailPbadModel), then each entry gets a
# certified tail (SW_TAIL_CERT: scripts/fors_sw_forecast.py make_tailCert / checkTail, reusing a certificate of an
# earlier entry when its Pb is no larger) and is checked again with that Pb; the near option sits at a baseline b0n of SW_BN
# (units 2^-128), the cover option at the threshold floor(beta - delta b0n) on the grid 2^-SW_CKEY (units 2^-128),
# or at a lower threshold already in use.
# The option kinds are pluggable: SW_COVER (maker, checker, Lean emitter of the cover option: `Opt`, OptF or OptJ) and SW_NEAR.

SW_BN = [1000, 1200, 1400, 1500, 1600, 1700, 1800, 2000, 2200, 2500, 3000]
SW_CKEY = 8
SW_PR, SW_PB, SW_PD = 40, 48, 64

def satUpQ(rho, x): return rho * x - rho * (rho - 1) * x ** 2 / 2

def coinQ(q):
    x = Fr(q, 2 ** 128)
    return x ** 2 / 2 ** 30 + x / 2 ** 100 + Fr(1, 2 ** 180)

def cUQ(b, a, N, m): return Fr(N, 2 ** b * 2 ** a) + m

def rho_baseSW(rho, x):
    """the conditions of checkNumSW on rho but E3 (monotone in rho on [3/2, 2])"""
    return (0 <= x and x <= Fr(1, 8) and Fr(3, 2) <= rho and rho <= 2 and
            Fr(1, 2) <= (rho - 1) * (1 - rho * x) and
            4032 * (2 - rho) * x / (1 - x) <= rho - 1 and
            2 - rho <= (1 - x) ** 65)

def rho_condsSW(rho, x, cU):
    """the conditions of checkNumSW on rho (with x, cU): each is monotone in rho on [3/2, 2]"""
    return (rho_baseSW(rho, x) and
            1 + (3 - rho) * x / (1 - x) + cU / (1 - x) ** 3 <= rho and
            0 <= cU)

F2_COIN_A, F2_COIN_B, F2_CUSHION = Fr(1, 2 ** 31), Fr(1, 2 ** 118), Fr(1, 2 ** 30)

def mOfSW(b, N, x, rho):
    """the per-entry cap m (route3.mOf): the E3 cap at rho less N/2^(b+a), the coin 2^-31 x + 2^-118 and 2^-30,
    down to 2^-40; 0 if not positive"""
    v = (rho - 1 - (3 - rho) * x / (1 - x)) * (1 - x) ** 3 - Fr(N, 2 ** (b + FA)) - F2_COIN_A * x - F2_COIN_B - F2_CUSHION
    return rdown(v, 40) if v > 0 else Fr(0)


def betaMaxSW(rho, x):
    return min(rho / (1 + (rho - 1) * x / (1 - x)), 2 * (1 - x), 3 * (1 - x) ** 2, 66 * (1 - x) ** 65, 67 * (1 - x) ** 66)

def deltaSW(rho, x): return (1 - rho * x + rho * (rho - 1) * x ** 2 / 2) * (2 - rho) * x / (1 - x)

def checkNumSW(rho, beta, delta, x, cU):
    """checkNumSW (SWRoute/ClosingReal.lean)"""
    return (rho_condsSW(rho, x, cU) and 0 <= beta and beta <= rho / (1 + (rho - 1) * x / (1 - x)) and
            beta <= 2 * (1 - x) and beta <= 3 * (1 - x) ** 2 and beta <= 66 * (1 - x) ** 65 and
            beta <= 67 * (1 - x) ** 66 and deltaSW(rho, x) <= delta)

def swMain_sides(K, N, qa, qb, rho, delta, BC, BN, Pb):
    """the two sides of swMainQ"""
    xa = Fr(qa, 2 ** 128)
    lhs = satUpQ(rho, xa) + qb * BC + delta * (qb * BN) + coinQ(qb) + Fr(qb, 2 ** 128) * Pb + Fr(qb + K + N, 2 ** 200)
    return lhs, 2 * xa + Fr(K, 2 ** 127)

def swMainQ(K, N, qa, qb, rho, delta, BC, BN, Pb):
    """swMainQ (SWRoute/ClosingReal.lean)"""
    lhs, rhs = swMain_sides(K, N, qa, qb, rho, delta, BC, BN, Pb)
    return lhs <= rhs

def choose_rhoSW(x, cU, P=None, okr=None):
    """the least rho = n / 2^P passing the rho conditions of checkNumSW (or okr, monotone), None if rho = 2 fails"""
    P = P or SW_PR
    def ok(n): return okr(Fr(n, 2 ** P)) if okr else rho_condsSW(Fr(n, 2 ** P), x, cU)
    lo, hi = 3 * 2 ** (P - 1) - 1, 2 ** (P + 1)       # lo fails (rho < 3/2)
    if not ok(hi): return None
    xf, cf = float(x), float(cU)
    if 0 < xf < 0.125:
        y = xf / (1 - xf)
        disc = (1 + xf) ** 2 - 6 * xf
        g = max(2 - 1 / (1 + 4032 * y), ((1 + xf) - math.sqrt(max(disc, 0))) / (2 * xf),
                2 - (1 - xf) ** 65, (1 + 3 * y + cf / (1 - xf) ** 3) / (1 + y))
        n0 = min(hi, max(lo + 1, math.ceil(g * 2 ** P)))
        for d in (2 ** 12, 2 ** 24):         # bracket the float guess
            if ok(n0) and not ok(max(lo, n0 - d)):
                lo, hi = max(lo, n0 - d), n0
                break
            if not ok(n0) and ok(min(hi, n0 + d)):
                lo, hi = n0, min(hi, n0 + d)
                break
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid
    return Fr(hi, 2 ** P)

def paramsSW(b, N, qb):
    """(rho, beta, delta, m) of an entry ending at qb, None if the side conditions fail"""
    x = Fr(qb, 2 ** 128)
    if not x <= Fr(1, 8): return None
    # E3 does not constrain rho, m takes its slack (m > 0 is monotone in rho)
    rho = choose_rhoSW(x, Fr(N, 2 ** (b + FA)), okr=lambda r: rho_baseSW(r, x) and mOfSW(b, N, x, r) > 0)
    if rho is None: return None
    m = mOfSW(b, N, x, rho)
    cU = cUQ(b, FA, N, m)
    beta = rdown(betaMaxSW(rho, x), SW_PB)
    delta = rup(deltaSW(rho, x), SW_PD)
    if not checkNumSW(rho, beta, delta, x, cU): return None
    return rho, beta, delta, m

F2_DIR = os.environ.get('F2_DIR', '/tmp/claude-0/-root-leanXMSS-leanSPHINCS-candidates/'
                        'a131ab4a-9415-4c48-ae68-08b3d654c282/scratchpad/rework/F2')

class TailPbadModel:
    """The tail term of an entry: Pb >= Pbad(m, qb, N) in the excess form (1 - m) Pbad, from F2's float bound
    (pi.py, FORS 19x9 at b = 24 only) times 1 + 2^-10, up to a dyadic with 60 bits (route3.PbFr, FORM=exc).
    MODEL: the certified tail (WP-F, scripts/fors_sw_forecast.py; TailOK in SWRoute/Closing.lean) replaces it."""
    def __init__(self):
        sys.path.insert(0, F2_DIR)
        import pi
        self.pi, self.cache = pi, {}
    def pb(self, b, N, m, qb):
        assert (TOTAL, b, FK, FA) == (24, 24, 19, 9), 'pi.py models FORS 19x9 at b = 24 only'
        key = (m, qb, N)
        if key not in self.cache:
            p = self.pi.Pbad(float(m), float(qb), N) * (1 - float(m)) * (1 + 2 ** -10)
            e = math.floor(math.log2(p)) - 60
            self.cache[key] = Fr(math.ceil(p * 2.0 ** -e), 1) * Fr(2) ** e
        return self.cache[key]
    def check(self, b, N, m, qb, Pb):
        """the tail bound of an entry: here, Pb at least the model's"""
        return self.pb(b, N, m, qb) <= Pb

class TailCertWPF:
    """The certified tail of an entry (WP-F): a TailCert (n0, theta_D, s, P, J) whose exact tail
    max(0, 1 - m) tailQ at (qb, m) is at most Pb (checkTail; scripts/fors_sw_forecast.py, SWRoute/ForecastCert.lean)."""
    def __init__(self):
        sys.modules.setdefault('fors_certificates', sys.modules[__name__])
        import fors_sw_forecast
        self.SF = fors_sw_forecast
    def pb_of(self, b, t, qb, m, c):
        """the Pb of the certificate c at (qb, m), rounded up to 40 significant bits as make_tailCert does; None if its
        side conditions fail there"""
        SF = self.SF
        if not (1 <= c.n0 and len(c.th) == c.n0 and 1 <= t.n1): return None
        for D in range(c.n0):
            th = SF.getD(c.th, D)
            if th < 0 or not all(th * SF.phiQ(FA, t.mu, j) < 2 ** c.s for j in range(FK)): return None
            if SF.vQ(b, FK, FA, t.mu, qb, m, c, D) < 0: return None
        tail = max(Fr(0), 1 - m) * SF.tailQ(b, FK, FA, t, qb, m, c)
        return rup(tail, 40 - math.floor(math.log2(float(tail))))
    def certify(self, b, t, qb, m, pool, Pmax):
        """(index in pool, Pb): a certificate of the pool whose Pb at (qb, m) is at most Pmax, else a new one"""
        for i, c in enumerate(pool):
            Pb = self.pb_of(b, t, qb, m, c)
            if Pb is not None and Pb <= Pmax and self.check(b, t, qb, m, c, Pb): return i, Pb
        c, Pb = self.SF.make_tailCert(b, FK, FA, t, qb, m)
        if Pb > Pmax:
            c, Pb = self.repair(b, t, qb, m, c, Pb)
        pool.append(c)
        return len(pool) - 1, Pb
    def repair(self, b, t, qb, m, c, Pb):
        """make_tailCert's golden-section search can return theta_D = 0 where a positive theta_D is far better
        (seen at D = 0); scan theta_D on a log grid and keep each improvement that passes vQ >= 0"""
        SF = self.SF
        F = SF._F(b, FK, FA, t.mu, qb)
        th = list(c.th)
        for D in range(c.n0):
            best = (F.logterm(D, float(th[D]), float(m)), th[D])
            for i in range(241):
                x = 10.0 ** (-3 + i / 24)
                v = F.logterm(D, x, float(m))
                if v < best[0]:
                    cand = rdown(Fr(x), 20)
                    old, th[D] = th[D], cand
                    ok = SF.vQ(b, FK, FA, t.mu, qb, m, SF.TailCert(c.n0, th, c.s, c.P, c.J), D) >= 0
                    th[D] = old
                    if ok: best = (v, cand)
            th[D] = best[1]
        c2 = SF.TailCert(c.n0, th, c.s, c.P, c.J)
        Pb2 = self.pb_of(b, t, qb, m, c2)
        if Pb2 is not None and Pb2 < Pb and self.check(b, t, qb, m, c2, Pb2): return c2, Pb2
        return c, Pb
    def check(self, b, t, qb, m, c, Pb): return self.SF.checkTail(b, FK, FA, t, qb, m, c, Pb)
    def lean(self, name, c): return 'def %s : SWRoute.TailCert := %s\n' % (name, self.SF.lean_tailCert(c))

class TailCertSearch:
    """The tail term of an entry while the chain is built, self-contained: the Pb of the certified tail itself
    (scripts/fors_sw_forecast.py make_tailCert, cached), so that every entry the search accepts keeps its Pb once
    certified. It replaces F2's float model (TailPbadModel), whose pi.py is not in this repository; the chain that
    model found for the keys of SW_LAYERED is kept in sw_chains.json (SW_PINNED) and replayed."""
    def __init__(self):
        sys.modules.setdefault('fors_certificates', sys.modules[__name__])
        import fors_sw_forecast
        self.SF, self.t = fors_sw_forecast, None
    def bind(self, t): self.t = t
    def pb(self, b, N, m, qb):
        return self.SF.make_tailCert(b, FK, FA, self.t, qb, m)[1]

SW_TAIL_SEARCH = TailCertSearch   # Pb while the chain is built (TailPbadModel: F2's float model, needs F2_DIR)

# The SW chains found by the search, replayed by certify_sw (the entries' budgets, option keys and baselines, and the
# Pb of the search as the bound for the certified tail); the replay is checked exactly (checkCoverSW and the large
# route from the chain's top), and a chain that fails (another K, N or lx) is searched again.
SW_PINNED = os.path.join(HERE, 'sw_chains.json')

def sw_pin_key(h, k, a, b, N, lx): return 'h%d_k%d_a%d_b%d_N%d_lx%r' % (h, k, a, b, N, float(lx))

def sw_pin_get(b, N, lx):
    if not SW_PINNED or not os.path.exists(SW_PINNED): return None
    with open(SW_PINNED) as f:
        return json.load(f).get(sw_pin_key(TOTAL, FK, FA, b, N, lx))
SW_TAIL_CERT = TailCertWPF        # the certified tails of the entries

# -- the option kinds (swap SW_COVER / SW_NEAR to change the options of the SW route) --

class CoverOpt:
    """The SW route's cover option: the option of the smaller bound, one Chernoff factor (OptF) or the split by big
    indices (OptJ) (make_opt, checkOpt, lean_opt as `Opt`); the large route takes the same maker."""
    name, emittable = 'Opt', True
    def __init__(self):
        self.fms = {}
    def maker(self):
        return make_opt
    def make(self, b, t, cthr):
        if id(t) not in self.fms: self.fms[id(t)] = (t, FModel(t))
        o, _ = self.maker()(b, t, self.fms[id(t)][1], cthr)
        return o
    def check(self, b, t, o): return checkOpt(b, t, o)
    def large_maker(self): return self.maker()
    def lean(self, name, b, tab, t, o):
        return 'def %s : Opt := %s\n' % (name, lean_opt(b, tab, t, o))

class CoverOptF(CoverOpt):
    """One Chernoff factor only (OptF, emitted as `Opt.F`), in the SW route and in the large route: for comparison."""
    name = 'F'
    def maker(self): return make_optF

class NearOptNB:
    """The SW route's near option at a baseline: OptNB (scripts/fors_sw_near.py, CoverBound/NearOptionB.lean)."""
    def __init__(self):
        sys.modules.setdefault('fors_certificates', sys.modules[__name__])
        import fors_sw_near
        self.SN = fors_sw_near
    def make(self, b, t, cthr):
        o, _ = self.SN.make_optNB(TOTAL, b, FK, FA, t, cthr)
        return o
    def check(self, b, t, o): return self.SN.check_optNB(TOTAL, b, FK, FA, t, o)
    def lean(self, name, b, tab, t, o):
        again = self.SN.fill_optNB(TOTAL, b, FK, FA, t, o.c1, o.th, o.s, o.cthr)
        assert all(getattr(again, f) == getattr(o, f) for f in self.SN.OptNB.FIELDS), 'the scalars do not rebuild'
        return self.SN.lean_optNB(o, name, tab, TOTAL, b, FK, FA) + '\n'

SW_COVER_KINDS = {'Opt': CoverOpt, 'F': CoverOptF}
SW_COVER = 'Opt'      # the kind of the cover option (the one place to swap it)
SW_NEAR = NearOptNB

# -- the exact checker (SWRoute/Closing.lean) --

class CoverSW:
    def __init__(self, qtop, tab, opts, nopts, tails, entries):
        self.qtop, self.tab, self.opts, self.nopts, self.tails, self.entries = qtop, tab, opts, nopts, tails, entries

def checkEntrySW(b, k, a, K, N, qtop, t, opts, nopts, tails, e, tail):
    """checkEntrySW (SWRoute/Closing.lean); tail.check is checkTail"""
    qa, qb, rho, beta, delta, m, Pb, ic, inr, itl = e
    if not (0 <= ic < len(opts) and 0 <= inr < len(nopts) and 0 <= itl < len(tails)): return False
    o, n, tc = opts[ic], nopts[inr], tails[itl]
    return (qa <= qb and qb <= qtop and tail.check(b, t, qb, m, tc, Pb) and
            checkNumSW(rho, beta, delta, Fr(qb, 2 ** 128), cUQ(b, a, N, m)) and
            0 <= delta and 0 <= o.cthr and 0 <= n.cthr and o.cthr + delta * n.cthr <= beta / 2 ** 128 and
            0 <= o.B and 0 <= n.B and 0 <= Pb and 0 <= m and swMainQ(K, N, qa, qb, rho, delta, o.B, n.B, Pb))

def chainSW(b, k, a, K, N, qtop, t, opts, nopts, tails, last, entries, tail):
    """chainSW (SWRoute/Closing.lean)"""
    for e in entries:
        if not (e[0] <= last and checkEntrySW(b, k, a, K, N, qtop, t, opts, nopts, tails, e, tail)): return False
        last = e[1] + 1
    return qtop < last

def checkCoverSW(H, b, k, a, K, N, qstart, c, cover, near, tail):
    """checkCoverSW (SWRoute/Closing.lean), with the checkers of the option kinds and of the tails"""
    assert (H, k, a) == (TOTAL, FK, FA)
    return (H == b and 31 <= b + a and (k * a + 7) // 8 + (H + 7) // 8 + 1 <= 32 and
            checkRate(b, N, c.qtop, c.tab) and checkPT(c.tab) and
            all(cover.check(b, c.tab, o) for o in c.opts) and all(near.check(b, c.tab, n) for n in c.nopts) and
            chainSW(b, k, a, K, N, c.qtop, c.tab, c.opts, c.nopts, c.tails, qstart, c.entries, tail))

# -- the builder --

class SWBuilder:
    def __init__(self, b, N, t, cover, near, bn=None, ckey=None, margin=0, tail=None):
        self.b, self.N, self.t, self.cover, self.near = b, N, t, cover, near
        self.tail = tail if tail is not None else SW_TAIL_SEARCH()
        if hasattr(self.tail, 'bind'): self.tail.bind(t)
        self.K = kcredit(b)
        self.bn, self.ckey, self.margin = list(bn or SW_BN), ckey or SW_CKEY, Fr(margin)
        self.cov, self.nopt, self.prm = {}, {}, {}
        self.used_c, self.used_n = [], []
    def params(self, qb):
        if qb not in self.prm:
            p = paramsSW(self.b, self.N, qb)
            self.prm[qb] = None if p is None else p + (self.tail.pb(self.b, self.N, p[3], qb),)
        return self.prm[qb]
    def cover_opt(self, key):
        if key not in self.cov: self.cov[key] = self.cover.make(self.b, self.t, Fr(key, 2 ** self.ckey * 2 ** 128))
        return self.cov[key]
    def near_opt(self, c):
        if c not in self.nopt: self.nopt[c] = self.near.make(self.b, self.t, Fr(c, 2 ** 128))
        return self.nopt[c]
    def slack(self, qa, qb, rho, delta, o, n, Pb):
        """(rhs - lhs) / x_a of the main inequality: the slack per budget unit (target 2)"""
        lhs, rhs = swMain_sides(self.K, self.N, qa, qb, rho, delta, o.B, n.B, Pb)
        return (rhs - lhs) / Fr(qa, 2 ** 128)
    def choice(self, qa, qb, reuse=True):
        """the best passing (new options, -slack, key, b0n, rho, beta, delta, m, Pb) for [qa, qb], None if none"""
        p = self.params(qb)
        if p is None: return None
        rho, beta, delta, m, Pb = p
        best = None
        for c in self.bn:
            n = self.near_opt(c)
            kmax = math.floor((beta / 2 ** 128 - delta * n.cthr) * 2 ** 128 * 2 ** self.ckey)
            if kmax <= 0: continue
            keys = [kmax] + (sorted([k for k in self.used_c if k < kmax], reverse=True)[:3] if reuse else [])
            for key in keys:
                o = self.cover_opt(key)
                if not o.cthr + delta * n.cthr <= beta / 2 ** 128: continue
                sl = self.slack(qa, qb, rho, delta, o, n, Pb)
                if sl < self.margin: continue
                cand = ((key not in self.used_c) + (c not in self.used_n), -sl, key, c, rho, beta, delta, m, Pb)
                if best is None or cand[:2] < best[:2]: best = cand
        return best
    def build(self, qstart, qtop, maxent=2000):
        """entries from qstart to qtop, each as wide as it passes (raw: (qa, qb, rho, beta, delta, key, b0n, slack,
        m, Pb))"""
        qa, out = qstart, []
        while True:
            if len(out) >= maxent or self.choice(qa, qa) is None: return None, qa
            if self.choice(qa, qtop) is not None:
                qb = qtop
            else:
                def qb_of(i): return min(qtop, int(qa * 2.0 ** (i / 1024.0)))
                lo, i = 0, 1
                while qb_of(i) < qtop and self.choice(qa, qb_of(i)) is not None:
                    lo, i = i, i * 2
                hi = i
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if self.choice(qa, qb_of(mid)) is not None: lo = mid
                    else: hi = mid
                qb = qb_of(lo)
                if lo == 0:
                    a_, z = qa, qb_of(1)
                    while z - a_ > 1:
                        mm = (a_ + z) // 2
                        if self.choice(qa, mm) is not None: a_ = mm
                        else: z = mm
                    qb = a_
            ch = self.choice(qa, qb)
            _, msl, key, c, rho, beta, delta, m, Pb = ch
            if key not in self.used_c: self.used_c.append(key)
            if c not in self.used_n: self.used_n.append(c)
            out.append((qa, qb, rho, beta, delta, key, c, -msl, m, Pb))
            if qb >= qtop: return out, None
            qa = qb + 1
    def replay(self, qstart, qtop, pin):
        """the raw chain of a pinned chain (entries (qa, qb, key, b0n, Pb)), None if it does not fit here"""
        out, last = [], qstart
        for qa, qb, key, c, Pb in pin['entries']:
            Pb = s_fr(Pb)
            p = paramsSW(self.b, self.N, qb)
            if p is None or qa != last or qb > qtop: return None
            rho, beta, delta, m = p
            o, n = self.cover_opt(key), self.near_opt(c)
            if not o.cthr + delta * n.cthr <= beta / 2 ** 128: return None
            sl = self.slack(qa, qb, rho, delta, o, n, Pb)
            if sl < self.margin: return None
            if key not in self.used_c: self.used_c.append(key)
            if c not in self.used_n: self.used_n.append(c)
            out.append((qa, qb, rho, beta, delta, key, c, sl, m, Pb))
            last = qb + 1
        return out if last == qtop + 1 else None
    def cover_of(self, qtop, raw, tcert, verbose=False):
        """the CoverSW of a built chain: options in first-use order; each entry's search Pb replaced by a certified
        tail (tcert), reused across entries where it is no larger; None if an entry fails with its certified Pb"""
        ck = {k: i for i, k in enumerate(self.used_c)}
        nk = {c: i for i, c in enumerate(self.used_n)}
        pool, entries = [], []
        for (qa, qb, rho, beta, delta, key, c, _, m, Pb0) in raw:
            itl, Pb = tcert.certify(self.b, self.t, qb, m, pool, Pb0)
            if verbose: print('    tail at 2^%.4f: cert %d, Pb 2^%.2f (search 2^%.2f)' % (
                math.log2(qb), itl, math.log2(Pb), math.log2(Pb0)), flush=True)
            if Pb > Pb0 and self.slack(qa, qb, rho, delta, self.cover_opt(key), self.near_opt(c), Pb) < 0: return None
            entries.append((qa, qb, rho, beta, delta, m, Pb, ck[key], nk[c], itl))
        return CoverSW(qtop, self.t, [self.cover_opt(k) for k in self.used_c], [self.near_opt(c) for c in self.used_n],
                       pool, entries)

def large_startSW(b, N, maker=None, lo=-9.0, hi=-2.0, step=1 / 64, refine=6):
    """the least budget (lx grid, then bisection) from which the large route's light cover reaches 2^127"""
    tc = make_poisT(b, N, 2 ** 127)
    B = Builder(b, N, tc, FModel(tc), maker)
    def single(lx):
        q = int(2 ** (128 + lx))
        try:
            return B.ok(q, q) is not None
        except Exception:          # the float search found no option at this threshold
            return False
    lx, prev = lo, None
    while lx <= hi and not single(lx):
        prev, lx = lx, lx + step
    if lx > hi: return None
    if prev is not None:
        a_, z = prev, lx
        for _ in range(refine):
            m = (a_ + z) / 2
            if single(m): z = m
            else: a_ = m
        lx = z
    while lx <= hi:
        q = int(2 ** (128 + lx))
        if B.build(q, TOP=2 ** 127) is not None: return q
        lx += step / 8
    return None

def sw_small_lx(b, N, lo=-12.0, hi=-6.0, step=0.125):
    """the largest lx of the grid at which the small route passes"""
    best, lx = None, lo
    while lx <= hi + 1e-9:
        if small_route(b, N, lx, verbose=False) is not None: best = lx
        elif best is not None: break
        lx += step
    return best

def sw_cover_part(b, N, s, cover=None, large=None, verbose=True, tails=True, pin=True, **kw):
    """the SW cover from qh + 1 to the start of the large route - 1: the pinned chain (sw_pin_get) if it passes, else
    the search (large_startSW, SWBuilder.build); (sw, raw, qL), with sw None if not tails; None if it fails"""
    cover = cover or SW_COVER
    ck = SW_COVER_KINDS[cover](); nk = SW_NEAR()
    lk = SW_COVER_KINDS[large or cover]() if (large or cover) != cover else ck
    K = kcredit(b)
    p = sw_pin_get(b, N, s['lx']) if pin and not kw and cover == 'Opt' and lk is ck else None
    if p is not None:
        qtop = p['qtop']
        t = make_poisT(b, N, qtop)
        assert checkPT(t) and checkRate(b, N, qtop, t)
        SB = SWBuilder(b, N, t, ck, nk)
        raw = SB.replay(s['qh'] + 1, qtop, p)
        if raw is not None and not tails:
            return None, raw, qtop + 1
        if raw is not None:
            tk = SW_TAIL_CERT()
            sw = SB.cover_of(qtop, raw, tk, verbose)
            if sw is not None and checkCoverSW(TOTAL, b, FK, FA, K, N, s['qh'] + 1, sw, ck, nk, tk):
                if verbose: print('  SW cover: the pinned chain (%s) passes' % os.path.basename(SW_PINNED), flush=True)
                return sw, raw, qtop + 1
        if verbose: print('  SW cover: the pinned chain fails here, searching again', flush=True)
    qL = large_startSW(b, N, lk.large_maker())
    if qL is None:
        if verbose: print('  large route: no start found', flush=True)
        return None
    qtop = qL - 1
    if verbose: print('  large route (%s) from 2^%.4f; SW cover of [2^%.4f, 2^%.4f]' % (
        lk.name, math.log2(qL), math.log2(s['qh'] + 1), math.log2(qtop)), flush=True)
    t = make_poisT(b, N, qtop)
    assert checkPT(t) and checkRate(b, N, qtop, t)
    SB = SWBuilder(b, N, t, ck, nk, **kw)
    raw, stuck = SB.build(s['qh'] + 1, qtop)
    if raw is None:
        if verbose: print('  SW cover FAIL at 2^%.4f' % math.log2(stuck), flush=True)
        return None
    if not tails:
        return None, raw, qL
    tk = SW_TAIL_CERT()
    sw = SB.cover_of(qtop, raw, tk, verbose)
    if sw is None:
        if verbose: print('  SW cover FAIL with the certified tails', flush=True)
        return None
    assert checkCoverSW(TOTAL, b, FK, FA, K, N, s['qh'] + 1, sw, ck, nk, tk), 'checkCoverSW fails'
    return sw, raw, qL

def sw_pin_of(c):
    """the pinned form of the SW chain of a certificate (sw_chains.json)"""
    sw = c['sw']
    keys = [round(o.cthr * 2 ** 128 * 2 ** SW_CKEY) for o in sw.opts]
    bns = [round(n.cthr * 2 ** 128) for n in sw.nopts]
    return dict(qtop=sw.qtop, entries=[[e[0], e[1], keys[e[7]], bns[e[8]], fr_s(e[6])] for e in sw.entries])

def sw_cert(b, N, s, part, covers=None, cover=None, large=None):
    """the certificate dict of a key of the three routes (certify_sw) from its parts"""
    sw, raw, qL = part
    cover = cover or SW_COVER
    ck = SW_COVER_KINDS[cover](); nk = SW_NEAR(); tk = SW_TAIL_CERT()
    c = dict(h=TOTAL, shape=SHAPE, d=num_layers(), K=kcredit(b), b=b, k=FK, a=FA, N=N, lx=s['lx'], qh=s['qh'],
             rho=s['rho'], t=s['t'], o=s['o'], on=s['on'], sw=sw, sw_raw=raw, sw_kinds=(ck, nk, tk), large_start=qL,
             covers=[], heavy=[], complete=None)      # None: the large route only as found by large_startSW
    if covers is not None:
        c['covers'], c['heavy'], c['complete'] = covers
    return c

def certify_sw(b, N, lx=None, cover=None, large=None, verbose=True, emit_large=True, tails=True, pin=True, **kw):
    """the small route at lx (default: the largest on the 1/8 grid), the SW cover from qh + 1 and the large route
    from the SW cover's top + 1; None if a part fails. tails=False: the search's model tails only (no SW cover)."""
    cover = cover or SW_COVER
    lk = SW_COVER_KINDS[large or cover]()
    if lx is None: lx = sw_small_lx(b, N)
    if lx is None:
        if verbose: print('N %d: the small route fails everywhere' % N, flush=True)
        return None
    s = small_route(b, N, lx, verbose)
    if s is None: return None
    s['lx'] = lx
    part = sw_cover_part(b, N, s, cover, large, verbose, tails, pin, **kw)
    if part is None: return None
    sw, raw, qL = part
    if not tails:
        return dict(N=N, lx=lx, qh=s['qh'], sw=None, sw_raw=raw, large_start=qL)
    if verbose:
        print('  SW cover OK: %d entries, %d cover options (%s), %d near options, %d tail certificates' % (
            len(sw.entries), len(sw.opts), SW_COVER_KINDS[cover].name, len(sw.nopts), len(sw.tails)), flush=True)
    covers = None
    if emit_large:
        covers = large_covers(b, N, s['qh'], qL, verbose, lk.large_maker())
        assert covers is not None, 'the large route fails from its start'
    return sw_cert(b, N, s, part, covers, cover, large)

def sw_report(c):
    """the entries of a SW cover, with the slack per budget unit of each at its width"""
    for (qa, qb, rho, beta, delta, key, bn, sl, m, Pb) in c['sw_raw']:
        print('  [2^%8.4f, 2^%8.4f] rho %.6f beta %.5f delta %.3e b0c %.4f b0n %d slack/unit %+.5f%s' % (
            math.log2(qa), math.log2(qb), float(rho), float(beta), float(delta), key / 2 ** SW_CKEY, bn, float(sl),
            '' if m is None else '  m %.4f Pb 2^%.2f' % (float(m), math.log2(Pb))))

def sw_scan(b, N, lx0, lx1, cover=None, step=1 / 16, **kw):
    """the K model's view: entries of fixed width 2^step from lx0 to lx1 at the SW table of qtop = 2^lx1, the best
    choice of each (fresh options allowed); returns the worst slack per unit and where"""
    ck = SW_COVER_KINDS[cover or SW_COVER](); nk = SW_NEAR()
    qtop = int(2 ** (128 + lx1))
    t = make_poisT(b, N, qtop)
    SB = SWBuilder(b, N, t, ck, nk, margin=-1, **kw)
    worst, lx = None, lx0
    while lx < lx1 - 1e-12:
        qa, qb = int(2 ** (128 + lx)), min(qtop, int(2 ** (128 + lx + step)))
        ch = SB.choice(qa, qb, reuse=False)
        sl = None if ch is None else float(-ch[1])
        print('  lx %7.4f: slack/unit %s%s' % (lx, 'side conditions fail' if ch is None else '%+.5f' % sl,
              '' if ch is None else '  (b0c %.4f, b0n %d)' % (ch[2] / 2 ** SB.ckey, ch[3])), flush=True)
        if sl is None: return None, lx
        if worst is None or sl < worst[0]: worst = (sl, lx)
        lx += step
    return worst

SW_HEADER = '''import FORS.Certificates.Build
import FORS.Checkers.SWRoute

/-! The certificate of %s (generated by
`scripts/fors_certificates.py sw-emit`, checked by the kernel with `decide +kernel`, exact rational
arithmetic, no `native_decide`), for three routes (`ForsPotential.det_bitsF3`):
  * the small route at `qh = %d`;
  * a SW cover of every budget from `qh + 1` to `%d` (`SWRoute.checkCoverSW`: a Poisson
    table, %d cover option(s), %d near option(s) at a baseline, %d tail certificate(s) and %d entries);
  * the large route's covers from the SW cover's top `+ 1`. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false
'''

def sw_block(out, c, tag):
    """the SW cover of a configuration and its check"""
    sw, (ck, nk, tk) = c['sw'], c['sw_kinds']
    assert ck.emittable, 'the %s cover option has no Lean form here' % ck.name
    b, N, K, H, k, a = c['b'], c['N'], c['K'], c['h'], c['k'], c['a']
    tab = 'tabsw_%s' % tag
    out.append('/-- Poisson table of the SW cover (budgets up to %d). -/' % sw.qtop)
    out.append('def %s : PoisT := %s\n' % (tab, lean_tab(sw.tab)))
    for i, o in enumerate(sw.opts):
        out.append('/-- Cover option %d of the SW cover (threshold %.6f / 2^128). -/' % (i, float(o.cthr * 2 ** 128)))
        out.append(ck.lean('swc_%s_%d' % (tag, i), b, tab, sw.tab, o))
    for i, n in enumerate(sw.nopts):
        out.append('/-- Near option %d of the SW cover (baseline %.6f / 2^128). -/' % (i, float(n.cthr * 2 ** 128)))
        out.append(nk.lean('swn_%s_%d' % (tag, i), b, tab, sw.tab, n))
    for i, tc in enumerate(sw.tails):
        out.append('/-- Tail certificate %d of the SW cover. -/' % i)
        out.append(tk.lean('swt_%s_%d' % (tag, i), tc))
    ents = ',\n    '.join(lean_entrySW(e) for e in sw.entries)
    out.append('/-- The SW cover: every budget from %d to %d. -/' % (c['qh'] + 1, sw.qtop))
    out.append('def sw_%s : SWRoute.CoverSW where\n  qtop := %d\n  tab := %s\n  opts := [%s]\n'
               '  nopts := [%s]\n  tails := [%s]\n  entries := [\n    %s]\n' % (
                   tag, sw.qtop, tab, ', '.join('swc_%s_%d' % (tag, i) for i in range(len(sw.opts))),
                   ', '.join('swn_%s_%d' % (tag, i) for i in range(len(sw.nopts))),
                   ', '.join('swt_%s_%d' % (tag, i) for i in range(len(sw.tails))), ents))
    out.append('theorem sw_%s_ok : SWRoute.checkCoverSW %d %d %d %d %d %d %d sw_%s = true := by decide +kernel\n'
               % (tag, H, b, k, a, K, N, c['qh'] + 1, tag))

def lean_entrySW(e):
    """an entry as a Lean tuple (qa, qb, ρ, β, δ, m, Pb, ic, in, itl)"""
    return '(%d, %d, %s, %s, %s, %s, %s, %d, %d, %d)' % (e[0], e[1], q(e[2]), q(e[3]), q(e[4]), q(e[5]), q(e[6]),
                                                      e[7], e[8], e[9])

def emit_sw(c, path):
    sw = c['sw']
    assert c['complete'], 'the large route is not complete'
    out = [SW_HEADER % (describe(c), c['qh'], sw.qtop, len(sw.opts), len(sw.nopts), len(sw.tails), len(sw.entries))]
    emit_one(out, c, None, middle=sw_block)
    out.append('end FORS.Security.H0\n')
    write_layout(path, '\n'.join(out))

def sw_args(argv):
    """H K A N [LX] and --cover Opt|F, --large Opt|F, --ckey n, --bn a,b,..., --margin m"""
    pos, kw, i = [], {}, 0
    while i < len(argv):
        if argv[i].startswith('--'):
            kw[argv[i][2:]] = argv[i + 1]; i += 2
        else:
            pos.append(argv[i]); i += 1
    h, k, a, N = int(pos[0]), int(pos[1]), int(pos[2]), int(float(pos[3]))
    lx = float(pos[4]) if len(pos) > 4 else None
    opts = dict(cover=kw.get('cover', SW_COVER), large=kw.get('large'))
    if 'ckey' in kw: opts['ckey'] = int(kw['ckey'])
    if 'bn' in kw: opts['bn'] = [int(v) for v in kw['bn'].split(',')]
    if 'margin' in kw: opts['margin'] = Fr(kw['margin'])
    set_config(h, 'layered', h, k, a)
    return h, N, lx, opts


# ---------------- fewer bits: the small route alone (Certificates/ClosingBits.lean) ----------------

def checkSmallS(b, N, qh, bits, rho, cthr, B, c):
    """ForsPotential.checkSmallS: checkSmallF with the right-hand side 2^(128 - bits), bits <= 127, qh >= 2^bits - 1"""
    x = Fr(qh, 2 ** 128)
    rate = Fr(N, 2 ** b * 2 ** FA)
    conds = [bits <= 127, 2 ** bits <= qh + 1, Fr(3, 2) <= rho, rho <= 2, 1 + 4032 * (2 - rho) * x <= rho,
             1 + 66 * x <= rho, 64 * x <= 1, qh <= 2 ** 127, N <= 2 ** 70, cthr <= rho / 2 ** 128, 0 <= B, 0 <= c,
             rate <= rho - 1 - x]
    return all(conds) and small_lhs(b, N, qh, rho, B, c) <= 2 ** (128 - bits)

def best_opt_bits(b, t, cthr):
    """float search of the option (c1, th) of one Chernoff factor minimizing B, mirroring optB: the bound tables
    are convexified (convexify) and the Chernoff term divides by the truncated exponential expLow(th cthr, J)"""
    import numpy as np
    from scipy.stats import poisson
    from scipy.special import gammaln
    L, KQf, n1, mu = 2 ** b, 2.0 ** -TOTAL, t.n1, float(t.mu)
    n = np.arange(n1 + 1)
    ps, tail = poisson.pmf(n, mu), poisson.sf(n1, mu)
    m1 = KQf * np.array([float(P1[i]) for i in n]) ** FK
    m2 = KQf * KQf * np.array([float(P2[i]) for i in n]) ** FK
    LC = np.array([x / 4 for x in range(-4 * 180, -4 * 60)])
    KS = np.array([x / 4 for x in range(-40, 12)])
    C1 = 2.0 ** np.repeat(LC, len(KS))
    TH = 2.0 ** np.tile(KS, len(LC)) / (L * C1)
    U = TH * C1
    EC1 = np.expm1(U)
    A2 = (EC1 - U) / C1 ** 2
    G = np.minimum(m1[None, :], m2[None, :] / (4 * C1[:, None]))
    Hh = np.minimum(EC1[:, None], TH[:, None] * m1[None, :] + A2[:, None] * m2[None, :])
    for X in (G, Hh):                      # convexify along n, as the exact tables are
        for k in range(1, n1 + 1):
            X[:, k] = np.maximum(X[:, k], X[:, k - 1]) if k == 1 else np.maximum(X[:, k], 2 * X[:, k - 1] - X[:, k - 2])
    Eg = (G * ps).sum(axis=1) + tail * np.maximum(KQf, G[:, -1]) * 3
    Ee = (Hh * ps).sum(axis=1) + tail * np.maximum(EC1, Hh[:, -1]) * 3
    u = TH * float(cthr)
    jj = np.arange(t.J + 1)
    lt = jj[None, :] * np.log(np.maximum(u, 1e-300))[:, None] - gammaln(jj + 1)[None, :]
    m = lt.max(axis=1)
    lexp = m + np.log(np.exp(lt - m[:, None]).sum(axis=1))
    B = L * Eg + np.exp(np.minimum(700, L * np.log1p(Ee) - 1 - np.log(TH) - lexp))
    k = int(np.argmin(B))
    return float(B[k]), float(C1[k]), float(TH[k])

def certify_bits(b, N, bits=100, verbose=True):
    """the small-route certificate at `bits` bits: qh = 2^bits, tables up to n1 = NMAX, an option of one
    Chernoff factor (OptF)"""
    qh = 2 ** bits
    t = make_poisT(b, N, qh, n1=NMAX)
    assert checkPT(t) and checkRate(b, N, qh, t)
    rho = choose_rho(qh)
    cthr = rho / 2 ** 128
    _, c1, th = best_opt_bits(b, t, cthr)
    c1q, thq = dyadic(c1, 24), dyadic(th, 24)
    s = max(0, math.ceil(math.log2(float(thq * c1q))) + 12)
    o = fill_opt(b, t, c1q, thq, s, cthr)
    assert checkOptF(b, t, o)
    on = make_optN(b, t)
    assert checkOptN(t, on)
    c = (2 ** b * on.En) / 2
    lhs = small_lhs(b, N, qh, rho, o.B, c)
    ok = checkSmallS(b, N, qh, bits, rho, o.cthr, o.B, c)
    if verbose:
        print('H %d %s k %d a %d b %d N %d bits %d: lhs / 2^%d = %.6f %s' % (TOTAL, SHAPE, FK, FA, b, N, bits,
              128 - bits, float(lhs / 2 ** (128 - bits)), 'OK' if ok else 'FAIL'), flush=True)
    if not ok:
        return None
    return dict(set=PSET, h=TOTAL, shape=SHAPE, k=FK, a=FA, d=num_layers(), b=b, N=N, bits=bits, qh=qh, rho=rho, t=t, o=o,
                on=on)

def attack_bits(h, shape, b, k, a, bits):
    """the cover attack's lifetime at `bits` bits: E[Y] = 2^-bits per digest query, exact binomial loads
    (scripts/scheme.py fors_log2_lifetime at `level`)"""
    from scipy.stats import binom
    import numpy as np
    bb = h if shape == 'layered' else b
    r = np.arange(0, 2000)
    cov = (1 - (1 - 2.0 ** -a) ** r) ** k
    def log2EY(N):
        return (bb - h) + math.log2((binom.pmf(r, N, 2.0 ** -bb) * cov).sum() + 1e-300)
    lo, hi = 1, 2
    while log2EY(hi) <= -bits: lo, hi = hi, 2 * hi
    while hi - lo > max(1, lo >> 30):
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if log2EY(mid) <= -bits else (lo, mid)
    return lo

def sig4(n):
    """n rounded down to four significant digits"""
    e = max(0, len(str(n)) - 4)
    return n // 10 ** e * 10 ** e

def maxn_bits(h, shape, b, k, a, bits=100, pset='signer'):
    """the largest N certified at `bits` bits (bisection to 1 part in 10^5), rounded down to four digits"""
    set_config(h, shape, b, k, a, pset)
    att = attack_bits(h, shape, b, k, a, bits)
    lo, hi = int(0.9 * att), int(1.01 * att)
    ok = lambda N: certify_bits(b, N, bits, verbose=False) is not None
    assert ok(lo), 'not certified at the lower end %d' % lo
    while hi - lo > max(1, lo // 100000):
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return sig4(lo)

BITS_HEADER = """import FORS.Certificates.Build

/-! Certificates of the FORS lifetimes at %d bits, total height %d (generated by
`scripts/fors_certificates.py emit-bits`, checked by the kernel with `decide +kernel`, exact rational
arithmetic, no `native_decide`). A target of %d bits constrains only the budgets `q < 2^%d`, all of them
small: for each configuration, a Poisson table up to `n1 = %d`, the small-route option of one Chernoff
factor (`.F`) at baseline `ρ / 2^128`, the near certificate and `checkSmallS` at `qh = 2^%d`
(`ClosingBits.lean`). The tables, the options and the near certificates are rebuilt from their scalars
(`poisOf`, `buildOpt`, `buildOptN`) and pass their checkers by construction (`Build.lean`). A layered key of
24 trees of height 10 uses the full key's certificate: the small route does not depend on key generation. -/

namespace FORS.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- one check at a time: with asynchronous elaboration the memory of the finished checks is kept
set_option Elab.async false
"""

BITS_FIRST = 'Certificates of the FORS lifetimes at %d bits, total height %d (generated by\n'
BITS_REUSE = (' A layered key of\n'
              "24 trees of height 10 uses the full key's certificate: the small route does not depend on key generation.")
assert BITS_FIRST in BITS_HEADER and BITS_REUSE in BITS_HEADER

def bits_header_of(pset):
    """the header of the certificates at fewer bits of one height of a parameter set"""
    if pset == 'signer':
        return BITS_HEADER
    assert pset == 'compact'
    return BITS_HEADER.replace(BITS_FIRST, 'Certificates of the FORS lifetimes of the compact parameter set at %d bits, '
                               'total height %d (generated by\n').replace(BITS_REUSE, '')

def emit_bits(certs, path, bits):
    out = [bits_header_of(cset(certs[0])) % (bits, certs[0]['h'], bits, bits, NMAX, bits)]
    for c in certs:
        if c.get('reuse'):
            continue
        set_config(c['h'], c['shape'], c['b'], c['k'], c['a'], cset(c))
        b, N, H, k, a = c['b'], c['N'], c['h'], c['k'], c['a']
        tag = '%d_%s' % (bits, tag_of(c))
        out.append('/-- Poisson table, %s, %d bits. -/' % (describe(c), bits))
        out.append('def tab%s : PoisT := %s\n' % (tag, lean_tab(c['t'])))
        out.append('theorem tab%s_ok : checkPT tab%s = true := checkPT_poisOf (by decide +kernel)\n' % (tag, tag))
        out.append('theorem rate%s_ok : checkRate %d %d %d %d tab%s = true := by decide +kernel\n'
                   % (tag, H, b, N, c['qh'], tag))
        out.append('/-- The small-route option at baseline `ρ / 2^128`. -/')
        out.append('def small%s : Opt := %s\n' % (tag, lean_opt(b, 'tab' + tag, c['t'], c['o'])))
        out.append('theorem small%s_ok : checkOpt %d %d %d %d tab%s small%s = true :=\n    checkOptF_build (by decide +kernel)\n'
                   % (tag, H, b, k, a, tag, tag))
        out.append('/-- The near certificate. -/')
        out.append('def near%s : OptN := %s\n' % (tag, lean_optN(b, 'tab' + tag, c['t'], c['on'])))
        out.append('theorem near%s_ok : checkOptN %d %d %d tab%s near%s = true :=\n    checkOptN_build (by decide +kernel)\n'
                   % (tag, H, k, a, tag, tag))
        out.append('/-- The plain rate `ρ`. -/')
        out.append('def rho%s : ℚ := %s\n' % (tag, q(c['rho'])))
        out.append('theorem check%s_ok : ForsPotential.checkSmallS %d %d %d %d %d %d rho%s small%s.cthr small%s.B\n'
                   '    ((2 ^ %d * near%s.En : ℚ) / 2) = true := by decide +kernel\n'
                   % (tag, H, b, a, N, c['qh'], bits, tag, tag, tag, b, tag))
    out.append('end FORS.Security.H0\n')
    write_layout(path, '\n'.join(out), single=True)

LIFETIMES_BITS_HEADER = """%s

/-! **Proofs of the FORS lifetimes at %d bits** (generated by `scripts/fors_certificates.py emit-bits`): one
theorem per configuration, `ForsPotential.det_bitsS` (`Certificates/ClosingBits.lean`) applied to the
configuration's small-route certificate (`Certificates/Bits%d/H*.lean`). `Main.lean` states each of them
again and proves it with the theorem here. -/

namespace FORS.Lifetimes

open Security ForsPotential
"""

LIFETIMES_BITS_COMPACT_HEADER = """%s

/-! **Proofs of the lifetimes of the compact parameter set at %d bits** (generated by
`scripts/fors_certificates.py emit-bits`): one theorem per configuration (`Params.compactPruned`,
`Params.compactLayered`), `ForsPotential.det_bitsS` (`Certificates/ClosingBits.lean`) applied to the
configuration's small-route certificate (`Certificates/Compact/Bits%d/H*.lean`), as in `Lifetimes%d.lean`.
`Main.lean` states each of them again and proves it with the theorem here. -/

namespace FORS.LifetimesCompact

open Security ForsPotential
"""

def emit_lifetimes_bits(certs, path, bits):
    heights = sorted({c['h'] for c in certs})
    pset = cset(certs[0])
    assert all(cset(c) == pset for c in certs)
    imports = '\n'.join(['import FORS.Certificates.ClosingBits'] +
                        ['import %s.Bits%d.H%d' % (cert_module(pset), bits, h) for h in heights])
    out = [LIFETIMES_BITS_HEADER % (imports, bits, bits) if pset == 'signer' else
           LIFETIMES_BITS_COMPACT_HEADER % (imports, bits, bits, bits)]
    for c in certs:
        b, N, H, k, a = c['b'], c['N'], c['h'], c['k'], c['a']
        bt = '%d_%s' % (bits, tag_of(c['base']))
        att = attack_bits(H, c['shape'], b, k, a, bits)
        out.append("/-- %s, %d bits (%.2f%% of the cover attack's %.5g at %d bits). -/"
                   % (upper1(describe(c)), bits, 100.0 * N / att, att, bits))
        out.append('theorem %s_bits%d : SecurityBits (%s) %d :=' % (pname(c), bits, lean_params(c), bits))
        out.append('  @det_bitsS (%s) (by decide) %d %d %d %d %d %d (by decide) (by decide) (by decide) (by decide)\n'
                   '    (by decide) %d\n'
                   '    H0.rho%s H0.tab%s H0.small%s H0.near%s H0.tab%s_ok H0.rate%s_ok H0.small%s_ok\n'
                   '    H0.near%s_ok H0.check%s_ok\n'
                   % (lean_params(c), H, b, k, a, N, bits, c['qh'], bt, bt, bt, bt, bt, bt, bt, bt, bt))
    out.append('end FORS.Lifetimes%s\n' % set_name(pset))
    open(path, 'w').write('\n'.join(out))

# Limits at fewer bits, by bits: (h, shape, b, k, a) -> N, the largest N certified by `maxn-bits` (bisection),
# rounded down to four significant digits. A layered key of 24 trees of height 10 has the full key's limit.
PARAMS_BITS = {100: {
    (20, 'pruned', 20, 24, 10): 51330000,
    (20, 'pruned', 14, 24, 10): 987800,
    (20, 'pruned', 13, 24, 10): 511100,
    (20, 'pruned', 12, 24, 10): 264400,
    (20, 'pruned', 10, 24, 10): 70800,
    (20, 'pruned', 8, 24, 10): 18940,
    (22, 'pruned', 22, 24, 10): 205300000,
    (22, 'pruned', 20, 24, 10): 55040000,
    (22, 'pruned', 14, 24, 10): 1057000,
    (22, 'pruned', 13, 24, 10): 547400,
    (22, 'pruned', 12, 24, 10): 283200,
    (22, 'pruned', 10, 24, 10): 75780,
    (22, 'pruned', 8, 24, 10): 20270,
    (24, 'pruned', 24, 24, 10): 821300000,
    (24, 'pruned', 20, 24, 10): 59000000,
    (24, 'pruned', 14, 24, 10): 1132000,
    (24, 'pruned', 13, 24, 10): 586000,
    (24, 'pruned', 12, 24, 10): 303100,
    (24, 'pruned', 10, 24, 10): 81090,
    (24, 'pruned', 8, 24, 10): 21690,
    (24, 'layered', 24, 23, 9): 296100000,
    (24, 'layered', 24, 19, 9): 126800000,
    (26, 'pruned', 26, 24, 10): 3285000000,
    (26, 'pruned', 20, 24, 10): 63210000,
    (26, 'pruned', 14, 24, 10): 1212000,
    (26, 'pruned', 13, 24, 10): 627100,
    (26, 'pruned', 12, 24, 10): 324300,
    (26, 'pruned', 10, 24, 10): 86760,
    (26, 'pruned', 8, 24, 10): 23200,
    (28, 'pruned', 28, 24, 10): 13140000000,
    (28, 'pruned', 20, 24, 10): 67710000,
    (28, 'pruned', 14, 24, 10): 1297000,
    (28, 'pruned', 13, 24, 10): 671000,
    (28, 'pruned', 12, 24, 10): 347000,
    (28, 'pruned', 10, 24, 10): 92800,
    (28, 'pruned', 8, 24, 10): 24810,
}}

# The limits of the compact parameter set at fewer bits, by bits: (h, shape, b, k, a) -> N, the largest N certified by
# `maxn-bits ... --set compact` (key generation does not enter the small route), `scripts/scheme.py` COMPACT_BITS100.
# The keys of 2^32 that keep a subtree (16 trees, b = 20 and 12) sign over 100 times per instance, where the option of
# one Chernoff factor and the tables (n <= NMAX) certify 80% and 58% of the cover attack at 100 bits.
COMPACT_BITS = {100: {
    (22, 'pruned', 22, 13, 13): 144000000,
    (22, 'pruned', 20, 13, 13): 40650000,
    (22, 'pruned', 12, 13, 13): 254700,
    (24, 'pruned', 24, 13, 13): 576200000,
    (24, 'pruned', 20, 13, 13): 45830000,
    (24, 'pruned', 12, 13, 13): 286000,
    (26, 'pruned', 26, 13, 13): 2305000000,
    (26, 'pruned', 20, 13, 13): 51600000,
    (26, 'pruned', 12, 13, 13): 320800,
    (26, 'layered', 26, 13, 11): 389100000,
    (28, 'pruned', 28, 13, 13): 9220000000,
    (28, 'pruned', 20, 13, 13): 58040000,
    (28, 'pruned', 12, 13, 13): 359600,
    (28, 'pruned', 28, 16, 13): 27180000000,
    (28, 'pruned', 20, 16, 13): 122700000,
    (28, 'pruned', 12, 16, 13): 499400,
    (28, 'layered', 28, 13, 11): 1556000000,
    (28, 'layered', 28, 15, 11): 3956000000,
    (28, 'layered', 28, 17, 11): 7589000000,
    (28, 'layered', 28, 21, 11): 18250000000,
}}

def lifetime_bits(h, shape, b=None, k=24, a=10, bits=100, pset='signer'):
    """The signature limit proved at `bits` bits, None if it has no certificate here."""
    if pset == 'compact':
        return COMPACT_BITS.get(bits, {}).get((h, shape, h if shape == 'layered' else b, k, a))
    p = PARAMS_BITS.get(bits, {})
    if shape == 'layered':
        return p.get((h, 'layered', h, k, a)) or (p.get((h, 'pruned', h, 24, 10)) if (k, a) == (24, 10) else None)
    return p.get((h, 'pruned', b, k, a))

def uniform_lifetime_bits(L, bits=100):
    """The limit proved at `bits` bits of the uniform (layered) key of the lifetime 2^L."""
    h, k, a = UNIFORM[L]
    return lifetime_bits(h, 'layered', None, k, a, bits)

def configs_bits(bits, pset='signer'):
    """(h, shape, b, k, a, N) of every configuration of a parameter set at `bits` bits: the pruned keys, then the
    layered keys (more trees first), by height; the compact set in the order of COMPACT_PARAMS"""
    if pset == 'compact':
        return [key + (COMPACT_BITS[bits].get(key),) for key in COMPACT_PARAMS]
    out = []
    for h in HEIGHTS:
        for (b, _, _) in PARAMS.get(h, []):
            out.append((h, 'pruned', b, 24, 10, PARAMS_BITS[bits].get((h, 'pruned', b, 24, 10))))
        lay = sorted([key for key in list(LAYERED) + list(SW_LAYERED) if key[0] == h], key=lambda e: -e[1])
        for (hh, k, a) in lay:
            N = PARAMS_BITS[bits].get((h, 'layered', h, k, a))
            if N is None and (k, a) == (24, 10):
                N = PARAMS_BITS[bits].get((h, 'pruned', h, 24, 10))
            out.append((h, 'layered', h, k, a, N))
    return out

# ---------------- the full regeneration, in parallel ----------------
#
# Every configuration splits into independent tasks: its small route and each segment of its large route (a segment
# starts where the previous one stops: cover_segs), the SW cover of a key of the three routes, and the certificate at
# 100 bits. Each task is deterministic (a function of its arguments and of the search cache), so the parallel run
# writes the same files as the sequential one; the workers return their new cache entries to the parent.

import time

def task_small(h, shape, b, N, lx, k, a, pset='signer'):
    set_config(h, shape, b, k, a, pset)
    return small_route(b, N, lx, verbose=False)

def task_seg(h, shape, b, N, k, a, qtop, hv, qstart, pset='signer'):
    set_config(h, shape, b, k, a, pset)
    return cover_segment(b, N, qtop, hv, qstart, verbose=False)

def task_swcover(h, k, a, N, lx):
    set_config(h, 'layered', h, k, a)
    return sw_cover_part(h, N, dict(qh=int(2 ** (128 + lx)), lx=lx), verbose=False)

def task_bits(h, shape, b, k, a, N, bits, pset='signer'):
    set_config(h, shape, b, k, a, pset)
    return certify_bits(b, N, bits, verbose=False)

_TASKS = dict(small=task_small, seg=task_seg, swcover=task_swcover, bits=task_bits)

def _run(task):
    t0 = time.time()
    r = _TASKS[task[0]](*task[1:])
    return r, cache_take(), time.time() - t0

def _label(task):
    k = task[0]
    ps = ' (%s)' % task[-1] if task[-1] in PSETS and task[-1] != 'signer' else ''
    if k == 'small': return 'small  h%d %s b%d k%d N %d%s' % (task[1], task[2], task[3], task[6], task[4], ps)
    if k == 'seg': return 'cover  h%d %s b%d k%d N %d to 2^%.4f%s%s' % (task[1], task[2], task[3], task[5], task[4],
                                                                      math.log2(task[7]), ' heavy' if task[8] else '', ps)
    if k == 'swcover': return 'SW     h%d k%d N %d' % (task[1], task[2], task[4])
    return 'bits%d h%d %s b%d k%d N %d%s' % (task[7], task[1], task[2], task[3], task[4], task[6], ps)

class Engine:
    """runs tasks in a pool of forked workers (jobs > 1) or in this process; results by task"""
    def __init__(self, jobs, verbose=True):
        self.jobs, self.verbose, self.futs, self.res, self.t0, self.cpu = jobs, verbose, {}, {}, time.time(), 0.0
        if jobs > 1:
            import concurrent.futures as cf, multiprocessing as mp
            sys.modules.setdefault('fors_certificates', sys.modules[__name__])
            self.ex = cf.ProcessPoolExecutor(jobs, mp_context=mp.get_context('fork'))
    def submit(self, task):
        if task in self.res or task in self.futs: return
        if self.jobs > 1: self.futs[task] = self.ex.submit(_run, task)
        else: self._done(task, _run(task))
    def _done(self, task, out):
        r, new, dt = out
        _CACHE_NEW.update(new)
        self.cpu += dt
        self.res[task] = r
        if self.verbose:
            print('[%7.1fs] %6.1fs  %s%s' % (time.time() - self.t0, dt, _label(task), '' if r is not None else '  FAIL'),
                  flush=True)
    def get(self, task):
        self.submit(task)
        if task not in self.res: self._done(task, self.futs.pop(task).result())
        return self.res[task]
    def drain(self):
        import concurrent.futures as cf
        for f in cf.as_completed(list(self.futs.values())):
            task = next(t for t, g in self.futs.items() if g is f)
            self._done(task, self.futs.pop(task).result())
    def close(self):
        if self.jobs > 1: self.ex.shutdown()

def config_tasks(h, shape, b, N, lx, k, a, pset='signer'):
    set_config(h, shape, b, k, a, pset)
    qh = int(2 ** (128 + lx))
    return ('small', h, shape, b, N, lx, k, a, pset), [('seg', h, shape, b, N, k, a, qtop, hv, qs, pset)
                                                      for qtop, hv, qs in cover_segs(b, qh, qh + 1)]

def sw_tasks(h, N, lx, k, a, qL=None):
    """the tasks of a key of the three routes: its small route, its SW cover and (qL known) its large route"""
    set_config(h, 'layered', h, k, a)
    if qL is None:
        p = sw_pin_get(h, N, lx)
        qL = p and p['qtop'] + 1
    segs = [] if qL is None else [('seg', h, 'layered', h, N, k, a, qtop, hv, qs)
                                  for qtop, hv, qs in cover_segs(h, int(2 ** (128 + lx)), qL)]
    return ('small', h, 'layered', h, N, lx, k, a), ('swcover', h, k, a, N, lx), segs

def bits_tasks(bits, pset='signer'):
    """the certificates of a parameter set at `bits` bits: (cfg, task or None: reuses the full key's certificate)"""
    out, full = [], {}
    for (h, shape, b, k, a, N) in configs_bits(bits, pset):
        assert N is not None, ('no limit at %d bits' % bits, pset, h, shape, b, k, a)
        if pset == 'signer' and shape == 'layered' and (k, a) == (24, 10) and full.get(h) == N:
            out.append(((h, shape, b, k, a, N), None))
            continue
        if shape == 'pruned' and b == h: full[h] = N
        out.append(((h, shape, b, k, a, N), ('bits', h, shape, b, k, a, N, bits, pset)))
    return out

def regen(root, jobs, what=('emit', 'sw', 'lifetimes', 'bits'), bits=100, sets=tuple(PSETS)):
    """certify every configuration of the parameter sets `sets` (parallel tasks, Engine) and write the files of `what`
    under root, for the signer-friendly set:
    emit: Certificates/H*.lean; sw: Certificates/H*SW.lean; lifetimes: Lifetimes.lean (needs emit and sw);
    bits: Certificates/Bits<bits>/H*.lean and Lifetimes<bits>.lean;
    for the compact set, the same under other names (it has no key of the three routes): Certificates/Compact/H*.lean,
    LifetimesCompact.lean, Certificates/Compact/Bits<bits>/H*.lean, LifetimesCompact<bits>.lean, and
    Certificates/Compact.lean, which imports every certificate of the set (write_collector)."""
    cache_load()
    E = Engine(jobs)
    t0 = time.time()
    for ps in sets: check_tags(ps)
    cfgs = {ps: configs(ps) if 'emit' in what else [] for ps in sets}
    sws = sw_configs() if 'sw' in what and 'signer' in sets else []
    swt = {cfg: sw_tasks(*cfg) for cfg in sws}
    # the longest tasks first: the SW covers, then the large routes of the full keys
    for cfg in sws: E.submit(swt[cfg][1])
    plan = {(ps, cfg): config_tasks(*cfg, pset=ps) for ps in sets for cfg in cfgs[ps]}
    segs = [t for key in plan for t in plan[key][1]] + [t for cfg in sws for t in swt[cfg][2]]
    for t in sorted(segs, key=lambda t: (t[3] != t[1], -t[7])): E.submit(t)
    for key in plan: E.submit(plan[key][0])
    for cfg in sws: E.submit(swt[cfg][0])
    bt = {ps: bits_tasks(bits, ps) if 'bits' in what else [] for ps in sets}
    for ps in sets:
        for _, t in bt[ps]:
            if t: E.submit(t)
    for ps in sets:
        certs = []
        for cfg in cfgs[ps]:
            (h, shape, b, N, lx, k, a), (ts, tsegs) = cfg, plan[ps, cfg]
            s = E.get(ts)
            assert s is not None, ('small route', ps, cfg)
            r = assemble_covers(b, [(t[7], t[8], t[9]) for t in tsegs], [E.get(t) for t in tsegs])
            set_config(h, shape, b, k, a, ps)
            assert r is not None and r[2], ('large route', ps, cfg)
            certs.append(dict(set=PSET, h=TOTAL, shape=SHAPE, d=num_layers(), K=kcredit(b), b=b, k=FK, a=FA, N=N, lx=lx,
                              qh=s['qh'], rho=s['rho'], t=s['t'], o=s['o'], on=s['on'], covers=r[0], heavy=r[1],
                              complete=r[2]))
        d = cert_dir(root, ps)
        os.makedirs(d, exist_ok=True)
        for h in sorted({c['h'] for c in certs}):
            emit([c for c in certs if c['h'] == h], os.path.join(d, 'H%d.lean' % h))
        for cfg in sws if ps == 'signer' else []:
            h, N, lx, k, a = cfg
            ts, tc, tsegs = swt[cfg]
            s = E.get(ts)
            part = E.get(tc)
            assert s is not None and part is not None, ('SW', cfg)
            if not tsegs or tsegs[0][9] != part[2]:          # the large route starts elsewhere: build it now
                tsegs = sw_tasks(h, N, lx, k, a, part[2])[2]
            r = assemble_covers(h, [(t[7], t[8], t[9]) for t in tsegs], [E.get(t) for t in tsegs])
            set_config(h, 'layered', h, k, a)
            assert r is not None and r[2], ('SW large route', cfg)
            s = dict(s, lx=lx)
            c = sw_cert(h, N, s, part, r)
            emit_sw(c, os.path.join(d, 'H%dSW.lean' % h))
            certs.append(c)
        if 'lifetimes' in what:
            emit_lifetimes(certs, lifetimes_path(root, ps))
        if bt[ps]:
            bcerts, full = [], {}
            for (h, shape, b, k, a, N), t in bt[ps]:
                if t is None:
                    c = dict(full[h]); c.update(shape='layered', d=3, reuse=True, base=full[h])
                    bcerts.append(c)
                    continue
                c = E.get(t)
                assert c is not None, t
                c['base'] = c
                if shape == 'pruned' and b == h: full[h] = c
                bcerts.append(c)
            write_bits(bcerts, root, bits, ps)
        if ps != 'signer' and (cfgs[ps] or bt[ps]):
            write_collector(root, ps)
    E.drain()
    E.close()
    cache_save()
    print('written under %s: %.1fs wall, %.1fs in tasks' % (root, time.time() - t0, E.cpu), flush=True)

def write_bits(certs, root, bits, pset='signer'):
    d = os.path.join(cert_dir(root, pset), 'Bits%d' % bits)
    os.makedirs(d, exist_ok=True)
    for h in sorted({c['h'] for c in certs}):
        emit_bits([c for c in certs if c['h'] == h], os.path.join(d, 'H%d.lean' % h), bits)
    emit_lifetimes_bits(certs, lifetimes_path(root, pset, bits), bits)

def write_collector(root, pset):
    """Certificates/<Set>.lean: the import of every certificate module of a set other than the signer-friendly one
    (at 127 bits and at the fewer bits of COMPACT_BITS), so that `lake build FORS.Certificates.<Set>` checks them all"""
    assert pset == 'compact'
    base = cert_module(pset)
    heights = sorted({cfg[0] for cfg in configs(pset)})
    mods = ['%s.H%d' % (base, h) for h in heights] + \
        ['%s.Bits%d.H%d' % (base, bits, h) for bits in sorted(COMPACT_BITS) for h in heights]
    doc = ('/-! Every certificate of the compact parameter set (generated by `scripts/fors_certificates.py`): at 127 bits\n'
           '(`%s/H*.lean`, the two routes) and at %s bits (`%s/Bits*/H*.lean`, the small route), for the %d\n'
           'configurations of `COMPACT_PARAMS`. `%s.lean` and %s apply the closing\ntheorems to them. -/\n'
           % (set_name(pset), ', '.join(map(str, sorted(COMPACT_BITS))), set_name(pset), len(configs(pset)),
              'Lifetimes' + set_name(pset),
              ', '.join('`Lifetimes%s%d.lean`' % (set_name(pset), bits) for bits in sorted(COMPACT_BITS))))
    open(os.path.join(root, *base.split('.')) + '.lean', 'w').write('\n'.join('import ' + m for m in mods) + '\n\n' + doc)

def opt_set(argv):
    """--set NAME (a parameter set of PSETS; default None) and the remaining arguments"""
    if '--set' in argv:
        i = argv.index('--set')
        assert argv[i + 1] in PSETS, 'the parameter sets are: %s' % ', '.join(PSETS)
        return argv[i + 1], argv[:i] + argv[i + 2:]
    return None, argv

def opt_jobs(argv):
    """--jobs N (default: every core) and the remaining arguments"""
    if '--jobs' in argv:
        i = argv.index('--jobs')
        return int(argv[i + 1]), argv[:i] + argv[i + 2:]
    return os.cpu_count() or 1, argv

if __name__ == '__main__':
    one_set, sys.argv = opt_set(sys.argv)        # --set NAME: one parameter set
    pset, sets = one_set or 'signer', (one_set,) if one_set else tuple(PSETS)
    cmd = sys.argv[1] if len(sys.argv) > 1 else None
    if cmd == 'check':
        h, shape, b, N, lx = int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(float(sys.argv[5])), float(sys.argv[6])
        k, a = (int(sys.argv[7]), int(sys.argv[8])) if len(sys.argv) > 8 else (24, 10)
        c = certify_config(h, shape, b, N, lx, k=k, a=a, pset=pset)
        if c is None or not c['complete']:
            sys.exit('NOT certified')
    elif cmd == 'maxn':
        # maxn H SHAPE B N0 [STEP LXLO LXHI]: the largest N (to 1 part in 20000) that both routes certify at some
        # split lx of the grid LXLO, LXLO + STEP, ..., LXHI, starting from a certified N0
        h, shape, b, best = int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(float(sys.argv[5]))
        step, lx_lo, lx_hi = [float(a) for a in sys.argv[6:9]] if len(sys.argv) > 8 else (0.125, -11.5, -6.0)
        k, a = (int(sys.argv[9]), int(sys.argv[10])) if len(sys.argv) > 10 else (24, 10)
        def feasible(N, lx):
            try:
                c = certify_config(h, shape, b, N, lx, verbose=False, k=k, a=a, pset=pset)
            except Exception:       # the float search found no option
                return False
            return c is not None and c['complete']
        best_lx, lx, n0 = None, lx_lo, best
        while lx <= lx_hi + 1e-9:
            lo = best + max(1, best // 20000)
            if feasible(lo, lx):
                hi = lo + lo // 50
                while feasible(hi, lx):
                    lo, hi = hi, hi + hi // 50
                while hi - lo > max(1, lo // 20000):
                    mid = (lo + hi) // 2
                    if feasible(mid, lx): lo = mid
                    else: hi = mid
                best, best_lx = lo, lx
                print('lx %.5f -> N %d' % (lx, lo), flush=True)
            lx += step
        if best_lx is None:
            sys.exit('H %d %s b %d: nothing above N0 = %d was certified on this grid (N0 itself was not checked)'
                     % (h, shape, b, n0))
        print('H %d %s b %d max N ~ %d (lx %s)' % (h, shape, b, best, best_lx))
    elif cmd == 'scan':
        # small-route left-hand sides only, for several lx
        h, shape, b, N = int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(float(sys.argv[5]))
        set_config(h, shape, b)
        for lx in [float(a) for a in sys.argv[6:]]:
            qh = int(2 ** (128 + lx))
            t = make_poisT(b, N, qh)
            fm = FModel(t)
            on = make_optN(b, t)
            c = (2 ** b * on.En) / 2
            rho = choose_rho(qh)
            o, _ = make_opt(b, t, fm, rho / 2 ** 128)
            x = Fr(qh, 2 ** 128)
            rate = Fr(N, 2 ** b * 2 ** FA)
            near = (2 - rho + x + rate) * qh * c
            print('lx %s: rho %.6f 2^128B %.5f coin %.5f near %.5f lhs %.6f rate ok %s' % (
                lx, float(rho), float(2 ** 128 * o.B), float(Fr((2 * scanMb(b) - 1) * qh, scanMb(b) * 2 ** 129)),
                float(near), float(small_lhs(b, N, qh, rho, o.B, c)), rate <= rho - 1 - x), flush=True)
    elif cmd in ('emit', 'emit-lifetimes', 'regen'):
        # emit [ROOT] [--jobs N]: Certificates/H*.lean and H*SW.lean; emit-lifetimes: and Lifetimes.lean;
        # regen: and the certificates at 100 bits (emit-bits 100): every generated file; of both parameter sets (the
        # compact one under Certificates/Compact, LifetimesCompact*.lean) unless --set names one
        jobs, argv = opt_jobs(sys.argv[2:])
        root = argv[0] if argv else ROOT     # another root: a regression copy
        what = ('emit', 'sw') + (('lifetimes',) if cmd != 'emit' else ()) + (('bits',) if cmd == 'regen' else ())
        regen(root, jobs, what, sets=sets)
        print('written')
    elif cmd in ('sw', 'sw-emit'):
        # sw H K A N [LX] [--cover Opt|F] [--large Opt|F] [--ckey n] [--bn ...]: the three routes of a layered key
        import time
        t0 = time.time()
        h, N, lx, opts = sw_args(sys.argv[2:])
        c = certify_sw(h, N, lx, emit_large=True, **opts)
        if c is None:
            sys.exit('NOT certified')
        sw_report(c)
        sl = min(e[-1] for e in c['sw_raw'])
        print('N %d: small route to qh = 2^%.4f (lx %s), SW cover to 2^%.4f: %d entries, %d + %d options, '
              'least slack/unit %+.6f; large route covers emitted: %s  (%.0fs)' % (
                  N, math.log2(c['qh']), c['lx'], math.log2(c['sw'].qtop), len(c['sw'].entries), len(c['sw'].opts),
                  len(c['sw'].nopts), float(sl), c['complete'], time.time() - t0), flush=True)
        if cmd == 'sw-emit':
            root = sys.argv[sys.argv.index('--root') + 1] if '--root' in sys.argv else ROOT
            path = os.path.join(root, 'FORS', 'Certificates', 'H%dSW.lean' % h)
            emit_sw(c, path)
            print('written %s (%d bytes)' % (path, os.path.getsize(path)))
    elif cmd == 'sw-scan':
        # sw-scan H K A N LX0 LX1 [--cover Opt|F]: fixed-width entries 2^(1/16), the worst slack per unit
        h, k, a, N, lx0, lx1 = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(float(sys.argv[5])), \
            float(sys.argv[6]), float(sys.argv[7])
        _, _, _, opts = sw_args(sys.argv[2:6] + sys.argv[8:])
        opts.pop('large', None)
        print('worst slack/unit, lx:', sw_scan(h, N, lx0, lx1, **opts))
    elif cmd == 'sw-maxn':
        # sw-maxn H K A N0 N1 [--cover Opt|F] [--tails 1]: the largest N in [N0, N1) the three routes certify (N0 must
        # pass); the search's model tails unless --tails 1 (certified tails, slower)
        h, k, a, lo, hi = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(float(sys.argv[5])), int(float(sys.argv[6]))
        argv = sys.argv[7:]
        tails = '--tails' in argv and argv[argv.index('--tails') + 1] == '1'
        if '--tails' in argv: del argv[argv.index('--tails'):argv.index('--tails') + 2]
        _, _, _, opts = sw_args(sys.argv[2:6] + argv)
        def feas(N):
            try:
                c = certify_sw(h, N, None, verbose=False, emit_large=False, tails=tails, **opts)
            except Exception as e:
                print('  N %d: %r' % (N, e), flush=True)
                return False
            return c is not None
        assert feas(lo), 'N0 is not certified'
        while hi - lo > max(1, lo // 4000):
            mid = (lo + hi) // 2
            r = feas(mid)
            print('  N %d: %s' % (mid, r), flush=True)
            if r: lo = mid
            else: hi = mid
        print('max N in [%d, %d) (2^%.5f)' % (lo, hi, math.log2(lo)), flush=True)
    elif cmd == 'maxn-bits':
        # maxn-bits BITS H SHAPE B [K A]: the largest N at BITS bits, four significant digits
        bits, h, shape, b = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
        k, a = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (24, 10)
        N = maxn_bits(h, shape, b, k, a, bits, pset)
        att = attack_bits(h, shape, b, k, a, bits)
        print('bits %d H %d %s b %d k %d a %d: N %d (%.3f%% of the attack %d)' % (bits, h, shape, b, k, a, N, 100.0 * N / att, att), flush=True)
    elif cmd == 'emit-bits':
        # emit-bits BITS [ROOT] [--jobs N]: write FORS/Certificates/BitsBITS/H*.lean and FORS/LifetimesBITS.lean
        jobs, argv = opt_jobs(sys.argv[2:])
        bits = int(argv[0])
        regen(argv[1] if len(argv) > 1 else ROOT, jobs, ('bits',), bits, sets)
        print('written')
    elif cmd == 'relayout':
        # relayout FILE [--single]: write a certificate file in the text of emit (one module per height, as before the
        # layout) as its modules (write_layout), and remove it
        path = sys.argv[2]
        text = open(path).read()
        if text.rstrip().endswith('end FORS.Security.H0'):
            for m in write_layout(path, text, single='--single' in sys.argv):
                print(m)
        else:
            sys.exit('%s is not in the text of emit' % path)
    else:
        sys.exit(__doc__)
