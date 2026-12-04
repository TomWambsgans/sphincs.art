#!/usr/bin/env python3
"""Writes MAIN_LEVELS.txt (in the directory above scripts/, or the path given): the theorems of the levels of 159 and
191 bits for FORS/Main.lean, in its style, from the generator's tables (LEVEL_PARAMS, LEVEL_BITS)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fors_certificates as vc

def us(n):
    s = str(n)
    return '_'.join([s[max(0, i - 3):i] for i in range(len(s), 0, -3)][::-1])

def cons(ps, shape):
    fam = 'compact' if vc.family(ps) == 'compact' else ''
    name = ('Layered' if shape == 'layered' else 'Pruned') if fam else shape
    return '.%s%s%d' % (fam, name, vc.PSETS[ps]['n'])

def params(ps, key, N, named=True):
    h, shape, b, k, a = key
    if shape == 'layered':
        lay = vc.layers_of(ps, h, k, a)
        return ('%s (h := %d) (d := %d) (ℓ := %d) (k := %d) (a := %d) (N := %s)' if named else
                '%s %d %d %d %d %d %s') % (cons(ps, shape), h, len(lay), lay[1], k, a, us(N))
    return ('%s (h := %d) (b := %d) (k := %d) (a := %d) (N := %s)' if named else
            '%s %d %d %d %d %s') % (cons(ps, shape), h, b, k, a, us(N))

def doc(ps, key, N, bits=None):
    h, shape, b, k, a = key
    fors = '%d FORS trees of height %d' % (k, a)
    tail = '%s signatures%s.' % (format(N, ','), '' if bits is None else ' at %d bits' % bits)
    if shape == 'layered':
        return 'Layered key (%s), %s: %s' % (' + '.join(map(str, vc.layers_of(ps, h, k, a))), fors, tail)
    if b == h:
        return 'Full key, %s: %s' % (fors, tail)
    return 'Pruned key, kept subtree of height %d, %s: %s' % (b, fors, tail)

def wrap(items, width=110, indent='    '):
    lines, cur = [], ''
    for it in items:
        if cur and len(indent) + len(cur) + len(it) + 2 > width:
            lines.append(cur + ',')
            cur = it
        else:
            cur = cur + ', ' + it if cur else it
    return (',\n' + indent).join(l.rstrip(',') for l in lines + [cur])

SECURE = '''/-- **The claim at %(bits)d bits**, for the scheme with parameters `P`: every adversary whose runs of the SUF-CMA game
make at most `q ≥ 1` hash queries in total forges with probability at most `q / 2^%(bits)d`. -/
def Secure%(bits)d (P : Params) : Prop :=
  letI := P
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary, HasHashQueryBound adversary q →
    forgeAdvantage adversary ≤ q / ((2 ^ %(bits)d : ℕ) : ℝ≥0∞)

/-- `Secure%(bits)d` is the target `SecurityBits P %(bits)d` of `Statement.lean`, spelled out. -/
theorem secure%(bits)d_iff (P : Params) : Secure%(bits)d P ↔ SecurityBits P %(bits)d := Iff.rfl
'''

def block(out, ps, bits):
    """the theorems of a set at `bits` bits (its level, or its secondary target)"""
    level = vc.level_of(ps)
    main = bits == level
    fam = 'compact' if vc.family(ps) == 'compact' else 'signer-friendly'
    table = {key: v[0] for key, v in vc.LEVEL_PARAMS[ps].items()} if main else vc.LEVEL_BITS[ps].get(bits, {})
    keys = [key for key in vc.level_keys(ps) if key in table]
    if not keys: return
    pre = 'l%d_%s' % (level, 'compact_' if fam == 'compact' else '')
    suffix = '' if main else '_%d' % bits
    ns = 'Lifetimes' + vc.set_name(ps)
    out.append('-- ======== level of %d bits, %s set, %d bits: %d theorems (Secure%d) ========\n'
               % (level, fam, bits, len(keys), bits))
    h0, names, plist = None, [], []
    for key in keys:
        h, shape, b, k, a = key
        N = table[key]
        if h != h0:
            h0 = h
            lays = []                   # the layers of the layered keys of this height (two layerings at some heights)
            for (h1, shape1, _, k1, a1) in keys:
                if h1 == h0 and shape1 == 'layered' and vc.layers_of(ps, h1, k1, a1) not in lays:
                    lays.append(vc.layers_of(ps, h1, k1, a1))
            if names: out.append('')
            out.append('/-! ## %d bits, %s, h = %d%s%s -/\n' % (
                level, fam, h0, ' (layered: %s)' % ' and '.join(' + '.join(map(str, lay)) for lay in lays) if lays else '',
                '' if main else ', at %d bits' % bits))
        c = dict(set=ps, h=h, shape=shape, b=b, k=k, a=a)
        name = pre + vc.pname(c) + suffix
        names.append(name)
        plist.append(params(ps, key, N, named=False))
        out.append('/-- %s -/' % doc(ps, key, N, None if main else bits))
        out.append('theorem %s : Secure%d (%s) :=' % (name, bits, params(ps, key, N)))
        out.append('  %s.%s_bits%s' % (ns, vc.pname(c), '' if main else '%d' % bits))
    out.append('')
    tag = '%d%s%s' % (level, 'Compact' if fam == 'compact' else '', '' if main else '_%d' % bits)
    cn, rn = 'configurations' + tag, 'requestedSecurity' + tag
    out.append('/-- The %d configurations of the %s parameter set of the level of %d bits%s. -/' % (
        len(keys), fam, level, '' if main else ', at their limits at %d bits' % bits))
    out.append('def %s : List Params := [\n  %s]\n' % (cn, wrap(plist, indent='  ')))
    out.append('/-- **%d-bit security of every %s configuration of the level of %d bits%s.** -/' % (
        bits, fam, level, '' if main else ' at its larger limit'))
    out.append('theorem %s : ∀ P ∈ %s, Secure%d P := by' % (rn, cn, bits))
    out.append('  simp only [%s, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,\n    implies_true, and_true]' % cn)
    out.append('  exact ⟨%s⟩\n' % wrap(names))
    out.append('-- names: %s\n' % ' '.join(names))

HEAD = '''-- Block for FORS/Main.lean: the levels of 159 and 191 bits (generated from scripts/fors_certificates.py's tables
-- LEVEL_PARAMS, LEVEL_BITS by scripts/main_levels.py; not part of the library yet).
-- Needs: import FORS.Lifetimes159, FORS.Lifetimes159_127, FORS.LifetimesCompact159, FORS.LifetimesCompact159_127,
-- FORS.Lifetimes191, FORS.Lifetimes191_159, FORS.LifetimesCompact191, FORS.LifetimesCompact191_159 (namespaces
-- FORS.Lifetimes159, FORS.LifetimesCompact159, FORS.Lifetimes191, FORS.LifetimesCompact191), and the constructors
-- Params.pruned20 (h b k a N), Params.layered20 (h d ℓ k a N), Params.compactPruned20, Params.compactLayered20 and the
-- same with 24 of Scheme.lean (hash values of 20 and 24 bytes). `Secure159` and `Secure191` are defined here;
-- `Secure127` is Main.lean's. The secondary targets (127 bits at the level of 159, 159 bits at the level of 191) are
-- the same keys at larger limits, through the small route alone.
'''

if __name__ == '__main__':
    out = [HEAD, SECURE % dict(bits=159), SECURE % dict(bits=191)]
    for level in (159, 191):
        for ps in vc.sets_of(level):
            block(out, ps, level)
        for ps in vc.sets_of(level):
            block(out, ps, vc.SECONDARY[level])
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(HERE), 'MAIN_LEVELS.txt')
    open(path, 'w').write('\n'.join(out))
    print('written', path)
