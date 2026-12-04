#!/usr/bin/env python3
"""Writes the sections of FORS/Configurations.lean of the levels of 159 and 191 bits: the signature size and the
Keccak-256 verification cost of each of their 40 shapes (2 levels, 2 parameter sets, 5 pruned and 5 uniform keys),
80 theorems in the style of the 40 written by hand at 127 bits.

From formal/sphincs:
    python3 scripts/configurations_levels.py [DATA]           # rewrite the generated part of FORS/Configurations.lean
    python3 scripts/configurations_levels.py [DATA] --pins    # print the `#print axioms` guards of FORS/Axioms.lean
    python3 scripts/configurations_levels.py [DATA] --table   # print the shapes and their figures
DATA is the site's data file (default ../../site/data.json, which `python3 scripts/scheme.py --json` of the
repository reproduces): the figures are its `size` and `verify` of the rows of level 159 and 191, a pruned shape
being the row with `b == h`. The script recomputes both from the formulas the Lean file proves (`signature_size`,
`Cost.verifyCost`) and stops if a figure differs. Where the digest calls of a shape depend on the height of its
bottom layer (a digest of exactly 32 bytes with the shape's layers, of 33 with others), the cost theorem of the
shape uses that height: a pruned key's is its tree's (`numLayers = 1`), and the cost theorem of a layered key
takes it as a hypothesis, `lowerHeight = ℓ`; the others hold whatever the layers. The generated
part starts at the line MARK and ends before `end FORS.Configurations`.
"""
import json, os, sys, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, 'FORS', 'Configurations.lean')
MARK = '/-! # The levels of 159 and 191 bits'
END = 'end FORS.Configurations'
LEVELS = (159, 191)
SETS = ('signer', 'compact')
WORD = {2: 'two', 4: 'four'}


def call_cost(n):
    """`Cost.callCost`: Keccak-f permutations of a call on n bytes"""
    return n // 136 + 1


def size_of(n, v, h, d, k, a):
    """`signature_size`"""
    return n + n * k * (a + 1) + (4 + n * v) * d + n * h


def digest_calls(h, k, a):
    """`digestCalls`, for every height B of the bottom layer that `Params` allows (6 ≤ B ≤ h): the set of values"""
    return {((h - B + 7) // 8 + (B + 7) // 8 + (k * a + 7) // 8 + 31) // 32 for B in range(6, h + 1)}


def verify_cost(n, v, q, t, h, d, k, a, c):
    """`Cost.verifyCost` with `c` digest calls"""
    step, node = call_cost(2 * n + 32), call_cost(3 * n + 32)
    tree = step + a * node
    return (c * call_cost(3 * n + 36) + k * tree + call_cost(n + 32 + n * k) + d * call_cost(n + 32 + (n + 4))
            + d * ((v * (q - 1) - t) * step + call_cost(n + 32 + n * v)) + h * node)


def shapes(data):
    """the shapes of the two levels, in the order of the file: by level, set, height, pruned before layered, trees"""
    out = []
    for level in LEVELS:
        for var in SETS:
            rows = [c for c in data['configs'] if c['level'] == level and c['variant'] == var
                    and (c['shape'] == 'layered' or c['b'] == c['h'])]
            rows.sort(key=lambda c: (c['h'], c['shape'] == 'layered', c['k'], c['a']))
            names = set()
            for c in rows:
                n, w = data['levels'][str(level)]['n'], {4: 2, 16: 4}[c['wots']['len']]
                v, q, t = c['wots']['v'], c['wots']['len'], c['wots']['t']
                h, d, k, a = c['h'], len(c['layers']), c['k'], c['a']
                assert sum(c['layers']) == h and v * w == 8 * n and level == 8 * n - 1
                # the digest calls: those of the shape's bottom layer; `bottom` is its height when another height
                # would give another count (then the theorems take `lowerHeight` as a hypothesis), else None
                B = c['layers'][-1]
                dc = ((h - B + 7) // 8 + (B + 7) // 8 + (k * a + 7) // 8 + 31) // 32
                bottom = None if digest_calls(h, k, a) == {dc} else B
                assert size_of(n, v, h, d, k, a) == c['size'], ('size', level, var, h, c['shape'], k, a)
                assert verify_cost(n, v, q, t, h, d, k, a, dc) == c['verify'], ('verify', level, var, h, c['shape'], k, a)
                name = 'l%d_%sh%d_%s_k%d' % (level, 'compact_' if var == 'compact' else '', h, c['shape'], k)
                assert name not in names, name
                names.add(name)
                out.append(dict(level=level, var=var, n=n, w=w, v=v, q=q, t=t, h=h, d=d, k=k, a=a, lt=c['lt'],
                                layers=c['layers'], shape=c['shape'], digest=dc, size=c['size'], verify=c['verify'],
                                name=name, steps=v * (q - 1) - t, bottom=bottom))
    assert len(out) == 40, len(out)
    return out


def code_lemmas(n, w, v, steps, q):
    s = '%s%d' % (WORD[w], n)
    return '''/-- At %(n)d bytes, %(word)s-bit digits name the code of %(v)d chains. -/
theorem numChains_of_%(s)s (hn : hashBytes = %(n)d) (hw : winternitzBits = %(w)d) : numChains = %(v)d := by
  rcases Params.code with h | h | h | h | h | h <;> omega

/-- The verifier of the code of %(v)d chains of length %(q)d walks %(steps)d chain steps per key. -/
theorem verifierChainSteps_of_%(s)s (hn : hashBytes = %(n)d) (hw : winternitzBits = %(w)d) :
    Completeness.verifierChainSteps = %(steps)d := by
  have hD : digestBits = %(D)d := by rw [digestBits, hn]
  rcases Params.code_cases with h | h | h | h | h | h
  all_goals first
    | omega
    | (obtain ⟨-, -, hc, hv, hT⟩ := h; rw [Completeness.verifierChainSteps, hc, hv, hT])
''' % dict(n=n, w=w, v=v, steps=steps, q=q, s=s, D=8 * n, word=WORD[w])


def section(c):
    s = '%s%d' % (WORD[c['w']], c['n'])
    what = '%sheight %d, %s, `k = %d`, `a = %d`' % (
        'compact, ' if c['var'] == 'compact' else '', c['h'],
        'one tree' if c['shape'] == 'pruned' else 'layers ' + ' + '.join(map(str, c['layers'])), c['k'], c['a'])
    index = (c['h'] - c['layers'][-1] + 7) // 8 + (c['layers'][-1] + 7) // 8
    if c['bottom'] is None:
        extra, note = '', ''
        digest = 'digestCalls_of %d hH hk ha (by intro B _ _; omega)' % c['digest']
    else:
        # a digest of exactly 32 bytes: its one call rests on the height of the bottom layer
        assert c['digest'] == 1 and index + (c['k'] * c['a'] + 7) // 8 == 32
        note = '\nThe digest is 32 bytes, one call: %d of index, %s, and %d of FORS leaves' % (
            index, 'the bottom layer being %d high' % c['bottom'] if c['d'] > 1 else 'for one tree',
            (c['k'] * c['a'] + 7) // 8)
        if c['d'] > 1:
            extra = '(hℓ : lowerHeight = %d) ' % c['bottom']
            note += ';\nwith a bottom layer of 9 or more it would be 33 bytes, two calls, hence `hℓ`.'
            hB = '((bottomHeight_of_layered (by omega)).trans hℓ)'
        else:
            extra = ''
            note += ' (`numLayers = 1`).'
            hB = '((bottomHeight_of_pruned hd).trans hH)'
        digest = 'digestCalls_of_bottom %d hH hk ha %s (by decide)' % (c['digest'], hB)
    return '''section %(name)s

variable (hH : totalHeight = %(h)d) (hd : numLayers = %(d)d) (hk : forsTrees = %(k)d) (ha : forsHeight = %(a)d)
  (hw : winternitzBits = %(w)d) (hn : hashBytes = %(n)d)
include hH hd hk ha hw hn

/-- Signature size, %(level)d bits, %(what)s: %(size_c)s bytes. -/
theorem size_%(name)s (signature : Signature) : (serializeSignature signature).length = %(size)d := by
  rw [signature_size, hH, hd, hk, ha, numChains_of_%(s)s hn hw, hn]

/-- Verification cost, %(level)d bits, %(what)s: an accepted signature costs %(verify_c)s Keccak-f permutations.%(note)s -/
theorem keccak256_%(name)s %(extra)s(f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions f pk message signature = %(verify)d := by
  rw [verification_compressions f pk message signature haccept, verifyCost, treeCost,
    %(digest_term)s, hH, hd, hk, ha,
    verifierChainSteps_of_%(s)s hn hw, numChains_of_%(s)s hn hw]
  simp only [stepCost, nodeCost, hn]
  rfl

end %(name)s
''' % dict(c, s=s, what=what, size_c=format(c['size'], ','), verify_c=format(c['verify'], ','), extra=extra,
           note=note, digest_term=digest)


def generated(cs):
    out = [MARK + '''

Hash values of 20 bytes (159 bits) and of 24 bytes (191 bits): `hashBytes = 20` or `24` names the level, and with
`winternitzBits` the code (80 or 96 chains of length 4, 40 or 48 chains of length 16). Per level and parameter
set, 10 shapes: the pruned key and the uniform (layered) key of each lifetime `2^24`, …, `2^32`; 40 shapes, 40
size theorems and 40 cost theorems, with the figures of `scripts/scheme.py` (`site/data.json`). This part of
the file is written by `scripts/configurations_levels.py`, which recomputes every figure from the two formulas
(`signature_size`, `Cost.verifyCost`) before it writes it. -/
''']
    for level in LEVELS:
        for var in SETS:
            rows = [c for c in cs if c['level'] == level and c['var'] == var]
            c0 = rows[0]
            pruned = [c for c in rows if c['shape'] == 'pruned']
            layered = [c for c in rows if c['shape'] == 'layered']
            lays, pf = {}, {}
            for c in pruned:
                pf.setdefault('%d×%d' % (c['k'], c['a']), []).append(c['h'])
            for c in layered:
                lays.setdefault(' + '.join(map(str, c['layers'])), []).append('%d×%d' % (c['k'], c['a']))
            text = ('Hash values of %(n)d bytes, WOTS+C of %(v)d chains of length %(q)d and target sum %(t)d '
                    '(`winternitzBits = %(w)d`): the verifier walks %(steps)d chain steps per key and hashes a one-time '
                    'leaf of %(leaf)s bytes. Pruned keys %(pruned)s (trees × height); layered '
                    'keys %(lays)s.') % dict(
                c0, leaf=format(c0['n'] + 32 + c0['n'] * c0['v'], ','),
                pruned=' and '.join('of height%s %s with FORS %s' % (
                    's' if len(hs) > 1 else '', ', '.join(map(str, hs)), f) for f, hs in pf.items()),
                lays=', '.join('%s (FORS %s)' % (lay, ', '.join(f)) for lay, f in lays.items()))
            out.append('/-! ## %d bits, the %s parameter set\n\n%s -/\n' % (
                level, 'signer-friendly' if var == 'signer' else 'compact', textwrap.fill(text, 110)))
            out.append(code_lemmas(c0['n'], c0['w'], c0['v'], c0['steps'], c0['q']))
            out += [section(c) for c in rows]
    return '\n'.join(out) + '\n'


def pins(cs):
    names = sorted('%s_%s' % (kind, c['name']) for c in cs for kind in ('size', 'keccak256'))
    return '\n'.join(
        "/-- info: 'FORS.Configurations.%s' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
        "#guard_msgs (whitespace := lax) in\n#print axioms FORS.Configurations.%s\n" % (x, x) for x in names)


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    data = json.load(open(args[0] if args else os.path.join(ROOT, '..', '..', 'site', 'data.json')))
    cs = shapes(data)
    if '--pins' in sys.argv:
        print(pins(cs), end='')
    elif '--table' in sys.argv:
        for c in cs:
            print('%d %-7s 2^%d h=%d %-7s %-10s %2dx%-2d digest %d size %6d verify %5d  %s' % (
                c['level'], c['var'], c['lt'], c['h'], c['shape'], '+'.join(map(str, c['layers'])), c['k'], c['a'],
                c['digest'], c['size'], c['verify'], c['name'] + ('' if c['bottom'] is None else '  (digest of 32 bytes: bottom layer %d)' % c['bottom'])))
    else:
        text = open(LEAN).read()
        head = text[:text.index(MARK)] if MARK in text else text[:text.rindex(END)]
        open(LEAN, 'w').write(head + generated(cs) + END + '\n')
        print('written', LEAN, '(%d shapes, %d theorems)' % (len(cs), 2 * len(cs)))
