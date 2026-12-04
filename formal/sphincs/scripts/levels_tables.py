#!/usr/bin/env python3
"""Prints the tables of README.md for the levels of 159 and 191 bits, from the pinned tables of
scripts/fors_certificates.py: the limits of each parameter set at its level (LEVEL_PARAMS) and their shares of the
cover attack (LEVEL_ATTACK), then the limits at the second target of the level (LEVEL_BITS).

From formal/sphincs:
    python3 scripts/levels_tables.py [--shares2 [SCRIPTS]]
With --shares2 it also prints the shares of the cover attack at the second target. That attack is not pinned in the
generator: it is computed here as the site's is, by `cover_attack` of the repository's scripts/scheme.py (exact
binomial loads, floats), found in SCRIPTS (default ../../scripts).
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fors_certificates as vc

LIFETIMES = (24, 26, 28, 30, 32)


def pct(x, digits=1): return '%.*f%%' % (digits, 100 * x)


def rows(ps, value):
    """one line per lifetime: the pruned key (full, b = 20, b = 12) and the uniform key, each cell `value(key)`"""
    out = []
    for L in LIFETIMES:
        h, k, a = vc.LEVEL_PRUNED[ps][L]
        hu, ku, au = vc.LEVEL_UNIFORM[ps][L]
        cells = [value((h, 'pruned', b, k, a)) if b <= h and (b == h) == (i == 0) else '—'
                 for i, b in enumerate((h,) + vc.LEVEL_KEPT)]
        out.append('| 2^%d | %d | %d×%d | %s | %s, %d×%d | %s |' % (
            L, h, k, a, ' | '.join(cells), '+'.join(map(str, vc.layers_of(ps, hu, ku, au))), ku, au,
            value((hu, 'layered', hu, ku, au))))
    return out


HEAD = ['| lifetime | h | FORS | full key (b = h) | b = 20 | b = 12 | layered key | its limit |',
        '| ---: | ---: | --- | ---: | ---: | ---: | --- | ---: |']


def main():
    shares2 = '--shares2' in sys.argv
    if shares2:
        args = [a for a in sys.argv[1:] if not a.startswith('--')]
        sys.path.insert(0, args[0] if args else os.path.join(HERE, '..', '..', '..', 'scripts'))
        import scheme
    for level in (159, 191):
        second = vc.SECONDARY[level]
        for ps in vc.sets_of(level):
            P, A, B = vc.LEVEL_PARAMS[ps], vc.LEVEL_ATTACK[ps], vc.LEVEL_BITS[ps][second]
            keys = vc.level_keys(ps)
            assert set(keys) == set(P) == set(A) == set(B), ps
            print('\n## %s (%d configurations)\n' % (ps, len(keys)))
            print('Signature limits N with %d bits:\n' % level)
            print('\n'.join(HEAD + rows(ps, lambda key: format(P[key][0], ','))))
            print('\nAs a share of the cover attack at %d bits:\n' % level)
            print('\n'.join(HEAD + rows(ps, lambda key: pct(P[key][0] / A[key]))))
            sh = {key: P[key][0] / A[key] for key in keys}
            lo, hi = min(sh, key=sh.get), max(sh, key=sh.get)
            print('\nshares: from %s (%s) to %s (%s)' % (pct(sh[lo]), lo, pct(sh[hi]), hi))
            print('\nLimits at %d bits:\n' % second)
            print('\n'.join(HEAD + rows(ps, lambda key: format(B[key], ','))))
            print('\nlimit at %d bits over limit at %d bits: from %.2f to %.2f' % (
                second, level, min(B[key] / P[key][0] for key in keys), max(B[key] / P[key][0] for key in keys)))
            if shares2:
                var = next(v for v in scheme.VARIANTS if scheme.certificate_set(v) == ps)
                att = {key: scheme.cover_attack(var, key[0], key[1], key[2], (key[3], key[4]), second) for key in keys}
                print('\nAs a share of the cover attack at %d bits:\n' % second)
                print('\n'.join(HEAD + rows(ps, lambda key: pct(B[key] / att[key], 2))))
                s2 = sorted((B[key] / att[key], key) for key in keys)
                print('\nshares at %d bits, lowest first: %s' % (
                    second, ', '.join('%s %s' % (pct(x, 2), key) for x, key in s2[:4])))


if __name__ == '__main__':
    main()
