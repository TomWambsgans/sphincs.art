#!/usr/bin/env python3
"""The lifetimes of the compact parameter set, from the certificate generator (not checked in Lean).

The Lean proofs cover the signer-friendly parameters. For the compact ones, scripts/scheme.py holds the
signature limits that the generator of those proofs (formal/sphincs/scripts/fors_certificates.py) certifies:
COMPACT_BITS127, by its two routes at a split lx, with the key generation of chains of length 16 (498 hash
calls per leaf of the top tree: 16 derivations, 480 chain steps, the leaf and its node) and the compact layers;
COMPACT_BITS100, by its small route.

    python3 scripts/compact_limits.py check                      every entry of both tables is certified
    python3 scripts/compact_limits.py search h shape b k a lx    the largest limit certified at 127 bits
    python3 scripts/compact_limits.py search100 h shape b k a    the largest limit certified at 100 bits
"""

import sys
from multiprocessing import Pool

import scheme
from scheme import vc

vc.SPLITS.update({sum(lay): lay for lay, _ in scheme.COMPACT.uniform.values()})


def kcredit(b):
    """Hash calls of key generation, as the generator's own with 498 calls per leaf in place of 226."""
    if vc.LAYERED_TOP is not None:
        return 498 * 2 ** vc.LAYERED_TOP + 1
    return 498 * 2 ** b + 2 * (vc.TOTAL - b) + 1


vc.kcredit = kcredit


def certified127(h, shape, b, k, a, n, lx):
    try:
        c = vc.certify_config(h, shape, b, n, lx, verbose=False, k=k, a=a)
        return c is not None and c["complete"]
    except Exception:
        return False


def certified100(h, shape, b, k, a, n):
    vc.SPLITS.setdefault(h, (h,))
    vc.set_config(h, shape, b, k, a)
    try:
        return vc.certify_bits(b, n, 100, verbose=False) is not None
    except Exception:
        return False


def search127(h, shape, b, k, a, lx):
    """The largest limit certified at the split lx (bisection to 1 part in 2000), rounded down to four digits."""
    attack = vc.attack_bits(h, shape, b, k, a, 127)
    lo = next((int(f * attack) for f in (0.8, 0.6, 0.4, 0.2) if certified127(h, shape, b, k, a, int(f * attack), lx)), None)
    if lo is None:
        return None
    hi = min(attack, lo + attack // 5)
    while hi - lo > max(1, lo // 2000):
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if certified127(h, shape, b, k, a, mid, lx) else (lo, mid)
    return vc.sig4(lo)


def check(job):
    bits, key, value = job
    ok = certified127(*key, *value) if bits == 127 else certified100(*key, value)
    return bits, key, value, ok


def main():
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == "search":
        h, shape, b, k, a = int(args[0]), args[1], *map(int, args[2:5])
        print(search127(h, shape, b, k, a, float(args[5])))
    elif mode == "search100":
        h, shape, b, k, a = int(args[0]), args[1], *map(int, args[2:5])
        vc.SPLITS.setdefault(h, (h,))
        print(vc.maxn_bits(h, shape, b, k, a, 100))
    else:
        jobs = [(127, key, value) for key, value in scheme.COMPACT_BITS127.items()]
        jobs += [(100, key, value) for key, value in scheme.COMPACT_BITS100.items()]
        failed = 0
        with Pool() as pool:
            for bits, key, value, ok in pool.imap_unordered(check, jobs):
                failed += not ok
                print("%s  %d bits  %s  %s" % ("ok    " if ok else "FAILED", bits, key, value), flush=True)
        sys.exit("%d not certified" % failed if failed else None)


if __name__ == "__main__":
    main()
