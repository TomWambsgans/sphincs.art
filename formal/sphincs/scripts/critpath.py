#!/usr/bin/env python3
"""Critical path of the FORS import graph, from per-module times.

usage: critpath.py ROOT TIMES [--no-certs] [--top N] [--self]
TIMES: lines "seconds module" (or a lake build log with "Built M (1.2s)" lines).
--no-certs: the certificate modules FORS.Certificates.H* and .Bits100.* count 0 s.
"""
import os, re, sys

args = sys.argv[1:]
root, times_path = args[0], args[1]
no_certs = "--no-certs" in args
top = int(args[args.index("--top") + 1]) if "--top" in args else 30

times = {}
for line in open(times_path, encoding="utf-8"):
    m = re.search(r"Built (\S+) \(([\d.]+)(m?s)\)", line)
    if m:
        t = float(m.group(2)) / (1000 if m.group(3) == "ms" else 1)
        times[m.group(1)] = t
        continue
    p = line.split()
    if len(p) == 2:
        try:
            times[p[1]] = float(p[0])
        except ValueError:
            pass

imports = {}
for dp, _, fs in os.walk(os.path.join(root, "FORS")):
    for f in fs:
        if f.endswith(".lean"):
            path = os.path.join(dp, f)
            mod = os.path.relpath(path, root)[:-5].replace("/", ".")
            imports[mod] = [m.group(1) for m in re.finditer(r"^import\s+(\S+)\s*$", open(path, encoding="utf-8").read(), re.M)
                            if m.group(1).startswith("FORS")]
imports["FORS"] = [m.group(1) for m in re.finditer(r"^import\s+(\S+)", open(os.path.join(root, "FORS.lean")).read(), re.M)]


def is_cert(m):
    return re.match(r"FORS\.Certificates\.(H\d|Bits100\.)", m) is not None


def cost(m):
    if no_certs and is_cert(m):
        return 0.0
    return times.get(m, 0.0)


finish, pred = {}, {}
sys.setrecursionlimit(10000)


def f(m):
    if m in finish:
        return finish[m]
    best, bp = 0.0, None
    for d in imports.get(m, []):
        if d in imports and f(d) > best:
            best, bp = f(d), d
    finish[m] = best + cost(m)
    pred[m] = bp
    return finish[m]


for m in imports:
    f(m)
end = max(finish, key=finish.get)
path = []
m = end
while m:
    path.append(m)
    m = pred[m]
path.reverse()
total = sum(cost(m) for m in imports)
print(f"critical path {finish[end]:.1f} s, {len(path)} modules deep, ends at {end}; sum of module times {total:.0f} s")
for m in path:
    print(f"  {cost(m):6.1f}  {finish[m]:6.1f}  {m}")
print("heaviest modules on the path:")
for m in sorted(path, key=cost, reverse=True)[:top]:
    print(f"  {cost(m):6.1f}  {m}")
