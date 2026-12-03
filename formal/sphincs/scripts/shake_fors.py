#!/usr/bin/env python3
"""Minimize the `FORS.*` imports of the `FORS` modules, from what each module actually uses.

    python3 scripts/shake_fors.py --run [-n]        # build scripts/shake, dump, apply
    python3 scripts/shake_fors.py needs.jsonl [-n]  # apply a saved dump

The dump (`needs.jsonl`) comes from the shake of `scripts/shake/` (`shake_full --dump FILE FORS`,
which `--run` builds and runs; it reads the `.olean`s, so `lake build` first). For every module it
lists the imports and, for `FORS.*` modules, its declarations and the modules whose constants it
uses in types, definitions *and proofs* (an equation lemma `f.eq_1` counts for `f`).

Why not `lake exe shake` itself: Batteries' shake reads `ConstantInfo.value?`, which on Lean v4.31
is `none` for theorems, so it ignores every constant used only in a proof (it proposes removing
`FORS.SeedGame.Bound` from `FORS.SeedGame.Main`, whose only theorem is `seedSecure_250`). Even with
that fixed (`scripts/shake/ShakeFull.lean`), its per-file `remove`/`add`/`instead` suggestions do not
compose (applied together they break `FORS.Scheme.Domains`, `FORS.ScanSigner.Group`, ...), and
`--fix` also drops Mathlib/VCVio imports that `open`, notation and instances need.

What this script does, module by module in import order:
* the `FORS.*` imports become the smallest set whose closure, in the *new* graph, contains every
  `FORS.*` module whose constants the module uses (plus the manual keep/add imports below);
* the non-`FORS` import lines (Mathlib, VCVio, Batteries) stay as they are; a non-`FORS` module whose
  constants the module uses and that the new imports no longer reach gets an import line of its
  own (rather than a `FORS` import back);
* an `open N` of a namespace that only `FORS` modules declare (an unknown namespace is an error),
  and an `attribute [...] n` of a `FORS` declaration, keep reaching a module that declares it
  (`text_requirements`, read from the sources: neither leaves a trace in the terms);
* skipped files (`skip`) are not edited; whatever they use and got through one of their `FORS`
  imports, that import keeps reaching.
It is idempotent, and re-runnable on a changed tree (dump again first: `--run`).

The manual table, `scripts/shake_fors.json` (or `--config`), is for what constants do not show:
notation, `rfl` simp lemmas used by `simp`/`dsimp`, instances found only
during elaboration, tactics.

    {
      "skip": ["FORS", "FORS.Axioms", "FORS.Certificates.*", "FORS.Lifetimes", "FORS.Lifetimes100"],
      "keep": {"FORS.A": ["FORS.B"]},     # FORS.A imports FORS.B directly, always
      "add":  {"FORS.A": ["Mathlib.X"]}   # the same (for an import FORS.A does not have yet)
    }
"""

import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys

PREFIX = "FORS"
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.'«»]+)\s*$")


def is_fors(mod):
    return mod == PREFIX or mod.startswith(PREFIX + ".")


def path_of_module(mod, root):
    return os.path.join(root, *mod.split(".")) + ".lean"


KEYWORDS = {"in", "scoped", "hiding", "renaming", "open", "export"}


def strip_comments(text):
    """The text without `--` and (nested) `/- -/` comments, with the line breaks kept."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def scan_names(path):
    """What a file names without leaving a trace in its terms: the namespaces it declares, and its
    `open N` and `attribute [...] n` (as (kind, name, enclosing namespace, earlier opens))."""
    with open(path, encoding="utf-8") as f:
        lines = strip_comments(f.read()).split("\n")
    stack, declared, refs, opened = [], set(), [], []
    cur = lambda: ".".join(n for k, n in stack if k == "ns" and n)
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        m = re.match(r"^\s*namespace\s+(\S+)", line)
        if m:
            full = ".".join(x for x in (cur(), m.group(1)) if x)
            parts = full.split(".")
            declared.update(".".join(parts[:k]) for k in range(1, len(parts) + 1))
            stack.append(("ns", m.group(1)))
            continue
        if re.match(r"^\s*(noncomputable\s+)?section\b", line):
            stack.append(("sec", None))
            continue
        if re.match(r"^\s*end\b", line) and stack:
            stack.pop()
            continue
        m = (re.match(r"^(\s*)(open)\s+(.*)$", line)
             or re.match(r"^(\s*)(attribute)\s*\[[^\]]*\]\s*(.*)$", line))
        if not m:
            continue
        indent, kind, body = len(m.group(1)), m.group(2), m.group(3)
        # Continuation lines: more indented, identifiers only.
        while (not re.search(r"\bin\s*$", body) and i < len(lines)
               and re.match(r"^\s{%d,}[\w.'«»]+(\s+[\w.'«»]+)*\s*$" % (indent + 1), lines[i])):
            body += " " + lines[i]
            i += 1
        body = re.sub(r"\([^)]*\)", " ", body)
        body = re.split(r"\b(hiding|renaming)\b", body)[0]
        for name in re.findall(r"[\w.'«»]+", body):
            if name in KEYWORDS:
                continue
            refs.append((kind, name, cur(), list(opened)))
            if kind == "open":
                opened.append(name)
    return declared, refs


def text_requirements(root, mods, decls):
    """{module: [set of FORS modules, one of which the module must reach]}, for each `open N` of a
    namespace that FORS modules declare and each name `n` of an `attribute [...] n` that a FORS
    module declares: the declaring modules."""
    scans = {}
    for m in mods:
        p = path_of_module(m, root)
        if os.path.exists(p):
            scans[m] = scan_names(p)
    contrib = {}
    for m, (declared, _) in scans.items():
        for ns in declared:
            contrib.setdefault(ns, set()).add(m)
    declared_in = {}
    for m, names in decls.items():
        for n in names:
            declared_in.setdefault(n, set()).add(m)
    out = {}
    for m, (_, refs) in scans.items():
        for kind, name, ns, earlier in refs:
            if name.startswith("_root_."):
                cands = {name[len("_root_."):]}
            else:
                parts = ns.split(".") if ns else []
                cands = {".".join(parts[:k] + [name]) for k in range(len(parts) + 1)}
                for o in earlier:
                    for full in [c for c in contrib if c == o or c.endswith("." + o)]:
                        cands.add(full + "." + name)
            table = contrib if kind == "open" else declared_in
            who = set().union(*(table.get(c, set()) for c in cands))
            if who and m not in who:
                out.setdefault(m, []).append(who)
    return out


def run_dump(root):
    shake_dir = os.path.join(root, "scripts", "shake")
    subprocess.run(["lake", "build"], cwd=shake_dir, check=True, capture_output=True)
    exe = os.path.join(shake_dir, ".lake", "build", "bin", "shake_full")
    out = os.path.join(root, "needs.jsonl")
    subprocess.run(["lake", "env", exe, "--dump", out, PREFIX], cwd=root, check=True)
    return out


def load_dump(path):
    imports, needs, decls = {}, {}, {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.strip():
                d = json.loads(line)
                imports[d["module"]] = list(dict.fromkeys(d["imports"]))
                needs[d["module"]] = [m for m in d["needs"] if m != d["module"]]
                decls[d["module"]] = d.get("decls", [])
    return imports, needs, decls


def plan(imports, needs, cfg, opens=None):
    """{module: (FORS imports, new non-FORS imports)} for every module that is not skipped.
    `opens`: {module: [set of modules, one of which it must reach]} (`text_requirements`)."""
    opens = opens or {}
    skip_pats = cfg.get("skip", [])
    forced = {}
    for k in ("keep", "add"):
        for m, v in cfg.get(k, {}).items():
            forced.setdefault(m, []).extend(v)

    def skipped(m):
        return any(fnmatch.fnmatchcase(m, p) for p in skip_pats)

    # Topological order (imports first), and the old closures as bitsets over it.
    order, seen = [], set()
    for root in sorted(imports):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(imports[root]))]
        while stack:
            n, it = stack[-1]
            for d in it:
                if d not in seen and d in imports:
                    seen.add(d)
                    stack.append((d, iter(imports[d])))
                    break
            else:
                stack.pop()
                order.append(n)
    idx = {m: i for i, m in enumerate(order)}
    old = {}
    for m in order:
        c = 1 << idx[m]
        for d in imports[m]:
            c |= old.get(d, 0)
        old[m] = c

    def has(c, m):
        return (c >> idx[m]) & 1

    def size(m):
        return bin(old[m]).count("1")

    fors_mods = [m for m in order if is_fors(m)]
    req = {m: {y for y in needs.get(m, []) + forced.get(m, []) if y in idx} for m in fors_mods}

    # A skipped module keeps its imports: what it uses through one of its FORS imports (and through
    # none of its other imports), that import must keep reaching. Latest modules first, so that
    # requirements pushed onto skipped imports propagate further down.
    for m in reversed(fors_mods):
        if not skipped(m):
            continue
        for y in req[m]:
            if y in imports[m]:
                continue
            via = [x for x in imports[m] if x in idx and has(old[x], y)]
            if not via or any(not is_fors(x) for x in via):
                continue
            req[min(via, key=size)].add(y)
        for who in opens.get(m, []):
            if any(has(old[x], y) for x in imports[m] if x in idx and not is_fors(x) for y in who):
                continue
            if any(y in imports[m] for y in who):
                continue
            pairs = [(x, y) for x in imports[m] if is_fors(x) and x in idx for y in who
                     if y in idx and has(old[x], y)]
            if pairs:
                x, y = min(pairs, key=lambda p: (size(p[1]), size(p[0])))
                req[x].add(y)

    new, result = {}, {}
    for m in order:
        if not is_fors(m):
            new[m] = old[m]
            continue
        if skipped(m):
            c = 1 << idx[m]
            for d in imports[m]:
                c |= new.get(d, 0)
            new[m] = c
            continue
        frc = [y for y in forced.get(m, []) if y in idx]
        want = {y for y in req[m] if is_fors(y) and y != m}
        while True:
            # The smallest set: drop what another wanted module already reaches.
            fors_imps = sorted(y for y in want if y in frc or not any(
                z != y and has(new[z], y) for z in want))
            c = 1 << idx[m]
            for d in fors_imps + [y for y in imports[m] if not is_fors(y) and y in idx]:
                c |= new[d]
            # An `open`/`attribute` name that no module reached declares: the smallest
            # declaring module that the old imports reached.
            lost = [who for who in opens.get(m, []) if not any(y in idx and has(c, y) for y in who)]
            lost = [[y for y in who if y in idx and has(old[m], y) and y != m] for who in lost]
            lost = [who for who in lost if who]
            if not lost:
                break
            want.add(min(lost[0], key=size))
        missing = {y for y in req[m] if not is_fors(y) and not has(c, y)}
        added = sorted(y for y in missing if not any(z != y and has(old[z], y) for z in missing))
        for d in added:
            c |= old[d]
        new[m] = c
        result[m] = (fors_imps, added)
    return result


def rewrite(path, fors_imps, ext_add, dry_run):
    """Make the `FORS.*` imports of `path` exactly `fors_imps`, and add the imports `ext_add`."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    present = [m.group(1) for m in map(IMPORT_RE.match, lines) if m]
    remove = sorted(m for m in present if is_fors(m) and m not in fors_imps)
    add = [m for m in ext_add + fors_imps if m not in present]
    if not remove and not add:
        return None
    rm = set(remove)
    new = [l for l in lines if not (IMPORT_RE.match(l) and IMPORT_RE.match(l).group(1) in rm)]
    last = max((i for i, l in enumerate(new) if IMPORT_RE.match(l)), default=-1)
    new[last + 1:last + 1] = [f"import {a}" for a in add]
    if not dry_run:
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(new))
    return remove, add


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("dump", nargs="?", help="saved `shake_full --dump` output (else --run)")
    ap.add_argument("--run", action="store_true", help="build scripts/shake and write needs.jsonl first")
    ap.add_argument("--root", default=".", help="project root (default .)")
    ap.add_argument("--config", help="manual table (default scripts/shake_fors.json)")
    ap.add_argument("--dry-run", "-n", action="store_true")
    args = ap.parse_args()
    root = os.path.abspath(args.root)
    dump = run_dump(root) if args.run or not args.dump else args.dump

    cfg_path = args.config or os.path.join(root, "scripts", "shake_fors.json")
    cfg = {}
    if os.path.exists(cfg_path):
        with open(cfg_path, encoding="utf-8") as f:
            cfg = json.load(f)

    imports, needs, decls = load_dump(dump)
    opens = text_requirements(root, [m for m in imports if is_fors(m)], decls)
    changed = 0
    for mod, (fors_imps, ext_add) in sorted(plan(imports, needs, cfg, opens).items()):
        path = path_of_module(mod, root)
        if not os.path.exists(path):
            continue
        r = rewrite(path, fors_imps, ext_add, args.dry_run)
        if r:
            changed += 1
            print(f"{mod}: -{r[0]} +{r[1]}")
    print(f"{changed} file(s) {'would change' if args.dry_run else 'changed'}", file=sys.stderr)


if __name__ == "__main__":
    main()
