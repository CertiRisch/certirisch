#!/usr/bin/env python3
"""ADR 0065 §28.49 (field-generic class C, route R; the lead's condition 5 at the stage 1 sign-off, 2026-12-21).

No module under Risch/GK/ may import, directly or transitively, the class C run's file or anything above it:
Risch.GC.C6c7.Run, Risch.GC.C6c7.Core, Risch.GC.C6c7.InSC, or any Risch.C7a.* module. Why: at the switch,
Risch/GC/C6c7/Run.lean will import the generic run (Risch.GK.*), so such an import would be a module cycle.

Run: python3 scripts/check_gk_imports.py [--root DIR]
Exit 0: no forbidden import; 1: a forbidden import (each printed with its import chain); 2: usage or read error.
Self-test: scripts/test_check_gk_imports.py.
"""
import argparse, os, re, sys

FORBIDDEN_EXACT = {"Risch.GC.C6c7.Run", "Risch.GC.C6c7.Core", "Risch.GC.C6c7.InSC"}
FORBIDDEN_PREFIX = ("Risch.C7a.",)
IMPORT = re.compile(r"^\s*import\s+(\S+)")


def forbidden(mod):
    return mod in FORBIDDEN_EXACT or mod.startswith(FORBIDDEN_PREFIX) or mod == "Risch.C7a"


def imports_of(root, mod, cache):
    if mod in cache:
        return cache[mod]
    path = os.path.join(root, *mod.split(".")) + ".lean"
    out = []
    if os.path.isfile(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = IMPORT.match(line)
                if m:
                    out.append(m.group(1))
                elif line.strip() and not line.lstrip().startswith(("--", "/-", "prelude")):
                    # imports come first in a Lean file; stop at the first other non-blank line
                    if not line.lstrip().startswith("import"):
                        break
    cache[mod] = out
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    a = ap.parse_args()
    gk = os.path.join(a.root, "Risch", "GK")
    if not os.path.isdir(gk):
        print("check_gk_imports: no Risch/GK directory: nothing to check")
        return 0
    starts = []
    for dp, _, fs in os.walk(gk):
        for fn in fs:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dp, fn), a.root)[:-5]
                starts.append(rel.replace(os.sep, "."))
    cache, bad = {}, []
    for s in sorted(starts):
        seen, stack = {s: None}, [s]
        while stack:
            m = stack.pop()
            for i in imports_of(a.root, m, cache):
                if i in seen:
                    continue
                seen[i] = m
                if forbidden(i):
                    chain, c = [i], m
                    while c is not None:
                        chain.append(c)
                        c = seen[c]
                    bad.append(" <- ".join(chain))
                elif i.startswith("Risch."):
                    stack.append(i)
    for b in bad:
        print("FORBIDDEN:", b)
    print(f"check_gk_imports: {len(starts)} Risch/GK modules, {len(bad)} forbidden import chain(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
