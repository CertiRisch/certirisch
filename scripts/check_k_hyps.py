#!/usr/bin/env python3
r"""Every hypothesis of a signed K statement's ℚ original appears in the K text (CLAUDE.md pre-sign-off
checklist item 15; lead, 2026-11-29, after ADR 0057's K0-H15 dropped `main`'s `hpn` and was false).

    python3 scripts/check_k_hyps.py ADR.md [--root DIR] [--allow FILE]

For each Lean declaration in ADR.md's code blocks whose docstring starts with a bold label `**<label> (… \`name\` …)`
(any signed label: `K0-…`, `M2-…`, `M1-S12ᵇK`, `Bridge B1`; whitespace in a label reads as `-`; widened from `K0-`
only on the lead's sign-off, 2026-11-29),
the script finds `name`'s declaration (else the K name's, without a trailing `K` or `σ`) in the repository's ℚ sources (`Risch/`, outside `Risch/*/K/`,
`Risch/K0/`, `Risch/GC/Generic.lean`, and `Risch/AlgC/M2/`, where ADR 0058's K texts are built: a new
text must not be compared with its own built copy), and compares the binders: every binder of the ℚ original whose
name is not a binder name of the K text is reported, with its type. Renamed binders are reported too:
the report is for review, and a binder that is deliberately absent goes in the allow file
(`LABEL NAME  reason`, one per line), which the ADR must record. Declarations whose label names no
ℚ declaration in backticks are listed as unchecked.

Exit 0 if nothing is reported (every pair checked has no unexplained missing binder), 1 otherwise.
Negative control: scripts/test_check_k_hyps.py.
"""
import argparse
import re
import sys
from pathlib import Path

OPEN = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev)\s+([\w'.₀-₉′]+)",
                  re.M)


def binders(text, start):
    """Binders of the declaration header starting at `start` (just after its name), up to the
    top-level `:` (or `:=`). Returns [(name, type, bracket)]."""
    out = []
    i = start
    n = len(text)
    while i < n:
        c = text[i]
        if c in OPEN:
            close = OPEN[c]
            depth = 0
            j = i
            while j < n:
                if text[j] in OPEN:
                    depth += 1
                elif text[j] in OPEN.values():
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = text[i + 1:j]
            # split names : type at the first top-level ':'
            d = 0
            k = None
            for m, ch in enumerate(inner):
                if ch in OPEN:
                    d += 1
                elif ch in OPEN.values():
                    d -= 1
                elif ch == ':' and d == 0 and not inner[m + 1:m + 2] == '=':
                    k = m
                    break
            if k is not None:
                names = inner[:k].split()
                typ = ' '.join(inner[k + 1:].split())
                for nm in names:
                    out.append((nm, typ, c))
            else:
                out.append(('_inst', ' '.join(inner.split()), c))
            i = j + 1
        elif c == ':':
            break
        else:
            i += 1
    return out


def k_texts(adr):
    """(label, ℚ name or None, K declaration name, K binders) for each labelled declaration."""
    res = []
    for m in re.finditer(r"/-- \*\*([A-Z][^*()\n]*?)(?: \(([^*]*?)\))?[.*]", adr):
        label, paren = re.sub(r"\s+", "-", m.group(1).strip()), m.group(2) or ''
        q = re.search(r"`([\w'.₀-₉]+)`", paren)
        d = DECL.search(adr, m.end())
        if not d or adr[m.end():d.start()].count('/--') > 0:
            continue
        res.append((label, q.group(1) if q else None, d.group(1), binders(adr, d.end())))
    return res


def q_source(root, name):
    short = name.split('.')[-1]
    alts = '|'.join(re.escape(x) for x in dict.fromkeys([name, short]))
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev)\s+(?:"
                     + alts + r")(?=[\s(\[{:])", re.M)
    for f in sorted(Path(root, 'Risch').rglob('*.lean')):
        rel = str(f.relative_to(root))
        if re.search(r'^Risch/[^/]+/K/|^Risch/K0/|^Risch/GC/Generic\.lean$|^Risch/AlgC/M2/', rel):
            continue
        s = f.read_text()
        m = pat.search(s)
        if m:
            return rel, binders(s, m.end())
    return None, None


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('adr')
    ap.add_argument('--root', default='.')
    ap.add_argument('--allow', default=None)
    a = ap.parse_args(argv)
    allow = set()
    if a.allow:
        for line in Path(a.allow).read_text().splitlines():
            p = line.split()
            if len(p) >= 2 and not line.startswith('#'):
                allow.add((p[0], p[1]))
    adr = Path(a.adr).read_text()
    bad = 0
    unchecked = []
    for label, q, kname, kb in k_texts(adr):
        cands = ([q] if q else []) + [kname[:-1]] if kname.endswith(('K', 'σ')) else ([q] if q else [])
        if not q and not kname.endswith(('K', 'σ')):
            cands.append(kname)
        rel = qb = None
        for c in cands:
            rel, qb = q_source(a.root, c)
            if qb is not None:
                q = c
                break
        if qb is None:
            unchecked.append(f"{label} {kname}: no ℚ original found (tried {', '.join(cands) or 'nothing'})")
            continue
        knames = {nm for nm, _, _ in kb}
        missing = [(nm, t) for nm, t, br in qb
                   if nm != '_inst' and nm not in knames and (label, nm) not in allow]
        if missing:
            bad += 1
            print(f"MISSING | {label} {kname} vs {q} ({rel}):")
            for nm, t in missing:
                print(f"    {nm} : {t}")
    for u in unchecked:
        print(f"unchecked | {u}")
    print(f"{bad} K text(s) with ℚ binders absent from the K text; {len(unchecked)} unchecked")
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
