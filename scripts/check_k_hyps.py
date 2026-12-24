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
(`LABEL NAME  reason`, one per line), which the ADR must record. A K text for which no ℚ original is found
fails (`NO-ORIGINAL`), and so does one whose "original" is the K text itself (`SELF-ORIGINAL`: the same name and
binders); neither is ever passed silently (lead, 2026-12-24). Paths under `Risch/Algebraic/Generic/` (the generic
move) are read in their original form by every exclusion above.

**Implied facts** (lead, 2026-11-30, ADR 0058 part B review 2's M-1): a ℚ hypothesis `h : chk … = true`
whose check `chk` is a `def` in the ℚ sources carries the facts its body's top-level `&&` conjuncts
state. A conjunct `g …` (a function applied to arguments) counts as a fact the ℚ original uses when its
proof states it (`have … : g …`). For each such fact, the K text must mention `g` (as a word, anywhere
in its header; its `K` or `σ` version counts) or mention `chk` itself (or its `K`/`σ` version); otherwise the script reports
`IMPLIED | LABEL kname vs q: h : chk … = true implies g (the ℚ proof has `have … : g …`)`.
Allow entries use the name `implied:g`. (`checkSuppP` begins with `superM1 C &&`, and `ordRed_sound`'s
proof derives `have h : superM1 C = true` from it; part B v2's `ordRedK_sound` took `SuppFacts`, which
has no such field, and was short of the hypothesis.)

The ℚ original is looked up by the label's backticked names, then by the K name without a trailing
`K` or `σ`, then by the K name with a `K` dropped at the end of each `_`-separated segment
(`ordRedK_sound` → `ordRed_sound`, `precPK_supportNK` → `precP_supportN`).

**ADR 0060's labels** (`M3-…`; lead, 2026-12-02): their originals are milestone 2's and G5/K's statements,
so for them `Risch/AlgC/M2/` and `Risch/*/K/` are read as sources too, and `Risch/AlgC/M3/` (where the K1
texts are built) is not.

**Elaborated signatures** (`--elab`; ADR 0060 §11i, lead, 2026-12-05, for sign-off): the binder lists above
are read from the source text, so a binder the original receives through `include` or a section `variable`
(§11i: `hR : R.Realizes σ₀`), or an instance binder an `omit … in` removes (`exists_theta_eq3`'s
`[IsAlgClosed Ck]`), is not seen. With `--elab`, each pair whose K text is **built** (a declaration of that name
under `Risch/`, in `Risch/AlgC/M3/` for `M3-` labels) is also compared through Lean: a generated file
(`import Risch` and a `#binders` command that runs `forallTelescope` on each constant's type) is elaborated with
`lake env lean` in `--root`, and the script reports
* `ELAB-MISSING | LABEL kname vs q: NAME` for an explicit binder of the original's elaborated type whose name
  is not an explicit binder name of the K text's (allow entries: the same `LABEL NAME` as above);
* `ELAB-INST | LABEL kname vs q: HEAD` for an instance binder class (`HEAD`, e.g. `IsAlgClosed`,
  `Fact Irreducible`) of the original's that the K text's elaborated type lacks (allow entries:
  `LABEL inst:HEAD`).
Implicit binders are not compared (K texts legitimately replace `{p}` by `{σ₀}`, `{R}`). Pairs whose K text is
not built are listed as `elab-unbuilt`; constants Lean cannot resolve as `elab-unresolved` (both reported, not
failures).

Exit 0 if nothing is reported (every pair checked has no unexplained missing binder), 1 otherwise.
Negative control: scripts/test_check_k_hyps.py.
"""
import argparse
import re
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)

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
    """(label, ℚ name or None, K declaration name, K binders, K header) for each labelled declaration."""
    res = []
    for m in re.finditer(r"/-- \*\*([A-Z][^*()\n]*?)(?: \(([^*]*?)\))?[.*]", adr):
        label, paren = re.sub(r"\s+", "-", m.group(1).strip()), m.group(2) or ''
        q = re.search(r"`([\w'.₀-₉]+)`", paren)
        d = DECL.search(adr, m.end())
        if not d or adr[m.end():d.start()].count('/--') > 0:
            continue
        hdr_end = adr.find(':=', d.end())
        res.append((label, q.group(1) if q else None, d.group(1), binders(adr, d.end()),
                    adr[d.start():hdr_end if hdr_end >= 0 else len(adr)]))
    return res


def decl_end(text, start):
    """End of the declaration starting at `start`: the next top-level declaration or section line."""
    m = re.compile(r"^(?:@\[|/--|/-!|theorem |lemma |def |abbrev |noncomputable |private |protected |instance |structure |"
                   r"inductive |end |section |namespace |open |variable |set_option |#)", re.M).search(text, start + 1)
    return m.start() if m else len(text)


def q_body(root, name, wide_src=False):
    """The text of `name`'s declaration (header and proof or body) in the ℚ sources, else None."""
    rel, _, text, start = q_find(root, name, wide_src)
    return None if rel is None else text[start:decl_end(text, start)]


def conjunct_heads(body):
    """Heads of the top-level `&&` conjuncts of a `def`'s body (after `:=`): `superM1 C && …` gives
    `superM1`. Conjuncts that are not applications of a name (comparisons, `.all`, `==`) are skipped."""
    i = body.find(':=')
    if i < 0:
        return []
    rhs = body[i + 2:]
    parts, d, cur = [], 0, ''
    k = 0
    while k < len(rhs):
        ch = rhs[k]
        if ch in OPEN:
            d += 1
        elif ch in OPEN.values():
            d -= 1
        if d == 0 and rhs.startswith('&&', k):
            parts.append(cur); cur = ''; k += 2; continue
        cur += ch; k += 1
    parts.append(cur)
    heads = []
    for part in parts:
        m = re.match(r"\s*(?:let [^\n]*\n\s*)*([A-Za-z_][\w'.]*)\s+[\w(]", part)
        if m and m.group(1) not in ('fun', 'if', 'match', 'let', 'decide', 'not'):
            heads.append(m.group(1))
    return heads


# ADR 0060's K1 texts (labels `M3-…`) restate milestone 2's and G5/K's statements, so for those labels
# `Risch/AlgC/M2/` and `Risch/*/K/` are originals; `Risch/AlgC/M3/` (where they are built) is not (lead,
# 2026-12-02, signed off: "check_k_hyps reading milestone 2's and G5/K's sources as originals for ADR
# 0060's labels").
EXCL = r'^Risch/[^/]+/K/|^Risch/K0/|^Risch/GC/Generic\.lean$|^Risch/AlgC/M2/'
EXCL_M3 = r'^Risch/K0/|^Risch/GC/Generic\.lean$|^Risch/AlgC/M3/'
# The generic move (lead, 2026-12-24): declarations moved with their names unchanged from `Risch/<path>` to
# `Risch/Algebraic/Generic/<path>`; the patterns above apply to both forms.
GENERIC = 'Risch/Algebraic/Generic/'


def excl_path(rel):
    """`rel` as the patterns read it: a generic-move path in its original form."""
    return 'Risch/' + rel[len(GENERIC):] if rel.startswith(GENERIC) else rel


def wide(label):
    return label.startswith('M3-')


def q_find(root, name, wide_src=False):
    short = name.split('.')[-1]
    alts = '|'.join(re.escape(x) for x in dict.fromkeys([name, short]))
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev)\s+(?:"
                     + alts + r")(?=[\s(\[{:])", re.M)
    for f in sorted(Path(root, 'Risch').rglob('*.lean')):
        rel = str(f.relative_to(root))
        if re.search(EXCL_M3 if wide_src else EXCL, excl_path(rel)):
            continue
        s = f.read_text()
        m = pat.search(s)
        if m:
            return rel, binders(s, m.end()), s, m.start()
    return None, None, None, None


def q_source(root, name, wide_src=False):
    rel, b, _, _ = q_find(root, name, wide_src)
    return rel, b


def implied_missing(root, qbody, qb, kheader, kb, label, allow):
    """(binder, check, fact) for each fact a ℚ check hypothesis carries, which the ℚ proof uses
    (`have … : fact …`) and the K text neither mentions nor carries through the same check."""
    out = []
    kmention = set(re.findall(r"[\w'.]+", kheader))
    kmention |= {x.split('.')[-1] for x in kmention}
    for nm, t, br in qb:
        m = re.match(r"([A-Za-z_][\w'.]*)\s.*=\s*true$", t)
        if not m or nm == '_inst':
            continue
        chk = m.group(1)
        if any(chk.split('.')[-1] + suf in kmention for suf in ('', 'K', 'σ')):
            continue
        cbody = q_body(root, chk, wide(label))
        if cbody is None or not re.match(r"(?:@\[[^\]]*\]\s*)?(?:noncomputable )?def ", cbody.lstrip()):
            continue
        for g in conjunct_heads(cbody):
            short = g.split('.')[-1]
            if not re.search(r"\bhave\b[^:\n]*:\s*" + re.escape(short) + r"\b", qbody):
                continue
            if any(short + suf in kmention for suf in ('', 'K', 'σ')) or (label, 'implied:' + short) in allow:
                continue
            out.append((nm, chk, short))
    return out


def qualify(text, pos, name):
    """`name`'s fully qualified name at `pos` in `text` (the enclosing `namespace` blocks)."""
    stack = []
    for line in text[:pos].splitlines():
        m = re.match(r"(namespace|section|end)\b\s*([\w'.₀-₉]*)", line)
        if not m:
            continue
        kind, arg = m.group(1), m.group(2)
        if kind == 'namespace':
            stack.append(('ns', arg))
        elif kind == 'section':
            stack.append(('sec', arg))
        elif stack:
            stack.pop()
    ns = '.'.join(a for k, a in stack if k == 'ns')
    return (ns + '.' if ns else '') + name


def k_find(root, name, label):
    """Fully qualified names of the built declarations named `name` (K texts of `M3-` labels in
    `Risch/AlgC/M3/`; others anywhere under `Risch/`)."""
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev)\s+"
                     + re.escape(name) + r"(?=[\s(\[{:])", re.M)
    base = Path(root, 'Risch', 'AlgC', 'M3') if wide(label) else Path(root, 'Risch')
    out = []
    for f in sorted(base.rglob('*.lean')):
        s = f.read_text()
        for m in pat.finditer(s):
            out.append(qualify(s, m.start(), name))
    return out


ELAB_CMD = r"""open Lean Meta Elab Command in
elab "#binders " tag:str id:ident : command => do
  let some n := (← getEnv).find? id.getId |>.map (fun _ => id.getId) | logInfo m!"U|{tag.getString}"
  let ci ← getConstInfo n
  liftTermElabM do
    forallTelescope ci.type fun xs _ => do
      for x in xs do
        let d ← x.fvarId!.getDecl
        let ty ← instantiateMVars d.type
        let h := ty.getAppFn.constName?.getD Name.anonymous
        let h2 := if h == ``Fact then (ty.getArg! 0).getAppFn.constName?.getD Name.anonymous else Name.anonymous
        let bi := match d.binderInfo with
          | .default => "e" | .implicit => "i" | .strictImplicit => "i" | .instImplicit => "c"
        logInfo m!"B|{tag.getString}|{bi}|{d.userName}|{h}|{h2}"
"""


def elab_binders(root, consts):
    """{tag: [(binderInfo, name, head)]} for each (tag, constant), by elaborating a generated file with
    `lake env lean` in `root`; tags Lean cannot resolve map to None."""
    lines = ['import Risch', ELAB_CMD]
    for tag, c in consts:
        lines.append(f'#binders "{tag}" {c}')
    with tempfile.TemporaryDirectory(dir=Path.home() / 'scratch') as d:
        f = Path(d, 'Binders.lean')
        f.write_text('\n'.join(lines) + '\n')
        r = proclimit.run_lean(['lake', 'env', 'lean', str(f)], cwd=root)
    out = {tag: [] for tag, _ in consts}
    for line in (r.stdout + r.stderr).splitlines():
        m = re.search(r"\b([BU])\|(.*)$", line)
        if not m:
            if 'unknown' in line.lower() and 'error' in line.lower():
                pass
            continue
        parts = m.group(2).split('|')
        if m.group(1) == 'U':
            out[parts[0]] = None
        elif out.get(parts[0]) is not None:
            tag, bi, nm, h, h2 = parts
            head = h.split('.')[-1] + ((' ' + h2.split('.')[-1]) if h2 and h2 != '[anonymous]' else '')
            out[tag].append((bi, nm, head))
    for tag in out:
        if out[tag] == [] and not any(f'|{tag}|' in l or l.endswith(f'U|{tag}') for l in (r.stdout + r.stderr).splitlines()):
            out[tag] = None
    return out


def elab_compare(qb, kb, label, allow):
    """(missing explicit names, missing instance heads) of the original's elaborated binders."""
    knames = {nm for bi, nm, _ in kb if bi == 'e'}
    kheads = {h for bi, _, h in kb if bi == 'c'}
    names = [nm for bi, nm, _ in qb if bi == 'e' and '✝' not in nm and nm not in knames
             and (label, nm) not in allow]
    heads = sorted({h for bi, _, h in qb if bi == 'c' and h not in kheads and (label, 'inst:' + h) not in allow})
    return list(dict.fromkeys(names)), heads


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('adr')
    ap.add_argument('--root', default='.')
    ap.add_argument('--allow', default=None)
    ap.add_argument('--elab', action='store_true')
    a = ap.parse_args(argv)
    allow = set()
    if a.allow:
        for line in Path(a.allow).read_text().splitlines():
            p = line.split()
            if len(p) >= 2 and not line.startswith('#'):
                allow.add((p[0], p[1]))
    adr = Path(a.adr).read_text()
    bad = 0
    pairs = []
    for label, q, kname, kb, kheader in k_texts(adr):
        cands = ([q] if q else []) + [kname[:-1]] if kname.endswith(('K', 'σ')) else ([q] if q else [])
        if not q and not kname.endswith(('K', 'σ')):
            cands.append(kname)
        seg = re.sub(r"K(?=_|$)", "", kname)
        if seg != kname and seg not in cands:
            cands.append(seg)
        rel = qb = None
        for c in cands:
            rel, qb = q_source(a.root, c, wide(label))
            if qb is not None:
                q = c
                break
        if qb is None:
            # safeguard (lead, 2026-12-24): no original found is a failure, never a silent pass
            bad += 1
            print(f"NO-ORIGINAL | {label} {kname}: no ℚ original found (tried {', '.join(cands) or 'nothing'})")
            continue
        norm = lambda bs: [(nm, ' '.join(t.split())) for nm, t, *_ in bs]
        if q.split('.')[-1] == kname.split('.')[-1] and norm(qb) == norm(kb):
            # safeguard (lead, 2026-12-24): the "original" found is the K text itself (e.g. a copy outside the
            # excluded folders), so nothing would be compared
            bad += 1
            print(f"SELF-ORIGINAL | {label} {kname}: the ℚ original found ({rel}) is the K text itself")
            continue
        knames = {nm for nm, _, _ in kb}
        missing = [(nm, t) for nm, t, br in qb
                   if nm != '_inst' and nm not in knames and (label, nm) not in allow]
        if missing:
            bad += 1
            print(f"MISSING | {label} {kname} vs {q} ({rel}):")
            for nm, t in missing:
                print(f"    {nm} : {t}")
        pairs.append((label, q, kname))
        imp = implied_missing(a.root, q_body(a.root, q, wide(label)), qb, kheader, kb, label, allow)
        if imp:
            bad += 1
            for nm, chk, g in imp:
                print(f"IMPLIED | {label} {kname} vs {q} ({rel}): {nm} : {chk} … = true implies {g} "
                      f"(the ℚ proof has `have … : {g} …`); the K text mentions neither {g} nor {chk}")
    if a.elab:
        consts, todo, unbuilt = [], [], []
        for i, (label, q, kname) in enumerate(pairs):
            rel, _, text, start = q_find(a.root, q, wide(label))
            ks = k_find(a.root, kname, label)
            qq = qualify(text, start, q.split('.')[-1])
            if len(ks) > 1:  # several built declarations of that name: the one in the original's namespace
                same = [k for k in ks if k.rsplit('.', 1)[0] == qq.rsplit('.', 1)[0]]
                ks = same if len(same) == 1 else ks
            if len(ks) != 1:
                unbuilt.append(f"{label} {kname}" + (f" (ambiguous: {', '.join(ks)})" if ks else ""))
                continue
            consts += [(f"q{i}", qq), (f"k{i}", ks[0])]
            todo.append((i, label, q, kname, qq, ks[0]))
        res = elab_binders(a.root, consts) if consts else {}
        for i, label, q, kname, qq, kk in todo:
            qb, kb = res.get(f"q{i}"), res.get(f"k{i}")
            if qb is None or kb is None:
                print(f"elab-unresolved | {label} {kname}: {qq if qb is None else kk}")
                continue
            names, heads = elab_compare(qb, kb, label, allow)
            if names or heads:
                bad += 1
            for nm in names:
                print(f"ELAB-MISSING | {label} {kname} vs {q} ({qq}): {nm}")
            for h in heads:
                print(f"ELAB-INST | {label} {kname} vs {q} ({qq}): {h}")
        for u in unbuilt:
            print(f"elab-unbuilt | {u}")
        print(f"elab: {len(todo)} built pair(s) compared, {len(unbuilt)} unbuilt")
    print(f"{bad} K text(s) with ℚ binders or implied facts absent from the K text or without a ℚ original")
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
