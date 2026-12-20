"""Check that every lemma-map row marked `proved` names real, audited declarations.

Run: python3 scripts/check_lemma_map.py [--map PATH] [--audit FILE] [--no-external]
     python3 scripts/check_lemma_map.py --text-only [--map PATH]

A row of `notes/lemma-map.md` whose status cell starts with `` `proved` `` passes when:

1. its Lean-name cell names at least one `Risch.` declaration;
2. every backticked name in that cell exists:
   - a qualified `Risch.…` name must appear in the axiom audit (so it is defined in a
     `Risch.*` module imported by `Risch.lean`) with only the allowed axioms
     (`propext`, `Classical.choice`, `Quot.sound`);
   - a relative name (`.of_dvd`, `toRatFunc_zero`) must resolve, against the namespaces of the
     `Risch.` names before it in the same cell, to an audited declaration with allowed axioms;
   - any other dotted or underscored name (a Mathlib or CompPoly name, or a relative name that
     does not resolve in the audit) must pass `#check` in a generated file importing `Risch`
     (skipped with `--no-external`).

Backticked text that is not a name (not Lean identifier syntax, or a plain word with neither
`.` nor `_`, such as `K` or `todo`) is ignored. Names are Lean's full identifier syntax, here and in
the statements files (scripts/lean_ident.py: `?`, `!`, primes, subscripts, Greek and letterlike
symbols, `«…»`; lead, 2026-11-22, after ADR 0053's cited `inTanClass?_iff` and `ratOf?_spec` were
cut at the `?`), compared as Lean prints them (`«foo»` is `foo`). Planned names in a `proved`
row must not be backticked as names; write them in prose or mark the row otherwise.

Further checks (added for the v0.5 review):

3. **Headlines.** Every headline theorem must be named by some `proved` row: `risch_sound`,
   `risch_correct_logTower`, `risch_ne_unknown_of_logTower`, `risch_correct` (the Phase 3
   exit headline), and every `theorem` (not `lemma`)
   declared in `Risch/Examples/*.lean` (found by parsing those files, namespaces included).
   A missing headline is an error.
3b. **Signed-off statements.** Every `theorem` of a signed-off statements file
   (`Test/*Statements*.lean`, e.g. `Test/P11bStatements.lean`, `Test/Adr69StatementsB.lean`) cites,
   in its proof, exactly one repository lemma of the same name as `_root_.Risch.…`, and some
   `proved` row names that lemma.
   Statements with no repository lemma (a helper, a body equation proved by `rfl`) are listed with
   their reason in `STATEMENT_EXEMPT`; a stale exemption is an error.
4. **Superseded rows.** A row whose status starts with `` `superseded` `` must name what replaced
   it: an ID of a `proved` row of the map (written `→ ID`), or a `Risch.` declaration in the
   audit. Otherwise it is an error.
6. **Unique IDs.** Every table row's ID (its first cell, stripped) occurs once in the map,
   whatever its status. A repeated ID is an error naming every line it is on (lead, 2026-11-15:
   sessions merging at once took the same next ID; `→ ID` references and the map's citations
   need each ID to name one row).
7. **Tables only; IDs in the scheme** (lead, 2026-11-16; notes/lemma-map-README.md rules 6-7).
   The map holds only headings (`#` lines), table lines (`|`) and blank lines; any other line
   is an error (prose goes to notes/lemma-map-README.md: the map is merged with git's `union`
   driver, which could keep two versions of a prose line unnoticed), and so is a repeated
   heading. Every row ID is either ADR-scoped, `RISCH-<ADR>-<k>` with `<ADR>` four digits naming
   an existing `<decisions-dir>/<ADR>-*.md` (file names only are read) or a number reserved in
   `<decisions-dir>/RESERVED.md` (the first column of its table: `NNNN` or a range `NNNN–NNNN`;
   lead, 2026-11-16), and `<k>` a positive
   integer without leading zeros, or a legacy ID: `RISCH-<n>` with `n <= LEGACY_MAX`, or one of
   the other legacy prefixes (`INF-`, `DA-`, `MON-`, `TOW-`, `LIO-`, `RAT-`, `CERT-`, `EX-`).
   Anything else is an error (a new plain `RISCH-n`, a missing ADR, `RISCH-30-1`,
   `RISCH-0030-01`, `RISCH-0030-0`). `--decisions-dir DIR` replaces notes/decisions (self-test).
5. **Stale `todo` rows.** A `todo` row whose backticked `Risch.` name now exists in the audit, or
   whose final name component is the final component of an audited declaration, gets a
   **warning** (not an error): the row may be done or superseded.

**`--text-only`** (pre-flight tier 0, `scripts/ci_local/preflight.sh`; needs no build): only the
checks that need no audit, read from the text of the map, the statements files and `Examples/`:
check 3 (headlines named by a `proved` row), check 3b (every signed-off statement's lemma named by
a `proved` row), check 4 (a superseded row names a `proved` row's ID, or some `Risch.` name) and
check 6 (unique IDs) and check 7 (tables only; IDs in the scheme), and check 1t: the final component
of every backticked `Risch.` name in a `proved` row must occur in the code under Risch/ (`.lean`
files, comments and docstrings stripped; `--source-dir DIR` replaces Risch/ for the self-test). It
is a necessary condition for check 1 that needs no build (signed off by the lead, 2026-12-10;
the gate of 81f886b3 failed on six names its branch had deleted, which the old text-only check
passed). **Only the last name component is checked**: `Risch.A.foo` passes if `foo` occurs anywhere
in the code, whatever its namespace. So it does not catch a name renamed or deleted while its final
component is still used elsewhere in the code. The full check (check 1, run by the gate) still
covers the rest: the whole name, its namespace and its axioms. Otherwise a relative name covers
every name it could resolve to against the row's preceding `Risch.` names: checks 1, 2 and 5 (full
existence, axioms, external names, relative names, stale `todo` rows) are skipped, so a map passing `--text-only` can still fail the full check,
which the gate runs.

`--audit FILE` reads saved output of `lake env lean Test/Axioms.lean` (the format
`scripts/check_axioms.sh` parses); without it the script runs that file. `--examples-dir DIR`
and `--headline NAME` (repeatable; replaces the default list) exist for the self-test. The
self-test is
`scripts/test_check_lemma_map.py`.
"""

import argparse
import os
import re
import sys
import tempfile
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import proclimit  # noqa: E402  (Lean's memory cap, CLAUDE.md rule 18)
import lean_ident  # noqa: E402  (Lean's identifier syntax)

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAME_RE = re.compile(r"^\.?" + lean_ident.NAME + r"$")


def load_audit(path):
    if path is None:
        r = proclimit.run_lean(["lake", "env", "lean", "Test/Axioms.lean"], cwd=ROOT)
        if r.returncode != 0:
            sys.exit("error: Test/Axioms.lean failed:\n" + r.stdout + r.stderr)
        text = r.stdout
    else:
        text = Path(path).read_text(encoding="utf-8")
    decls = {}
    for line in text.splitlines():
        m = re.match(r"^'(.*)' depends on axioms: \[(.*)\]$", line.strip())
        if m:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            decls[m.group(1)] = axs
    if not decls:
        sys.exit("error: no declarations in the axiom audit output")
    return decls


def strip_lean_comments(text):
    """`text` with Lean comments removed: `--` to end of line, and `/- … -/` blocks (docstrings
    included), which nest. String literals are not parsed: a `--` or `/-` inside one also starts a
    comment, which can only remove text, so a name is never found that is not in the code."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            out.append(" ")
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


SOURCE_TOKEN_RE = re.compile(rf"«[^»]+»|[{lean_ident.REST}]+")  # Lean's atoms, and digit runs


def source_tokens(source_dir):
    """Every identifier atom (`«…»` escapes removed) in the code, comments stripped, of the `.lean`
    files under `source_dir`."""
    toks = set()
    for f in sorted(Path(source_dir).rglob("*.lean")):
        for t in SOURCE_TOKEN_RE.findall(strip_lean_comments(f.read_text(encoding="utf-8"))):
            toks.add(t[1:-1] if t.startswith("«") else t)
    return toks


def is_name(tok):
    return bool(NAME_RE.match(tok)) and ("." in tok or "_" in tok)


def namespaces(qualified):
    parts = lean_ident.components(qualified)
    return [lean_ident.join(parts[:i]) for i in range(len(parts) - 1, 0, -1)]


def canon_tok(tok):
    """A backticked name as Lean prints it (a relative name keeps its leading `.`)."""
    return ("." if tok.startswith(".") else "") + lean_ident.canon(tok.lstrip("."))


# check 7: the highest plain RISCH-n on main when ADR-scoped IDs started (lead, 2026-11-16)
LEGACY_MAX = 184
LEGACY_PREFIX = re.compile(r"^(?:INF|DA|MON|TOW|LIO|RAT|CERT|EX)-[0-9A-Za-z]+$")
LEGACY_RISCH = re.compile(r"^RISCH-([1-9][0-9]*)$")
ADR_ID = re.compile(r"^RISCH-([0-9]{4})-([1-9][0-9]*)$")
MAP_LINE = re.compile(r"^(?:$|\||#{1,6} \S)")
README = "notes/lemma-map-README.md"  # named in messages only (the map's prose and rules)
ADR_GLOB = "[0-9][0-9][0-9][0-9]-*.md"  # ADR file names only are read, never their contents
RESERVED = "RESERVED.md"  # its table's first column only: the reserved numbers
RESERVED_CELL = re.compile(r"^([0-9]{4})(?:\s*[–-]\s*([0-9]{4}))?$")


def reserved_adrs(decisions):
    """The ADR numbers reserved in `<decisions>/RESERVED.md`: each table row's first cell, a
    number `NNNN` or a range `NNNN–NNNN` (other cells, e.g. a topic naming another ADR, never count)."""
    p = Path(decisions) / RESERVED
    out = set()
    if not p.exists():
        return out
    for line in p.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|"):
            continue
        m = RESERVED_CELL.match(line.strip().strip("|").split("|")[0].strip())
        if m:
            lo = int(m.group(1))
            hi = int(m.group(2)) if m.group(2) else lo
            out |= {f"{n:04d}" for n in range(lo, hi + 1)}
    return out


def check_shape(map_path, decisions):
    """Check 7: (errors) for non-table content, repeated headings and IDs outside the scheme."""
    errors, headings = [], {}
    for i, line in enumerate(Path(map_path).read_text(encoding="utf-8").splitlines(), 1):
        if not MAP_LINE.match(line):
            errors.append(f"line {i}: not a heading, table line or blank line (prose belongs in "
                          f"{README}): {line[:70]!r}")
        elif line.startswith("#"):
            headings.setdefault(line, []).append(i)
    for h, lns in headings.items():
        if len(lns) > 1:
            errors.append(f"heading {h!r} repeated on lines {', '.join(map(str, lns))}")
    adrs = {p.name[:4] for p in Path(decisions).glob(ADR_GLOB)} | reserved_adrs(decisions)
    for ln, rid, _cell, _status in all_rows(map_path):
        m = ADR_ID.match(rid)
        if m:
            if m.group(1) not in adrs:
                errors.append(f"line {ln} ({rid}): ADR {m.group(1)} has no file in {decisions} "
                              f"and is not reserved in its {RESERVED}")
            continue
        m = LEGACY_RISCH.match(rid)
        if m:
            if int(m.group(1)) > LEGACY_MAX:
                errors.append(f"line {ln} ({rid}): a new plain RISCH-n (above {LEGACY_MAX}); use "
                              f"RISCH-<ADR>-<k> ({README} rule 6)")
            continue
        if not LEGACY_PREFIX.match(rid):
            errors.append(f"line {ln} ({rid}): malformed ID; new rows use RISCH-<ADR>-<k>, e.g. "
                          f"RISCH-0030-7")
    return errors


HEADLINES = ["Risch.risch_sound", "Risch.risch_correct_logTower",
             "Risch.risch_ne_unknown_of_logTower", "Risch.risch_correct"]


def all_rows(path):
    """(line, id, lean-name cell, status cell) for every table row with an ID."""
    for i, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or set(cells[0]) <= set("-: ") or cells[0] == "ID":
            continue
        yield i, cells[0], cells[-2], cells[-1]


def rows(path):
    for i, rid, cell, status in all_rows(path):
        if status.startswith("`proved`"):
            yield i, rid, cell


def example_theorems(d):
    """Qualified names of the `theorem`s declared in the `.lean` files of `d`."""
    out = []
    for f in sorted(Path(d).glob("*.lean")):
        ns = []
        for line in f.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"^end\s+(\S+)\s*$", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?theorem\s+(" + lean_ident.NAME + ")",
                         line)
            if m:
                out.append(".".join(ns + [m.group(1)]))
    return out


# Signed-off statements files (ADR 0005, e.g. "P11b status 4"): the signed-off statements copied
# verbatim, each proof replaced by the repository lemma it cites as `_root_.Risch.…`.
STATEMENTS_GLOB = "Test/*Statements*.lean"
# Statements with no repository lemma of their own, with the reason. Reported, not skipped silently;
# an entry that no longer matches a statement is an error.
STATEMENT_EXEMPT = {
    "P11bStatements.lean": {
        "OracleCorrectAll.toOracleCorrect": "a helper on the draft's own definition "
                                            "OracleCorrectAll (definitionally the repository's)",
        "paramExpX_eq": "a body equation, proved by rfl in the file itself",
    },
}
DECL_START = re.compile(r"^(?:theorem|lemma|def|abbrev|instance|structure|inductive|end|namespace|"
                        r"section|open|universe|variable|/-|--|@\[)")


def signed_off_statements(path):
    """(statement, cited lemmas of the same final name) for each `theorem` of a statements file."""
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    out = []
    for i, line in enumerate(lines):
        m = re.match(r"^theorem\s+(" + lean_ident.NAME + ")", line)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and not DECL_START.match(lines[j]):
            j += 1
        chunk = "\n".join(lines[i:j])
        name = lean_ident.canon(m.group(1))
        final = lean_ident.components(name)[-1]
        refs = sorted({lean_ident.canon(r)
                       for r in re.findall(r"_root_\.(Risch\." + lean_ident.NAME + ")", chunk)
                       if lean_ident.components(r)[-1] == final})
        out.append((name, refs))
    return out


def external_check(names):
    """Return the subset of `names` that fail `#check` (one generated file)."""
    if not names:
        return set()
    scratch = Path(os.path.expanduser("~/scratch"))
    scratch.mkdir(exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="lemma_map.", dir=scratch))
    f = d / "Check.lean"
    names = sorted(names)
    lines = ["import Risch", ""] + [f"#check @{n}" for n in names]
    f.write_text("\n".join(lines) + "\n", encoding="utf-8")
    r = proclimit.run_lean(["lake", "env", "lean", str(f)], cwd=ROOT)
    out = r.stdout + r.stderr
    bad = set()
    for m in re.finditer(r":(\d+):\d+: error", out):
        ln = int(m.group(1))
        if 3 <= ln < 3 + len(names):
            bad.add(names[ln - 3])
    if r.returncode != 0 and not bad:
        sys.exit("error: external #check file failed to run:\n" + out)
    for p in d.iterdir():
        p.unlink()
    d.rmdir()
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--map", default=str(ROOT / "notes" / "lemma-map.md"))
    ap.add_argument("--decisions-dir", default=str(ROOT / "notes" / "decisions"))
    ap.add_argument("--audit", default=None)
    ap.add_argument("--no-external", action="store_true")
    ap.add_argument("--examples-dir", default=str(ROOT / "Risch" / "Examples"))
    ap.add_argument("--headline", action="append", default=None)
    ap.add_argument("--statements", action="append", default=None,
                    help="a signed-off statements file (repeatable; replaces the default "
                         f"{STATEMENTS_GLOB})")
    ap.add_argument("--text-only", action="store_true",
                    help="checks 1t, 3, 3b, 4, 6 and 7 only, from the text (no audit, no full existence "
                         "or axiom checks; pre-flight tier 0)")
    ap.add_argument("--source-dir", default=str(ROOT / "Risch"),
                    help="--text-only's existence check reads the .lean files under this directory "
                         "(default Risch/; self-test)")
    a = ap.parse_args()
    text_only = a.text_only
    if text_only and a.audit is not None:
        ap.error("--text-only reads no audit")
    decls = {} if text_only else load_audit(a.audit)
    # check 1t (--text-only; lead, 2026-12-09, after the gate of 81f886b3): a necessary condition for
    # check 1 that needs no build: the final component of every `Risch.` name a `proved` row cites
    # occurs in the code (comments stripped) under Risch/. It catches a cited declaration that was
    # deleted; not one renamed while its old name is still used elsewhere, which the full check does.
    src_toks = source_tokens(a.source_dir) if text_only else set()
    errors = []
    warnings = []
    external = {}  # name -> list of (line, id)
    nrows = 0
    covered = set()  # audited declarations named by `proved` rows
    proved_ids = set()
    finals = {}  # final component -> audited declarations
    for d in decls:
        finals.setdefault(d.rsplit(".", 1)[-1], []).append(d)
    errors += check_shape(a.map, a.decisions_dir)  # check 7 (text only)
    # check 6: unique IDs (any status; text only, so --text-only runs it too)
    seen = {}
    for ln, rid, _cell, _status in all_rows(a.map):
        seen.setdefault(rid, []).append(ln)
    for rid, lns in seen.items():
        if len(lns) > 1:
            errors.append(f"duplicate ID `{rid}` on lines {', '.join(map(str, lns))}")
    for ln, rid, cell in rows(a.map):
        nrows += 1
        context = []
        named = False
        for tok in re.findall(r"`([^`]+)`", cell):
            tok = tok.strip()
            if not is_name(tok):
                continue
            tok = canon_tok(tok)
            if tok.startswith("Risch.") and text_only:
                last = lean_ident.components(tok)[-1]
                if last not in src_toks:
                    errors.append(f"line {ln} ({rid}): `{tok}`: `{last}` occurs nowhere in the "
                                  f"code under {a.source_dir} (comments stripped), so it is not a "
                                  "declaration in Risch/")
                    continue
                context.append(tok)
                covered.add(tok)
                named = True
                continue
            if text_only:
                # with no audit, a relative name covers every name it could resolve to (the full
                # check resolves it exactly); external names need #check: skipped
                covered.update(ns + ("" if tok.startswith(".") else ".") + tok
                               for q in context for ns in namespaces(q))
                continue
            if tok.startswith("Risch."):
                if tok not in decls:
                    errors.append(f"line {ln} ({rid}): `{tok}` is not a declaration in Risch/")
                    continue
                bad = decls[tok] - ALLOWED
                if bad:
                    errors.append(f"line {ln} ({rid}): `{tok}` depends on {sorted(bad)}")
                    continue
                context.append(tok)
                covered.add(tok)
                named = True
                continue
            cands = []
            for q in context:
                for ns in namespaces(q):
                    cands.append(ns + ("" if tok.startswith(".") else ".") + tok)
            hit = next((c for c in cands if c in decls), None)
            if hit is not None:
                covered.add(hit)
                bad = decls[hit] - ALLOWED
                if bad:
                    errors.append(f"line {ln} ({rid}): `{tok}` (`{hit}`) depends on {sorted(bad)}")
                continue
            if tok.startswith("."):
                errors.append(f"line {ln} ({rid}): `{tok}` does not resolve against "
                              f"{context or 'any preceding Risch. name'}")
                continue
            external.setdefault(tok, []).append((ln, rid))
        if not named:
            errors.append(f"line {ln} ({rid}): a `proved` row names no Risch. declaration")
        else:
            proved_ids.add(rid)
    # superseded rows name their replacement; stale todo rows are flagged
    all_ids = {rid for _, rid, _, _ in all_rows(a.map)}
    nsup = 0
    for ln, rid, cell, status in all_rows(a.map):
        if status.startswith("`superseded`"):
            nsup += 1
            text = cell + " " + status
            refs = re.findall(r"→\s*([A-Z]+(?:-[0-9A-Za-z]+)+)", text)
            names = [t for t in re.findall(r"`([^`]+)`", text) if t.startswith("Risch.")]
            ok_ref = any(r in proved_ids for r in refs)
            ok_name = bool(names) if text_only else \
                any(n in decls and not (decls[n] - ALLOWED) for n in names)
            for r in refs:
                if r not in all_ids:
                    errors.append(f"line {ln} ({rid}): superseded by `{r}`, which is not a row")
            if not (ok_ref or ok_name):
                errors.append(f"line {ln} ({rid}): a `superseded` row names no `proved` row "
                              "(→ ID) and no audited Risch. declaration")
        elif status.startswith("`todo`") and not text_only:
            for tok in re.findall(r"`([^`]+)`", cell):
                if not tok.startswith("Risch.") or not is_name(tok):
                    continue
                if tok in decls:
                    warnings.append(f"line {ln} ({rid}): `todo` row's planned name `{tok}` "
                                    "exists in Risch/")
                else:
                    same = finals.get(tok.rsplit(".", 1)[-1], [])
                    if same:
                        warnings.append(f"line {ln} ({rid}): `todo` row's planned name `{tok}`: "
                                        f"a declaration with the same final name exists "
                                        f"({', '.join(sorted(same))})")
    headlines = a.headline if a.headline is not None else HEADLINES
    headlines = list(headlines) + example_theorems(a.examples_dir)
    for h in headlines:
        if h not in covered:
            errors.append(f"headline `{h}` has no `proved` row naming it")
    stmt_files = a.statements if a.statements is not None else \
        [str(f) for f in sorted(ROOT.glob(STATEMENTS_GLOB))]
    nstmt, nexempt = 0, 0
    for f in stmt_files:
        exempt = dict(STATEMENT_EXEMPT.get(Path(f).name, {}))
        for name, refs in signed_off_statements(f):
            nstmt += 1
            if name in exempt:
                exempt.pop(name)
                nexempt += 1
                continue
            if len(refs) != 1:
                errors.append(f"{f}: signed-off statement `{name}` cites "
                              f"{'no' if not refs else 'more than one'} repository lemma of the "
                              "same name (`_root_.Risch.…`), and is not exempt")
            elif refs[0] not in covered:
                errors.append(f"{f}: signed-off statement `{name}`: its lemma `{refs[0]}` has no "
                              "`proved` row naming it")
        for name in exempt:
            errors.append(f"{f}: exemption for `{name}` matches no statement (stale)")
    if not a.no_external and not text_only:
        for tok in sorted(external_check(set(external))):
            for ln, rid in external[tok]:
                errors.append(f"line {ln} ({rid}): `{tok}` does not exist (#check failed)")
    for w in warnings:
        print("warning: " + w, file=sys.stderr)
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        sys.exit(1)
    if text_only:
        print(f"lemma-map text-only check passed ({nrows} proved rows, {nsup} superseded rows, "
              f"{len(headlines)} headlines, {nstmt} signed-off statements ({nexempt} exempt); "
              "names' final components found in the code under Risch/; full existence, axioms and "
              "external names NOT checked)")
        return
    print(f"lemma-map check passed ({nrows} proved rows, {nsup} superseded rows, "
          f"{len(headlines)} headlines checked, {nstmt} signed-off statements checked "
          f"({nexempt} exempt), {len(warnings)} warnings, {len(external)} "
          f"external names{' not checked' if a.no_external else ' checked'})")


if __name__ == "__main__":
    main()
