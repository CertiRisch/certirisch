"""Shared mutation harness for ADR drafts (proposal; a checker script: needs the lead's sign-off).

Usage:
  python3 scripts/mutate_common.py SPEC.json [--root DIR] [--keep DIR] [--strict-listings]
                                   [--timeout SECS] [--memory-max MB]

SPEC.json:
  {
    "draft": "path/to/Draft.lean",          # the definitions and statements; or, for a built ADR,
                                            # a list of library files (rule 10; see below)
    "tests": ["path/to/Tests.lean", ...],   # appended in order (Appendix B, KEEP guards); test
                                            # imports only with a draft list (rule 10)
    "helpers": ["checkTor_curve", ...],     # proved helpers: their `:= by` proofs become `sorry`
    "equivalent": {"M8": "reason", ...},    # mutants argued equivalent (recorded, not required)
    "required": {"M6": {"statements": ["divisor_facts", "kernel_padic"],
                        "hypothesis": "V7's f : Polynomial ℤ_[p]"}, ...},
                                            # conjuncts required by a statement (rule 7; see below)
    "mutants": [{"name": "M1 short label", "old": "exact text", "new": "replacement"}, ...],
    "prop_mutants": [{"name": "P1 short label", "old": "exact text", "new": "replacement"}, ...],
                                            # optional: the proofs-on mode (rule 8; see below)
    "prop_survivors": {"P7": "reason"},     # optional: proofs-on survivors argued harmless
    "inconclusive": {"M27": "reason"},      # optional: inconclusive timeouts (rule 11)
    "prop_inconclusive": {"P4": "reason"},  # optional: the same in the proofs-on mode
    "memory": {"M30": "reason"},            # optional: mutants that hit the memory cap (rule 13)
    "crashed": {"M22": "reason"}            # optional: mutants whose compile crashed (rule 14)
  }

Rules (each from a review finding; ADR 0020's review and re-review, 2026-11-11):
1. **A fresh copy per mutant.** Each mutant is written to its own new file in a fresh temporary
   directory, built from the pristine draft and tests. No state is carried between mutants.
2. **The pattern must occur exactly once** in the draft; otherwise the mutant is reported as a
   harness error (exit 2), never as caught.
3. **Proved helpers are `sorry`'d** in the BASE and in every mutant, so a mutant that only breaks a
   helper's proof is not "caught" (re-review M-1: M9 and N12 were counted as caught because they
   broke `checkTor_curve`'s projection proof).
4. **Only `#guard` failures count.** A mutant is caught iff at least one error's message says the
   expression "did not evaluate to `true`". Other errors (elaboration, `decide` failures in a
   proof) are reported in their own column and never count as caught.
5. **BASE must be clean.** The unmutated draft (helpers `sorry`'d) plus tests must compile with no
   error at all; otherwise the run stops (exit 2) before any mutant.
6. **Survivors are listed.** A survivor not in `equivalent` or `required` makes the exit status 1;
   the table is printed either way, for the ADR.
7. **Required by a statement** (lead, 2026-11-12, ADR 0023's M6). A conjunct that no test can
   reach, but that a statement's hypothesis needs, may be listed under `required` with the
   statements (Lean names, each a `theorem`/`lemma` declared in the draft, outside comments) and
   the hypothesis (non-empty text). Such a survivor counts like an equivalent one for the exit
   code and is printed as `survives (required by …)`. Spec errors (exit 2, before any compile): an
   undeclared or empty `statements`, an empty `hypothesis`, or a key in both `equivalent` and
   `required`. Each listing is a debt: at the build stage, remove the conjunct and confirm that the
   named statement's proof fails, and record the result in the ADR.

8. **Proofs-on mode for Prop-valued definitions** (lead, 2026-11-16, ADR 0034 review M5). Meanings
   (Prop definitions) are not executable, so no `#guard` can catch a mutation of one, and with the
   helpers `sorry`'d nothing else can. For `prop_mutants`, the draft keeps ALL its proofs (helpers
   are NOT `sorry`'d) and a mutant is caught iff draft + tests fail to compile at all (proof
   breakage or a `#guard`). This is weaker evidence than a `#guard` (a proof may break for a reason
   unrelated to the meaning) and is reported in its own table, marked `(proofs on)`. Its BASE (the
   unmutated draft with proofs, plus tests) must compile with no error, else exit 2. Patterns must
   occur exactly once (else exit 2). A survivor not listed in `prop_survivors` makes the exit status
   1; a listed one is printed with its reason.

9. **Stale and orphan listings** (lead, 2026-11-18). A listing (`equivalent`, `required`,
   `prop_survivors`) is a claim that its mutant survives. A mutant that is caught although listed is
   a *stale listing*: it is counted as caught and printed `caught (STALE LISTING: listed as …)`.
   A listed key that names no mutant (`equivalent`/`required` keys against `mutants`,
   `prop_survivors` keys against `prop_mutants`; keys match exactly) is an *orphan listing*. Both are
   printed in a `WARNING:` line after the summaries. Why: a stale listing would silently cover the
   mutant if the test that catches it were later weakened or removed. By default they are warnings
   (exit status unchanged); with `--strict-listings` any stale or orphan listing makes the exit
   status at least 1 (harness and spec errors stay 2). New ADR mutation tables and reviews run with
   `--strict-listings`.

10. **Library drafts** (lead, 2026-11-18). Once an ADR is built, its draft's code lives in `Risch/`,
   and a scratch draft that does `import Risch` redeclares it (BASE fails: 0022, 0028R) or drifts
   from it silently. So `draft` may be a list of library files (paths relative to the spec, e.g.
   `../../Risch/Trig/Defs.lean`), in dependency order. Their `import` lines (outside comments) are
   hoisted to the top, in order and without repeats, dropping the imports of the listed modules
   themselves (module names from the paths relative to `--root`); the bodies follow in the given
   order, then the tests. Each draft body is wrapped in its own `section … end` (lead,
   2026-11-19; 0027's 62-module draft: one file's top-level `open PowerSeries` made a later
   file's `X` ambiguous, 101 BASE errors), so a file's `open`, `variable`, local notation and
   `set_option` end with it; the scopes a file leaves open (`namespace`, `section`,
   `noncomputable section`) are closed innermost first before the wrapper's `end`. Test files' `import` lines are hoisted the same way (lead, 2026-11-18),
   so a spec can name a committed, narrowly importing `Test/` file: an import of a listed module
   is dropped (redundant: its body is in the file), and an import of a module *downstream* of a
   listed one (one that imports it, directly or through others, e.g. `import Risch`) is a spec
   error (exit 2, before any compile) naming the chain, since it would bring an unmutated second
   copy; anything else is kept. The draft files' own hoisted imports get the same chain check. The
   import graph is read from source under `--root`; a module with no file there (Mathlib, Std,
   CompPoly) is a leaf. Single-file drafts are unchanged: a test file with an `import` line
   (outside comments) is a spec error (exit 2). Mutant patterns, helpers and rule 7's
   declared statements apply to the combined draft text. At the build merge, the ADR's spec is
   re-targeted this way (CLAUDE.md's pre-sign-off checklist, item 8).

11. **Timeouts** (lead, 2026-11-19; 0023-cantor's M27 crashed the harness with an uncaught
   timeout and left its `lean` running). Each compile runs in its own session
   (`proclimit.run_limited`); at the limit (`--timeout`, default 1800 s) that session, and only
   it, is killed; a process of it that cannot be killed is a harness error (exit 2). A timed-out
   compile's partial output is ignored: a `#guard` failure printed before the limit does not make
   it caught. BASE's time is printed; a BASE (either mode) that times out stops the run (exit 2).
   A mutant that times out is compiled once more, the mutated draft **without the tests**, with
   the same limit:
   - BASE took under a quarter of the limit and the draft alone finishes: the hang is in the
     tests (a `#guard`'s evaluation), and the mutant is `caught (timeout)`: counted as caught,
     printed distinctly, and named in a `WARNING:` line recommending a value-level `#guard` that
     reaches it (as ADR 0039's XM20 fix did); the warning leaves the exit status unchanged;
   - otherwise (a BASE of at least a quarter of the limit, or the draft alone also times out: the
     hang is in elaboration, which rule 4 never counts) it is `inconclusive (timeout)`. Unlisted,
     it makes the exit status at least 1 in both modes, like an unexplained survivor. It may be
     listed under `inconclusive` (`prop_inconclusive` in the proofs-on mode) with a non-empty
     reason; an empty reason, or a key also listed as `equivalent` or `required`
     (`prop_survivors`), is a spec error (exit 2, before any compile). The draft-alone compile is
     skipped when BASE is slow (the verdict is inconclusive either way).
   Rule 9 covers these listings: a listed inconclusive mutant that finishes, or is caught by a
   timeout, is a stale listing; a key naming no mutant is an orphan. The proofs-on mode (rule 8)
   is treated the same way, with its own BASE's time.

12. **Library drafts: proofs `sorry`'d in the executable phase** (lead, 2026-11-19; 0023-cantor's
   M27 hung for over 30 minutes in a proof of the 16 Jac modules its draft list needs). With a
   draft list (rule 10), the executable phase replaces the proof of every `theorem`, `lemma` and
   `example` in the draft files with `sorry` (rule 3 extended from the helpers to all proofs);
   the proofs-on mode (rule 8) keeps them all. Verdicts cannot change: only `#guard` failures
   count (rule 4), and `#guard` runs compiled code, where proofs are erased; a kept proof only
   adds "other errors" and time. A declaration starts at its keyword at column 0 (after
   attributes and modifiers) and runs to its last non-blank line before the next line starting
   at column 0 (comments and strings ignored); its proof is everything from its first `:=` at
   bracket depth 0 (so an autoParam `(h : p := by tac)` in the statement is untouched) that does
   not belong to a `let`, `have`, `haveI` or `letI` of the statement (each such keyword at depth 0
   claims the next depth-0 `:=`; 2026-11-19, 0023's `searchJac_none_iff`), replaced by
   `:= sorry`. Equation-style proofs (a depth-0 line starting with `|` before that `:=`;
   2026-11-19, an equation's own `:=` was taken for the proof's) and proofs with a `where`
   block (its auxiliary declarations may be used elsewhere) are kept and listed. A proof that is
   a structure instance, `theorem t : T where f₁ := …` (a depth-0 `where` keyword before any
   proof `:=`), is cut from that `where`, so it becomes `theorem t : T := sorry` (lead,
   2026-11-20; 0030's `WF.init` was cut at its first field's `:=`, dropping the rest). The run prints
   `proofs sorried (rule 12): K; kept: [...]`. A wrong cut makes BASE fail (exit 2); a proof the
   parser does not recognize is kept (time only). A mutant pattern found only inside a sorried
   proof has pattern count 0: a harness error (exit 2, rule 2), noted as a proofs-on case.
   Single-file drafts are unchanged (helpers only). `RISCH_MUTATE_KEEP_PROOFS=1` turns the rule
   off (scripts/test_mutate_common.py's negative control only).

13. **A memory cap on every compile** (lead, 2026-11-21: twice that day an uncapped `lean` grew to
   about 118 GB and triggered the global OOM killer). Each compile (BASE, mutants, draft-alone,
   both modes) runs with `proclimit.run_limited`'s `rss_mb` at the cap, `--memory-max MB` (a
   positive integer, else exit 2; default 16384), so at the cap that compile's session, and only
   it, is killed; proclimit's system limit (MemTotal minus its reserve) also applies, and a
   compile stopped by it (the machine short of memory, not the compile) is a harness error
   (exit 2). A stopped compile's partial output is ignored. BASE's peak is printed, with a warning
   when it is over half the cap; a BASE (either mode) that hits the cap stops the run (exit 2).
   A mutant that hits the cap is `MEMORY (hit the … MB cap …)`, its own category: not caught (no
   test rejected it), counted in the summaries, and, unlisted, it makes the exit status at least
   1, like an unlisted inconclusive timeout. It may be listed under `memory` (one listing for both
   modes; keys match `mutants` or `prop_mutants`) with a non-empty reason; an empty reason, or a
   key also listed as `equivalent`, `required`, `inconclusive`, `prop_survivors` or
   `prop_inconclusive`, is a spec error (exit 2, before any compile). Rule 9 covers it: a listed
   mutant that does not hit the cap is a stale listing, a key naming no mutant an orphan. In rule
   11's draft-alone compile, hitting the cap makes the timed-out mutant inconclusive.

14. **Crashed compiles** (lead, 2026-12-08; ADR 0051's A2 draft: mutant M22 sent `Nat.find` into an
   endless search, the interpreter aborted with exit 134 after 871,356 frames, and the harness,
   seeing no error lines, printed `0 #guard failures, 0 other errors -> SURVIVES`). A compile that
   ends by itself is *crashed* when `lean` exits with a status other than 0 or 1, or with a
   nonzero status and no error line (Lean reports errors with status 1; an abort, a signal or an
   uncaught exception gives another status or no error line). A crashed compile's output is
   unreliable (messages printed before the abort may be lost), so it is never counted: a mutant
   whose compile crashed is `CRASHED (exit N)`, its own category, printed with the first
   CRASH_HEAD and last CRASH_TAIL lines of its output, not caught and not a survivor. Unlisted, it makes the exit
   status at least 1 (with or without `--strict-listings`). It may be listed under `crashed`
   (one listing for both modes) with a non-empty reason; an empty reason, or a key also listed as
   `equivalent`, `required`, `inconclusive`, `memory`, `prop_survivors` or `prop_inconclusive`,
   is a spec error (exit 2, before any compile). Rule 9 covers it: a listed mutant whose compile
   does not crash is a stale listing, a key naming no mutant an orphan. A crashed BASE (either
   mode) stops the run (exit 2). In rule 11's draft-alone compile, a crash makes the timed-out
   mutant inconclusive. `RISCH_MUTATE_NO_CRASH=1` turns the rule off (the self-test's negative
   control only: a crash is then counted as before, `0 #guard failures, 0 other errors`).

Each compile runs `lake env lean` from `--root` (default: the current directory), with the
caller's environment. No lock is taken (a correctness run; lead, 2026-11-16); compile times are
used only for rule 11's quarter-of-the-limit test.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proclimit  # noqa: E402  (rule 11: each compile in its own session)
import lean_ident  # noqa: E402  (Lean's identifier syntax)


SCRATCH = Path(os.path.expanduser("~/scratch"))  # rule 8: not /tmp


def strip_comments(src: str) -> str:
    """`src` with `--` line comments and (nested) `/- … -/` blocks blanked, so a name mentioned only
    in a comment or docstring is not a declaration (rule 7)."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def sorry_helper(src: str, name: str) -> str:
    """Replace the proof of the helper `theorem|lemma NAME` with `:= by\\n  sorry`.

    The declaration is found outside comments and strings, and must be unique. It ends before the
    next line that starts in column 0, other than a `where`, `termination_by`, `decreasing_by` or
    `|` line (trailing blank and comment-only lines stay). Within it, at
    bracket depth 0 and after the statement's own `let`/`have` binders, the proof is recognized as
    - a tactic proof `:= by …` or a term proof `:= expr`: cut from its `:=`;
    - equations `| pat => …` (an equation line before any `:=`): cut from the first equation line.
      After a `match` or a `fun |` in the statement, `|` lines are its arms, not equations (a
      statement `match` with an equation proof then has no `:=`: a harness error).
    Any other form (a `where` structure-instance proof or `where` auxiliary declarations, no `:=`
    and no equation, an empty proof) is a harness error, never a fall-through to the next
    declaration (lead, 2026-11-25: the old search for the next `:= by` sorried the following
    theorem instead of an equation-proved or term-proved helper, silently)."""
    m_src = mask(src)
    # lean_ident.END, not \b: \b never matches after a final `?`, `!` or `'` followed by a space
    head = re.compile(r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|nonrec|noncomputable)\s+)*"
                      r"(?:theorem|lemma)\s+" + re.escape(name) + lean_ident.END, re.M)
    found = list(head.finditer(m_src))
    if not found:
        raise SystemExit(f"helper {name}: not found")
    if len(found) > 1:
        raise SystemExit(f"helper {name}: declared {len(found)} times (ambiguous)")
    m = found[0]
    # a column-0 `where`, `termination_by`, `decreasing_by` or `|` continues the declaration
    nxt = re.search(r"\n(?=\S)(?!(?:where|termination_by|decreasing_by)(?![\w.'!?])|\|)",
                    m_src[m.end():])
    end = m.end() + nxt.start() if nxt else len(m_src)
    while end > m.end() and not m_src[end - 1].strip():
        end -= 1  # trailing blank or comment-only lines stay
    depth, pending, cut, kind, arms = 0, 0, None, None, False
    for j in range(m.end(), end):
        c = m_src[j]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth:
            continue
        elif (m_src.startswith("where", j) and not IDENT_CHAR.match(m_src[j - 1])
              and not IDENT_CHAR.match(m_src[j + 5:j + 6])):
            raise SystemExit(f"helper {name}: unrecognized proof form (`where`)")
        elif not IDENT_CHAR.match(m_src[j - 1]) and STMT_ARMS.match(m_src, j):
            arms = True  # a `match … with` or `fun |` in the statement: its `|` lines are arms
        elif c == "\n" and EQN_LINE.match(m_src, j):
            if arms:
                continue
            cut, kind = j, "equations"
            break
        elif BINDER.match(m_src, j) and not IDENT_CHAR.match(m_src[j - 1]):
            pending += 1  # a `let`/`have` in the statement: its `:=` is not the proof's
        elif m_src.startswith(":=", j):
            if pending:
                pending -= 1
                continue
            cut, kind = j, "term"
            break
    if cut is None:
        raise SystemExit(f"helper {name}: unrecognized proof form (no `:=` and no equation)")
    body = m_src[cut + (2 if kind == "term" else 0):end]
    if not body.strip():
        raise SystemExit(f"helper {name}: empty proof")
    if re.search(r"(?<![\w.'!?])where(?![\w.'!?])", body):
        raise SystemExit(f"helper {name}: unrecognized proof form (`where` after the proof)")
    return src[:cut] + (" " if kind == "equations" else "") + ":= by\n  sorry" + src[end:]


IMPORT = re.compile(r"^import\s+(\S+)\s*$")


def import_lines(src: str):
    """Indices and module names of `src`'s `import` lines, outside comments (strip_comments keeps
    the line count)."""
    return [(i, m.group(1)) for i, line in enumerate(strip_comments(src).split("\n"))
            if (m := IMPORT.match(line))]


def module_name(path: Path, root: Path):
    """`Risch.A.B` for ROOT/Risch/A/B.lean; None outside ROOT."""
    try:
        rel = path.resolve().relative_to(root.resolve())
    except ValueError:
        return None
    return ".".join(rel.with_suffix("").parts)


NO_CHAIN_CHECK = "RISCH_MUTATE_NO_CHAIN_CHECK"  # scripts/test_mutate_common.py's case 7 only
KEEP_PROOFS = "RISCH_MUTATE_KEEP_PROOFS"  # scripts/test_mutate_common.py's rule-12 control only
NO_SECTIONS = "RISCH_MUTATE_NO_SECTIONS"  # scripts/test_mutate_common.py's per-file-section control only


def mask(src: str) -> str:
    """`src` with comments (`--`, nested `/- … -/`) and string literals blanked to spaces, newlines
    kept: the same length, so offsets carry over (rule 12)."""
    out, i, depth, n = list(src), 0, 0, len(src)

    def blank(a, b):
        for j in range(a, b):
            if out[j] != "\n":
                out[j] = " "
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            blank(i, i + 2)
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            blank(i, i + 2)
            i += 2
        elif depth:
            blank(i, i + 1)
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif src.startswith("'\"'", i):
            i += 3  # the character literal '"' starts no string
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            blank(i, min(j + 1, n))
            i = j + 1
        else:
            i += 1
    return "".join(out)


DECL = re.compile(r"^(?:@\[[^\]\n]*\]\s*)*(?:(?:private|protected|nonrec|noncomputable)\s+)*"
                  r"(theorem|lemma|example)\b\s*([^\s:({\[]*)", re.M)
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
BINDER = re.compile(r"(?:let|have|haveI|letI)\b")  # binders whose `:=` belongs to the statement
IDENT_CHAR = re.compile(r"[\w.'!?]")
EQN_LINE = re.compile(r"\n[ \t]*\|(?!\|)")  # an equation line `| pat => …`
STMT_ARMS = re.compile(r"(?:match(?![\w.'!?])|fun\s*\|(?!\|))")  # arms in a statement (sorry_helper)


def sorry_proofs(src: str):
    """Rule 12: (text with every theorem/lemma/example proof replaced by `:= sorry`, the number
    replaced, the kept declarations with the reason)."""
    m_src = mask(src)
    cuts, kept = [], []
    for m in DECL.finditer(m_src):
        name = m.group(2) if m.group(1) != "example" else "example"
        nxt = re.search(r"\n(?=\S)", m_src[m.end():])
        end = m.end() + nxt.start() if nxt else len(m_src)
        while end > m.end() and not m_src[end - 1].strip():
            end -= 1  # trailing blank or comment-only lines stay (the next docstring)
        depth, p, pending, eqns, inst = 0, None, 0, False, False
        for j in range(m.end(), end):
            c = m_src[j]
            if c in OPEN:
                depth += 1
            elif c in CLOSE:
                depth -= 1
            elif depth:
                continue
            elif (m_src.startswith("where", j) and not IDENT_CHAR.match(m_src[j - 1])
                  and not IDENT_CHAR.match(m_src[j + 5:j + 6])):
                p, inst = j, True  # a structure-instance proof: cut from its `where`
                break
            elif c == "\n" and EQN_LINE.match(m_src, j):
                eqns = True  # an equation line before the proof's `:=`
                break
            elif BINDER.match(m_src, j) and not IDENT_CHAR.match(m_src[j - 1]):
                pending += 1  # a `let`/`have` in the statement: its `:=` is not the proof's
            elif m_src.startswith(":=", j):
                if pending:
                    pending -= 1
                    continue
                p = j
                break
        if p is None:
            kept.append(f"{name} (equations)" if eqns else f"{name} (no := found)")
            continue
        if not inst and re.search(r"\bwhere\b", m_src[p:end]):
            kept.append(f"{name} (where)")
            continue
        cuts.append((p, end))
    for p, end in reversed(cuts):
        src = src[:p] + ":= sorry" + src[end:]
    return src, len(cuts), kept


def downstream_chain(mod: str, listed: set, root: Path, memo: dict):
    """The import chain [mod, ..., a listed module] if `mod` imports a listed module (directly or
    transitively), else None. The graph is read from source under ROOT: ROOT/A/B.lean for `A.B`,
    its `import` lines outside comments. A module with no file under ROOT (Mathlib, Std, CompPoly)
    is a leaf: a dependency cannot import this project."""
    if mod in memo:
        return memo[mod]
    memo[mod] = None  # cycles (impossible in Lean) end here
    f = root / (mod.replace(".", "/") + ".lean")
    if f.is_file():
        for _, sub in import_lines(f.read_text()):
            if sub in listed:
                memo[mod] = [mod, sub]
                break
            c = downstream_chain(sub, listed, root, memo)
            if c:
                memo[mod] = [mod] + c
                break
    return memo[mod]


def open_scopes(src: str):
    """The scopes `src` leaves open at its end, outermost first, as the names an `end` takes (''
    for an anonymous `section`; a dotted `namespace A.B` is two scopes, `A` and `B`). Commands are
    read at the start of a line, outside comments and strings."""
    stack = []
    for line in mask(src).split("\n"):
        w = line.split()
        if w[:2] == ["noncomputable", "section"]:
            w = w[1:]
        if not w:
            continue
        if w[0] == "namespace" and len(w) > 1:
            stack += w[1].split(".")
        elif w[0] == "section":
            stack += w[1].split(".") if len(w) > 1 else [""]
        elif w[0] == "mutual":
            stack.append(None)  # closed by its own `end` inside the file
        elif w[0] == "end":
            n = len(w[1].split(".")) if len(w) > 1 else 1
            del stack[len(stack) - min(n, len(stack)):]
    return [s for s in stack if s is not None]


def wrap_scopes(src: str) -> str:
    """Rule 10: a draft body in its own `section … end`, closing the scopes it leaves open
    (innermost first) before the wrapper's `end`."""
    closers = "".join(f"end {s}\n" if s else "end\n" for s in reversed(open_scopes(src)))
    return f"section\n{src}\n{closers}end\n"


def load_draft(spec, base_dir: Path, root: Path, test_texts):
    """(draft text, tests text) (rule 10). A single draft file: as it is, and the tests as they
    are. A list of library files: every `import` line of the draft files and the test files is
    hoisted to the top, in order and without repeats; imports of the listed modules are dropped;
    an import of a module downstream of a listed one is a spec error naming the chain; then the
    draft bodies in order, each in its own `section … end` (`wrap_scopes`), and the test
    bodies."""
    d = spec["draft"]
    if isinstance(d, str):
        return (base_dir / d).read_text(), "\n".join(src for _, src in test_texts)
    if not isinstance(d, list) or not d or not all(isinstance(x, str) for x in d):
        raise SpecError("draft: a path, or a non-empty list of paths")
    paths = [base_dir / x for x in d]
    listed = {module_name(p, root) for p in paths} - {None}
    check = os.environ.get(NO_CHAIN_CHECK) != "1"
    if not check:
        print(f"{NO_CHAIN_CHECK}=1: the downstream-import check is OFF (self-test control only)")
    memo, imports = {}, []

    def body(what, src):
        found = import_lines(src)
        for _, mod in found:
            if mod in listed or mod in imports:
                continue
            chain = downstream_chain(mod, listed, root, memo) if check else None
            if chain:
                raise SpecError(f"{what}: import {' → '.join(chain[:-1])} → {chain[-1]} (listed): "
                                f"a module downstream of the draft list (rule 10)")
            imports.append(mod)
        drop = {i for i, _ in found}
        return "\n".join(l for i, l in enumerate(src.split("\n")) if i not in drop)

    wrap = wrap_scopes
    if os.environ.get(NO_SECTIONS) == "1":
        print(f"{NO_SECTIONS}=1: the per-file sections are OFF (self-test control only)")
        wrap = lambda s: s  # noqa: E731
    elif os.environ.get(NO_SECTIONS) == "noclose":
        print(f"{NO_SECTIONS}=noclose: the sections' closers are OFF (self-test control only)")
        wrap = lambda s: f"section\n{s}\nend\n"  # noqa: E731
    bodies = [wrap(body(f"draft {p.name}", p.read_text())) for p in paths]
    tbodies = [body(f"tests {t}", src) for t, src in test_texts]
    return ("".join(f"import {m}\n" for m in imports) + "\n" + "\n\n".join(bodies),
            "\n".join(tbodies))


class SpecError(Exception):
    pass


ERR = re.compile(r"\S+\.lean:\d+:\d+: error")


MEMORY_MAX_MB = 16384  # rule 13's default cap (lead, 2026-11-21)
CRASH_HEAD, CRASH_TAIL = 5, 15  # rule 14: a crashed compile's first and last output lines, printed
NO_CRASH = "RISCH_MUTATE_NO_CRASH"  # =1: rule 14 off (the self-test's negative control only)


def compile_count(path: Path, root: Path, secs: float, mem_mb: int = MEMORY_MAX_MB):
    """(guard failures, other errors, seconds, stop, peak MB, crash) of `lake env lean path`, in
    its own session, killed at `secs` (rule 11) or when the session's resident memory exceeds
    `mem_mb` (rule 13); `stop` is None, "timeout", "memory" or "crash" (rule 14: exit status not 0
    or 1, or nonzero with no error line). A stopped or crashed compile's output is not counted;
    `crash` is then `(status, the output's first CRASH_HEAD and last CRASH_TAIL lines)`, else None. The machine
    running short of memory (proclimit's system limit, MemTotal minus its reserve) is not the
    compile's verdict: a harness error."""
    status, took, peak, rc, out, err = proclimit.run_limited(
        ["lake", "env", "lean", str(path)], secs, rss_mb=mem_mb, cwd=root,
        sys_mb=proclimit.default_sys_mb())
    if status in ("timeout", "memory"):
        return 0, 0, took, status, peak, None
    if status != "ok":
        raise HarnessError(f"{path.name}: compile ended with status {status!r}")
    blocks = re.split(r"\n(?=\S+\.lean:\d+:\d+: )", out + err)
    errs = [b for b in blocks if ERR.match(b)]
    if (rc not in (0, 1) or (rc != 0 and not errs)) and os.environ.get(NO_CRASH) != "1":
        lines = (out + err).rstrip("\n").split("\n")
        if len(lines) > CRASH_HEAD + CRASH_TAIL:
            lines = (lines[:CRASH_HEAD] + [f"... ({len(lines) - CRASH_HEAD - CRASH_TAIL} lines)"]
                     + lines[-CRASH_TAIL:])
        return 0, 0, took, "crash", peak, (rc, "\n".join(lines))
    guards = [b for b in errs if "did not evaluate to `true`" in b]
    return len(guards), len(errs) - len(guards), took, None, peak, None


def crash_verdict(key, listing, crash, stale_as):
    """Rule 14: the verdict of a mutant whose compile crashed, and whether it is listed."""
    rc, _ = crash
    if key in listing:
        return f"crashed (exit {rc}) (listed: {listing[key]})", True
    v = f"CRASHED (exit {rc})"
    if stale_as:
        v += f" (STALE LISTING: listed as {stale_as})"
    return v, False


def print_crash_tail(crash):
    """Rule 14: a crashed compile's last output lines, indented."""
    for line in crash[1].split("\n"):
        print(f"    | {line}")


class HarnessError(Exception):
    pass


def main(argv):
    try:
        return _main(argv)
    except (HarnessError, proclimit.SurvivorError) as e:
        print(f"harness error: {e} (exit 2)")
        return 2


def check_listing(name, listing, others):
    """Rule 11: an `inconclusive`-style listing has non-empty reasons and no key in `others`."""
    bad = False
    for key, why in listing.items():
        if not isinstance(why, str) or not why.strip():
            print(f"{name} {key}: empty reason (spec error)"); bad = True
        for oname, other in others:
            if key in other:
                print(f"{name} {key}: also listed as {oname} (spec error)"); bad = True
    return bad


def timeout_kind(run, key, draft_text, base_secs, limit):
    """Rule 11: ("caught", why) or ("inconclusive", why) for a mutant whose compile timed out."""
    if base_secs >= limit / 4:
        return "inconclusive", f"BASE took {base_secs:.1f} s, at least a quarter of {limit:g} s"
    _, _, took, stop, _, _ = run(f"{key}-DRAFT-ONLY", draft_text)
    if stop == "crash":
        return "inconclusive", f"the draft alone crashed after {took:.0f} s"
    if stop == "timeout":
        return "inconclusive", f"the draft alone also timed out after {took:.0f} s"
    if stop == "memory":
        return "inconclusive", f"the draft alone hit the memory cap after {took:.0f} s"
    return "caught", f"the draft alone finished in {took:.1f} s; BASE {base_secs:.1f} s"


def memory_verdict(key, listing, cap, peak, secs, stale_as):
    """Rule 13: the verdict of a mutant whose compile hit the memory cap, and whether it is listed.
    `stale_as`: the other listing naming it (equivalent, required, ...), a stale listing."""
    base = f"hit the {cap} MB cap after {secs:.0f} s; peak {peak:.0f} MB"
    if key in listing:
        return f"memory ({base}) (listed: {listing[key]})", True
    v = f"MEMORY ({base})"
    if stale_as:
        v += f" (STALE LISTING: listed as {stale_as})"
    return v, False


def parse_memory_max(argv):
    """Rule 13: `--memory-max MB`, a positive integer (default MEMORY_MAX_MB); None if malformed."""
    if "--memory-max" not in argv:
        return MEMORY_MAX_MB
    i = argv.index("--memory-max") + 1
    v = argv[i] if i < len(argv) else ""
    return int(v) if re.fullmatch(r"[1-9][0-9]*", v) else None


def _main(argv):
    if not argv:
        print(__doc__)
        return 2
    spec_path = Path(argv[0])
    spec = json.loads(spec_path.read_text())
    root = Path(argv[argv.index("--root") + 1]) if "--root" in argv else Path.cwd()
    keep = Path(argv[argv.index("--keep") + 1]) if "--keep" in argv else None
    limit = float(argv[argv.index("--timeout") + 1]) if "--timeout" in argv else 1800.0
    cap = parse_memory_max(argv)
    if cap is None:
        print("--memory-max: needs a positive integer number of MB (harness error)")
        return 2
    strict = "--strict-listings" in argv
    base_dir = spec_path.parent
    test_texts = [(t, (base_dir / t).read_text()) for t in spec["tests"]]
    if isinstance(spec["draft"], str):
        with_imports = [t for t, src in test_texts if import_lines(src)]
        if with_imports:
            print(f"tests {with_imports}: `import` lines in a test body of a single-file draft "
                  f"(rule 10; spec error)")
            return 2
    try:
        raw, tests = load_draft(spec, base_dir, root, test_texts)
    except SpecError as e:
        print(f"{e} (spec error)")
        return 2
    draft = raw
    for h in spec.get("helpers", []):
        try:
            draft = sorry_helper(draft, h)
        except SystemExit as e:  # never fall through: an unsorried or wrong helper is a harness error
            print(f"{e} (harness error)")
            return 2
    if isinstance(spec["draft"], list):
        if os.environ.get(KEEP_PROOFS) == "1":
            print(f"{KEEP_PROOFS}=1: rule 12 is OFF, proofs kept (self-test control only)")
        else:
            draft, n_sorried, kept = sorry_proofs(draft)
            print(f"proofs sorried (rule 12): {n_sorried}; kept: {kept}")
    equivalent = spec.get("equivalent", {})
    required = spec.get("required", {})
    inconclusive = spec.get("inconclusive", {})
    p_inconclusive = spec.get("prop_inconclusive", {})
    declared = set(re.findall(r"^\s*(?:theorem|lemma)\s+([^\s:({\[]+)", strip_comments(raw), re.M))
    declared |= {n.rsplit(".", 1)[-1] for n in declared}
    spec_bad = False
    for key, r in required.items():
        stmts = r.get("statements", []) if isinstance(r, dict) else []
        hyp = r.get("hypothesis", "") if isinstance(r, dict) else ""
        if key in equivalent:
            print(f"required {key}: also listed as equivalent (spec error)"); spec_bad = True
        if not stmts or any(st not in declared for st in stmts):
            print(f"required {key}: statements {stmts!r} not all theorems/lemmas of the draft (spec error)")
            spec_bad = True
        if not str(hyp).strip():
            print(f"required {key}: empty hypothesis (spec error)"); spec_bad = True
    spec_bad |= check_listing("inconclusive", inconclusive,
                              [("equivalent", equivalent), ("required", required)])
    spec_bad |= check_listing("prop_inconclusive", p_inconclusive,
                              [("prop_survivors", spec.get("prop_survivors", {}))])
    memory = spec.get("memory", {})
    spec_bad |= check_listing("memory", memory,
                              [("equivalent", equivalent), ("required", required),
                               ("inconclusive", inconclusive),
                               ("prop_survivors", spec.get("prop_survivors", {})),
                               ("prop_inconclusive", p_inconclusive)])
    crashed = spec.get("crashed", {})
    spec_bad |= check_listing("crashed", crashed,
                              [("equivalent", equivalent), ("required", required),
                               ("inconclusive", inconclusive), ("memory", memory),
                               ("prop_survivors", spec.get("prop_survivors", {})),
                               ("prop_inconclusive", p_inconclusive)])
    if spec_bad:
        return 2
    keys = {m["name"].split()[0] for m in spec.get("mutants", [])}
    pkeys = {m["name"].split()[0] for m in spec.get("prop_mutants", [])}
    orphans = ([f"equivalent:{k}" for k in equivalent if k not in keys]
               + [f"required:{k}" for k in required if k not in keys]
               + [f"inconclusive:{k}" for k in inconclusive if k not in keys]
               + [f"prop_survivors:{k}" for k in spec.get("prop_survivors", {}) if k not in pkeys]
               + [f"prop_inconclusive:{k}" for k in p_inconclusive if k not in pkeys]
               + [f"memory:{k}" for k in memory if k not in keys | pkeys]
               + [f"crashed:{k}" for k in crashed if k not in keys | pkeys])
    print(f"memory cap (rule 13): {cap} MB per compile")

    def run(name, text):
        SCRATCH.mkdir(parents=True, exist_ok=True)
        d = Path(tempfile.mkdtemp(prefix="mutate-", dir=SCRATCH))
        try:
            f = d / f"{name}.lean"
            f.write_text(text)
            res = compile_count(f, root, limit, cap)
            if keep:
                keep.mkdir(parents=True, exist_ok=True)
                shutil.copy(f, keep / f.name)
            return res
        finally:
            shutil.rmtree(d, ignore_errors=True)

    g, o, base_secs, stop, base_peak, crash = run("BASE", draft + "\n" + tests)
    if stop == "crash":
        print(f"BASE (no mutation, helpers sorry'd): crashed (exit {crash[0]}) after "
              f"{base_secs:.0f} s: stop (exit 2)")
        print_crash_tail(crash)
        return 2
    if stop == "timeout":
        print(f"BASE (no mutation, helpers sorry'd): timed out after {base_secs:.0f} s: stop (exit 2)")
        return 2
    if stop == "memory":
        print(f"BASE (no mutation, helpers sorry'd): hit the {cap} MB memory cap (peak "
              f"{base_peak:.0f} MB) after {base_secs:.0f} s: stop (exit 2)")
        return 2
    print(f"BASE (no mutation, helpers sorry'd): {g} #guard failures, {o} other errors "
          f"({base_secs:.1f} s, peak {base_peak:.0f} MB)")
    if base_peak > cap / 2:
        print(f"WARNING: BASE's peak {base_peak:.0f} MB is over half the {cap} MB memory cap")
    if g or o:
        print("BASE is not clean: stop (exit 2)")
        return 2
    bad, survivors, survived, n_caught, stale = False, [], [], 0, []
    t_caught, inc_listed, inc_unlisted = [], [], []
    mem_listed, mem_unlisted = [], []
    crash_listed, crash_unlisted = [], []
    for m in spec["mutants"]:
        key = m["name"].split()[0]
        if draft.count(m["old"]) != 1:
            note = (" (it occurs once in the draft with its proofs: only inside a proof sorried by "
                    "rule 12; a prop_mutants case)"
                    if draft.count(m["old"]) == 0 and raw.count(m["old"]) == 1 else "")
            print(f"{m['name']}: PATTERN COUNT {draft.count(m['old'])} (harness error){note}")
            bad = True
            continue
        mutated = draft.replace(m["old"], m["new"])
        g, o, secs, stop, peak, crash = run(key, mutated + "\n" + tests)
        listed_as = ("equivalent" if key in equivalent else "required" if key in required else
                     "inconclusive" if key in inconclusive else
                     "memory" if key in memory else
                     "crashed" if key in crashed else None)
        if stop == "crash":
            other = listed_as if listed_as != "crashed" else None
            verdict, listed = crash_verdict(key, crashed, crash, other)
            (crash_listed if listed else crash_unlisted).append(key)
            if other:
                stale.append(key)
            print(f"{m['name']}: crashed after {secs:.0f} s -> {verdict}")
            print_crash_tail(crash)
            continue
        if key in crashed:  # rule 14 via rule 9: listed as crashed, but it did not crash
            stale.append(key)
        if stop == "memory":
            other = listed_as if listed_as != "memory" else None
            verdict, listed = memory_verdict(key, memory, cap, peak, secs, other)
            (mem_listed if listed else mem_unlisted).append(key)
            if other and other != "crashed":
                stale.append(key)
            print(f"{m['name']}: -> {verdict}")
            continue
        if stop == "timeout":
            kind, why = timeout_kind(run, key, mutated, base_secs, limit)
            if kind == "caught":
                verdict = f"caught (timeout: {why})"
                n_caught += 1
                t_caught.append(key)
                if listed_as:
                    verdict += f" (STALE LISTING: listed as {listed_as})"
                    if listed_as != "crashed":
                        stale.append(key)
            elif key in inconclusive:
                verdict = f"inconclusive (timeout: {why}) (listed: {inconclusive[key]})"
                inc_listed.append(key)
            else:
                verdict = f"INCONCLUSIVE (timeout: {why})"
                inc_unlisted.append(key)
                if key in memory or key in crashed:
                    verdict += (" (STALE LISTING: listed as "
                                f"{'memory' if key in memory else 'crashed'})")
                    if key in memory:
                        stale.append(key)
            print(f"{m['name']}: timed out after {secs:.0f} s -> {verdict}")
            continue
        if g:
            verdict = "caught"
            n_caught += 1
            if listed_as:
                verdict = f"caught (STALE LISTING: listed as {listed_as})"
                if listed_as != "crashed":
                    stale.append(key)
        elif key in equivalent:
            verdict = f"survives (equivalent: {equivalent[key]})"
        elif key in required:
            r = required[key]
            verdict = (f"survives (required by {', '.join(r['statements'])}: {r['hypothesis']})")
        else:
            verdict = "SURVIVES"
            survivors.append(key)
            if key in inconclusive or key in memory or key in crashed:
                verdict += (" (STALE LISTING: listed as "
                            f"{'inconclusive' if key in inconclusive else 'memory' if key in memory else 'crashed'})")
                if key not in crashed:
                    stale.append(key)
        if not g:
            survived.append(key)
        print(f"{m['name']}: {g} #guard failures, {o} other errors -> {verdict}")
    stale = list(dict.fromkeys(stale))  # a key listed as crashed is counted once (rule 14)
    n_eq = sum(1 for k in survived if k in equivalent)
    n_req = sum(1 for k in survived if k in required)
    print(f"summary: {n_caught} caught, {n_eq} equivalent, {n_req} required by a statement, "
          f"{len(survivors)} unexplained survivors {survivors}, {len(stale)} stale listings {stale}, "
          f"{len(t_caught)} caught by a timeout {t_caught}, {len(inc_listed)} listed inconclusive "
          f"{inc_listed}, {len(inc_unlisted)} unlisted inconclusive {inc_unlisted}, "
          f"{len(mem_listed)} listed memory {mem_listed}, {len(mem_unlisted)} unlisted memory "
          f"{mem_unlisted}, {len(crash_listed)} listed crashed {crash_listed}, "
          f"{len(crash_unlisted)} unlisted crashed {crash_unlisted}")
    rc = 2 if bad else (1 if survivors or inc_unlisted or mem_unlisted or crash_unlisted else 0)
    prop_mutants = spec.get("prop_mutants", [])
    if prop_mutants:
        prc, pstale, pt_caught = proofs_on(spec, raw, tests, run, limit, cap, memory, crashed)
        rc = max(rc, prc)
        stale += [f"prop_survivors:{k}" for k in pstale]
        t_caught += [f"prop:{k}" for k in pt_caught]
    if t_caught:
        print(f"WARNING: {len(t_caught)} mutants caught only by a timeout {t_caught}: add a "
              f"value-level #guard that reaches each (as ADR 0039's XM20 fix did); exit status "
              f"unchanged")
    if stale or orphans:
        print(f"WARNING: {len(stale)} stale listings {stale} (listed but caught), "
              f"{len(orphans)} orphan listings {orphans} (no such mutant)"
              + (" (--strict-listings: exit status at least 1)" if strict else ""))
        if strict:
            rc = max(rc, 1)
    return rc


def proofs_on(spec, raw, tests, run, limit, cap, memory, crashed):
    """Rule 8: Prop-definition mutants with every proof kept; caught iff the compile fails.
    `raw`: the draft text (rule 10) with its proofs. Timeouts as in rule 11, the memory cap as in
    rule 13 (`memory`: the spec's listing, shared with the executable phase), crashes as in rule 14
    (`crashed`, likewise shared)."""
    listed = spec.get("prop_survivors", {})
    inconclusive = spec.get("prop_inconclusive", {})
    g, o, base_secs, stop, base_peak, crash = run("BASE-PROPS", raw + "\n" + tests)
    if stop == "crash":
        print(f"BASE (proofs on): crashed (exit {crash[0]}) after {base_secs:.0f} s: stop (exit 2)")
        print_crash_tail(crash)
        return 2, [], []
    if stop == "timeout":
        print(f"BASE (proofs on): timed out after {base_secs:.0f} s: stop (exit 2)")
        return 2, [], []
    if stop == "memory":
        print(f"BASE (proofs on): hit the {cap} MB memory cap (peak {base_peak:.0f} MB) after "
              f"{base_secs:.0f} s: stop (exit 2)")
        return 2, [], []
    print(f"BASE (proofs on): {g} #guard failures, {o} other errors ({base_secs:.1f} s, peak "
          f"{base_peak:.0f} MB)")
    if base_peak > cap / 2:
        print(f"WARNING: BASE (proofs on)'s peak {base_peak:.0f} MB is over half the {cap} MB "
              f"memory cap")
    if g or o:
        print("BASE (proofs on) is not clean: stop (exit 2)")
        return 2, [], []
    bad, unexplained, n_caught, n_listed, stale = False, [], 0, 0, []
    t_caught, inc_listed, inc_unlisted = [], [], []
    mem_listed, mem_unlisted = [], []
    crash_listed, crash_unlisted = [], []
    for m in spec["prop_mutants"]:
        key = m["name"].split()[0]
        if raw.count(m["old"]) != 1:
            print(f"{m['name']}: PATTERN COUNT {raw.count(m['old'])} (harness error)")
            bad = True
            continue
        mutated = raw.replace(m["old"], m["new"])
        g, o, secs, stop, peak, crash = run(key, mutated + "\n" + tests)
        listed_as = ("prop_survivor" if key in listed else
                     "prop_inconclusive" if key in inconclusive else
                     "memory" if key in memory else
                     "crashed" if key in crashed else None)
        if stop == "crash":
            other = listed_as if listed_as != "crashed" else None
            verdict, is_listed = crash_verdict(key, crashed, crash, other)
            (crash_listed if is_listed else crash_unlisted).append(key)
            if other:
                stale.append(key)
            print(f"{m['name']}: crashed after {secs:.0f} s -> {verdict}")
            print_crash_tail(crash)
            continue
        if key in crashed:  # rule 14 via rule 9: listed as crashed, but it did not crash
            stale.append(key)
        if stop == "memory":
            other = listed_as if listed_as != "memory" else None
            verdict, is_listed = memory_verdict(key, memory, cap, peak, secs, other)
            (mem_listed if is_listed else mem_unlisted).append(key)
            if other and other != "crashed":
                stale.append(key)
            print(f"{m['name']}: -> {verdict}")
            continue
        if stop == "timeout":
            kind, why = timeout_kind(run, key, mutated, base_secs, limit)
            if kind == "caught":
                verdict = f"caught (proofs on) (timeout: {why})"
                n_caught += 1
                t_caught.append(key)
                if listed_as:
                    verdict += f" (STALE LISTING: listed as {listed_as})"
                    stale.append(key)
            elif key in inconclusive:
                verdict = f"inconclusive (timeout: {why}) (listed: {inconclusive[key]})"
                inc_listed.append(key)
            else:
                verdict = f"INCONCLUSIVE (timeout: {why})"
                inc_unlisted.append(key)
                if key in memory:
                    verdict += " (STALE LISTING: listed as memory)"
                    stale.append(key)
            print(f"{m['name']}: timed out after {secs:.0f} s -> {verdict}")
            continue
        if g or o:
            verdict = "caught (proofs on)"
            n_caught += 1
            if listed_as:
                verdict = f"caught (proofs on) (STALE LISTING: listed as {listed_as})"
                stale.append(key)
        elif key in listed:
            verdict = f"survives (listed: {listed[key]})"
            n_listed += 1
        else:
            verdict = "SURVIVES"
            unexplained.append(key)
            if key in inconclusive or key in memory or key in crashed:
                verdict += (" (STALE LISTING: listed as "
                            f"{'prop_inconclusive' if key in inconclusive else 'memory' if key in memory else 'crashed'})")
                stale.append(key)
        print(f"{m['name']}: {g} #guard failures, {o} other errors -> {verdict}")
    stale = list(dict.fromkeys(stale))  # a key listed as crashed is counted once (rule 14)
    print(f"proofs-on summary: {n_caught} caught, {n_listed} listed survivors, "
          f"{len(unexplained)} unexplained survivors {unexplained}, {len(stale)} stale listings {stale}, "
          f"{len(t_caught)} caught by a timeout {t_caught}, {len(inc_listed)} listed inconclusive "
          f"{inc_listed}, {len(inc_unlisted)} unlisted inconclusive {inc_unlisted}, "
          f"{len(mem_listed)} listed memory {mem_listed}, {len(mem_unlisted)} unlisted memory "
          f"{mem_unlisted}, {len(crash_listed)} listed crashed {crash_listed}, "
          f"{len(crash_unlisted)} unlisted crashed {crash_unlisted}")
    if bad:
        return 2, stale, t_caught
    return (1 if unexplained or inc_unlisted or mem_unlisted or crash_unlisted else 0), stale, t_caught


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
