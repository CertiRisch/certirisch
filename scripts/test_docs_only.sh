#!/bin/bash
# Self-test of scripts/ci_local/docs_only.sh (run: scripts/test_docs_only.sh).
#
# 1. Classification, on synthetic commits made with git plumbing from HEAD (a temporary index; no
#    working tree, branch or ref changes): positive controls (documentation changes, an empty
#    diff) and negative controls, among them forgeries built to look like documentation: a file
#    a check reads (notes/lemma-map.md), Markdown below the root, look-alike directories, a
#    rename out of Risch/ into notes/, a file name containing a newline followed by "notes/…",
#    and a failing `git diff` (a bad commit argument).
# 2. Tripwire for READ_BY_CHECKS: in every script CI runs (named in ci.yml's steps or by the
#    kernel-examples step, followed through the scripts they call or import), each string that
#    mentions a documentation path (Python string constants other than docstrings; shell code
#    outside comments) must be in ALLOWED below, with a reason. A new one fails until it is
#    checked, and the file it reads is added to READ_BY_CHECKS if a check reads it.
# 3. The tracer's control: scripts/ci_local/trace_reads.py --only-inject must report a notes file
#    that a child process opens from another directory.
set -u
cd "$(dirname "$(readlink -f "$0")")/.."
mkdir -p "$HOME/scratch"
T=$(mktemp -d "$HOME/scratch/test_docs_only.XXXXXX")
# standing cleanup rule 2 (lead, 2026-12-20): the work dir goes on every exit, an interrupt included,
# unless the run ends with failures (T_KEEP=1), which keep it for diagnosis (scripts/scratch_sweep.sh
# removes it after 3 days)
T_KEEP=0
t_cleanup() { if [ "${T_KEEP:-0}" = 1 ]; then echo "$(basename "$0") failed, $(date -Is)" >"$T/.selftest-failed" 2>/dev/null; else rm -rf "$T"; fi; }
trap t_cleanup EXIT
trap 'exit 143' TERM
trap 'exit 130' INT
trap 'exit 129' HUP
fails=0
D=scripts/ci_local/docs_only.sh

# mkcommit EDIT...: HEAD's tree with edits "add:PATH" (new content), "rm:PATH", "mv:OLD:NEW",
# "addc:PATH=CONTENT" (that content)
mkcommit() {
  local idx="$T/index" e blob tree n=0
  GIT_INDEX_FILE=$idx git read-tree HEAD
  for e in "$@"; do
    n=$((n + 1))
    case "$e" in
      add:*) blob=$(printf 'docs_only self-test %s\n' "$n" | git hash-object -w --stdin)
             GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$blob,${e#add:}" ;;
      rm:*) GIT_INDEX_FILE=$idx git update-index --force-remove "${e#rm:}" ;;
      addc:*) e=${e#addc:}; blob=$(printf '%s\n' "${e#*=}" | git hash-object -w --stdin)
              GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$blob,${e%%=*}" ;;
      mv:*) local old=${e#mv:}; old=${old%%:*}; local new=${e##*:}
            blob=$(git rev-parse "HEAD:$old")
            GIT_INDEX_FILE=$idx git update-index --force-remove "$old"
            GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$blob,$new" ;;
    esac
  done
  tree=$(GIT_INDEX_FILE=$idx git write-tree); rm -f "$idx"
  GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=none GIT_AUTHOR_DATE='2026-01-01T00:00:00Z' \
  GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=none GIT_COMMITTER_DATE='2026-01-01T00:00:00Z' \
    git commit-tree "$tree" -p HEAD -m "docs_only self-test"
}

# expect NAME WANT_RC EDIT...
expect() {
  local name=$1 want=$2 sha out rc
  shift 2
  sha=$(mkcommit "$@")
  out=$("$D" HEAD "$sha" 2>&1); rc=$?
  if [ "$rc" -eq "$want" ]; then echo "ok   $name (exit $rc)"
  else echo "FAIL $name: exit $rc, wanted $want: $out"; fails=$((fails + 1)); fi
}

# --- positive controls: documentation only
expect notes-new 0 add:notes/selftest-new.md
expect notes-adr 0 add:notes/decisions/0005-phase3-design.md
expect notes-ci-run-record 0 add:notes/ci-runs/0000000000000000000000000000000000000000.md
expect bibliography 0 add:bibliography/README.md
expect root-md 0 add:README.md
expect root-md-claude 0 add:CLAUDE.md
expect sources-manifest 0 add:sources/SOURCES.md
expect notes-deleted 0 rm:notes/ci-local.md
expect notes-newline-name 0 $'add:notes/we\nird.md'
expect empty-diff 0

# --- negative controls
expect lemma-map 1 add:notes/lemma-map.md
expect lemma-map-deleted 1 rm:notes/lemma-map.md
expect md-below-root 1 add:Risch/README.md
expect lean 1 add:Risch/Examples/Positive.lean
expect workflow 1 add:.github/workflows/ci.yml
expect script 1 add:scripts/check_lemma_map.py
expect mixed 1 add:notes/selftest-new.md add:Test/Axioms.lean
expect rename-into-notes 1 mv:Risch/Examples/Positive.lean:notes/Positive.lean
expect lookalike-dir 1 add:notesX/a.md
expect lookalike-case 1 add:Notes/a.md
expect lookalike-prefix 1 add:scripts/notes/a.md
expect root-non-md 1 add:notes.lean
expect md-suffix-only 1 add:README.md.lean
# notes/known-debt.md (lead, 2026-12-17): documentation, but its new version must pass
# scripts/check_known_debt.py: a dated ID appended passes; a numbered entry above 55, or an ID twice, needs CI
KD0=$(git show HEAD:notes/known-debt.md)
expect known-debt-new-id 0 "addc:notes/known-debt.md=$KD0

## 2026-12-17-docs-only-selftest. A dated entry

- **What:** x."
expect known-debt-number-56 1 "addc:notes/known-debt.md=$KD0

## 56. The next number

- **What:** x."
expect known-debt-id-twice 1 "addc:notes/known-debt.md=$KD0

## 2026-12-17-twice. One

## 2026-12-17-twice. Two"
expect known-debt-deleted 0 rm:notes/known-debt.md
# sources/: only the manifest itself is documentation
expect sources-pdf 1 add:sources/risch1969.pdf
expect sources-other-md 1 add:sources/NOTES.md
expect sources-manifest-case 1 add:sources/sources.md
expect sources-manifest-suffix 1 add:sources/SOURCES.md.lean
expect sources-manifest-below 1 add:sources/x/SOURCES.md
expect sources-manifest-elsewhere 1 add:Risch/sources/SOURCES.md
expect sources-manifest-and-code 1 add:sources/SOURCES.md add:sources/sympy-1.14.0-test_rationaltools.py
# a newline in a name: line-based parsing would see "Risch/a" and "notes/b.md" (or only the latter)
expect newline-forgery 1 $'add:Risch/a\nnotes/b.md'
# looks like it escapes, but is a file in notes/: a directory literally named "a<newline>.."
expect newline-dotdot-stays-in-notes 0 $'add:notes/a\n../Risch/b.lean'

# --- usage errors, and a failing diff, are errors, never "docs-only"
for args in "HEAD" "HEAD no-such-commit-xyz" "no-such-commit-xyz HEAD"; do
  # shellcheck disable=SC2086
  "$D" $args >/dev/null 2>&1; rc=$?
  if [ "$rc" -eq 2 ]; then echo "ok   usage '$args' (exit 2)"
  else echo "FAIL usage '$args': exit $rc"; fails=$((fails + 1)); fi
done

# --- 2. tripwire
python3 - <<'EOF' || fails=$((fails + 1))
import ast, re, sys
from pathlib import Path

# (file, literal) -> reason. A literal is a Python string constant or a shell code line.
ALLOWED = {
    # scripts/run_g0qrubialg.py became CI-reachable through scripts/test_rubi_no_result.py (gate host phase,
    # lead 2026-12-20), which imports only its rubi_expected: neither string is read on that path
    ("scripts/run_g0qrubialg.py", "G0Q_RUBIALG_RESULTS.md"):
        "RESULTS_MD, corpus/G0Q_RUBIALG_RESULTS.md: written only with --write (write_md), never read; "
        "corpus/ is not documentation",
    ("scripts/run_g0qrubialg.py", "Generated by `scripts/run_g0qrubialg.py --write`; do not edit by hand. Source: "
        "`sources/rubi-algebraic/` (MIT, `sources/SOURCES.md`). Lean checks: `Test/G0RubiAlg*.lean`, one "
        "`#guard` per answered entry on Rubi's answer."):
        "the header line write_md writes into corpus/G0Q_RUBIALG_RESULTS.md (with --write only); names "
        "sources/SOURCES.md as text, never opens it",
    ("scripts/check_lemma_map.py", "notes"): "--map default ROOT/notes/lemma-map.md: in READ_BY_CHECKS",
    ("scripts/check_lemma_map.py", "lemma-map.md"): "same",
    ("scripts/test_check_lemma_map.py", "good.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "bad.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "stmt.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "warn.md"): "fixture file in a ~/scratch temp dir",
    # ADR-scoped lemma-map IDs and the union merge (lead, 2026-11-16)
    ("scripts/check_lemma_map.py", "[0-9][0-9][0-9][0-9]-*.md"):
        "check 7 globs notes/decisions for ADR file names only (does ADR NNNN exist), never contents: "
        "editing an ADR cannot change the verdict; ADRs are never renamed or deleted",
    ("scripts/check_lemma_map.py", "RESERVED.md"):
        "check 7 reads notes/decisions/RESERVED.md's first column (reserved ADR numbers; lead, "
        "2026-11-16). It only widens what check 7 accepts: adding a reservation (a docs-only merge) "
        "cannot fail it; removing one could, but reservations are never removed (their status "
        "changes, RESERVED.md's own rule)",
    ("scripts/test_check_lemma_map.py", "RESERVED.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/check_lemma_map.py", "notes/lemma-map-README.md"):
        "named in error messages only (where the map's prose and rules live); not read",
    ("scripts/test_check_lemma_map.py", "0030-x.md"): "fixture ADR file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "good7.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_lemma_map_merge.sh", "M=notes/lemma-map.md"):
        "the map's path in scratch repositories and the .gitattributes line it checks; the real map is "
        "in READ_BY_CHECKS",
    ("scripts/test_lemma_map_merge.sh", 'for a in 0030-x 0031-y; do echo fixture >"$T/fx/decisions/$a.md"; done'):
        "fixture ADR files in a ~/scratch temp dir",
    ("scripts/test_check_failure_sites.py", ".md"): "fixture ADR in ~/scratch/test_check_failure_sites",
    # T1's data-driven watch list (ADR 0057 amendment D, D-7; lead, 2026-11-24)
    ("scripts/t1_watch.py", "notes/ci-runs"):
        "the default record directory of T1's reader, a build tool run by hand at T1 steps; in CI only "
        "its self-test runs it, on fixture records in a temp dir, so no gate verdict reads a record",
    ("scripts/t1_watch.py", "*.md"): "the glob for record files in the reader's directory (above)",
    ("scripts/test_t1_watch.py", "a.md"): "fixture record in a temp dir",
    ("scripts/test_t1_watch.py", "b.md"): "fixture record in a temp dir",
    ("scripts/test_t1_watch.py", "c.md"): "fixture record in a temp dir",
    ("scripts/test_extract_subagent_report.py", "note.md"): "fixture in ~/scratch/test_extract_subagent_report",
    ("scripts/test_extract_subagent_report.py", "REPORT.md"): "fixture in ~/scratch/test_extract_subagent_report",
    ("scripts/test_extract_subagent_report.py", "no-note.md"): "fixture in ~/scratch/test_extract_subagent_report",
    ("scripts/test_extract_subagent_report.py", "/x/REPORT.md"): "a path inside a fake transcript, not opened",
    # the corpus runners and their imports, in CI's set since the gate-lock self-test probes each
    # runner's --no-lock decision (lead, 2026-11-14: checked to be labels or outputs, not reads)
    ('scripts/make_expcorpus.py', 'PLAN.md Phase 3 exit example (Test/Kernel/ExitExamples.lean)'):
        'a provenance label stored in corpus entries (`source=`), not a path opened',
    ('scripts/make_expcorpus.py', 'hand-written edge case (PLAN.md §6, Corpus)'):
        'a provenance label stored in corpus entries, not a path opened',
    ('scripts/proclimit.py', '; the times in this run are not measurements (CLAUDE.md rule 12)'):
        "a label in gate_lock's --no-lock message (stderr), not a path opened",
    ('scripts/run_expcorpus.py', 'EXPLOG_TRIAGE.md'):
        'output written under corpus/',
    ('scripts/run_expr_corpus.py', 'EXPLOG_EXPR.md'):
        'output written under corpus/',
    ('scripts/run_g0fcorpus.py', 'G0F_RESULTS.md'):
        'output written under corpus/',
    ('scripts/run_hypcorpus.py', "Generated by `scripts/run_hypcorpus.py --write` from `sources/rubi-algebraic/` (MIT; `sources/SOURCES.md`); the Lean checks are `Test/HypCorpus1.lean`–`Test/HypCorpus5.lean`. Every answer below is Lean's (`rischHyp` with the producer's certificate); `notElementary` is proved (`rischHyp_sound`), where Rubi's special-function answer only presumes it."):
        'the header text written into corpus/HYP_RESULTS.md; cites sources/SOURCES.md, does not open it',
    ('scripts/run_hypcorpus.py', 'HYP_RESULTS.md'):
        'output: run_hypcorpus.py --write writes corpus/HYP_RESULTS.md (corpus/ is not documentation)',
    ('scripts/run_route_corpus.py', 'ROUTE2_CONSERVATIVITY.md'):
        'output written under corpus/',
    ('scripts/run_route_corpus.py', 'ROUTE_HYP_RESULTS.md'):
        'output written under corpus/',
    ('scripts/run_route_corpus.py', 'ROUTE_RESULTS.md'):
        'output written under corpus/',
    ('scripts/run_route_corpus.py', '_RESULTS.md'):
        'suffix of corpus/ROUTE2_<STEM>_RESULTS.md, an output written under corpus/',
    ('scripts/run_norm_route_corpus.py', 'ROUTE_NORM_RESULTS.md'):
        'output written under corpus/ (ADR 0024 N4; its gate-lock probe added 2026-11-14)',
    ('scripts/run_trig_route_corpus.py', 'ROUTE_TRIG_RESULTS.md'):
        'output written under corpus/ (imported by run_norm_route_corpus.py)',
    ('scripts/trig_frontend.py', 'notes'):
        "a JSON key of a translation result record (`\"notes\": notes`), not a path",
    ('scripts/run_sqcorpus.py', 'SQ_RESULTS.md'):
        'output written under corpus/',
    ('scripts/run_sqcorpus.py', 'and corpus/sq_results.json, corpus/SQ_RESULTS.md'):
        'a printed message naming its corpus/ outputs',
    # ADR 0026's const_frontend.py and its compiled-runs self-test, in CI's set since 2026-11-17 (lead)
    ('scripts/const_frontend.py', 'CONST_RESULTS.md'):
        'the corpus record corpus/CONST_RESULTS.md: written by run/render, and read back by render and test_const_frontend.py (ADR 0026; lead, 2026-11-17). corpus/ is not documentation, so a docs-only merge cannot change it',
    ('scripts/const_frontend.py', "`\nfrom `corpus/const_entries.json` (the untrusted witnesses: `G` is Rubi's antiderivative, `x₀` the\nproducer's sample point; `const_frontend.py produce`). Each answer is `Risch.Const.integrateC e G x₀`,\nrun interpreted in Lean. An `integral` answer means (ADR 0026, KC3 and KC8, proved):\n**`e = G′` wherever `G`'s conditions hold, including the certified interval around `x₀`**. The\nsample point `x₀`, the radius `2^-p` and the precision `p` are printed on each line. The witness\nchooses the interval and the branch (decision 10). Correctness runs (CLAUDE.md rule 12): no gate\nlock, `nice 19`; the times are not measurements.\n\n"):
        'the header text written into corpus/CONST_RESULTS.md; cites CLAUDE.md rule 12, does not open it',
    ('scripts/test_const_frontend.py', 'committed CONST_RESULTS.md = render(its interpreted table, const_compiled.json)'):
        'a check label printed by the self-test; it reads corpus/CONST_RESULTS.md (not documentation)',
    ('scripts/test_const_frontend.py', 'R.md'):
        'fixture output file in a ~/scratch temp dir',
}
DOC = re.compile(r'(^|[^A-Za-z0-9_])(notes|bibliography)(/|$)|\.md\b')
SCRIPT = re.compile(r'[A-Za-z0-9_./-]*?([A-Za-z0-9_-]+\.(?:py|sh))\b')
HAVE = {p.name: str(p) for p in Path("scripts").glob("*.py")} | \
       {p.name: str(p) for p in Path("scripts").glob("*.sh")}


def py_strings(text):
    """String constants of a Python file, docstrings excluded."""
    tree = ast.parse(text)
    docs = {id(n.body[0].value) for n in ast.walk(tree)
            if isinstance(n, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
            and n.body and isinstance(n.body[0], ast.Expr) and isinstance(n.body[0].value, ast.Constant)}
    return [n.value for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs]


def sh_code(text):
    """Code lines of a shell script, comments dropped."""
    return ["" if l.lstrip().startswith("#") else l.split(" #")[0] for l in text.splitlines()]


def code_of(f):
    text = Path(f).read_text()
    return py_strings(text) if f.endswith(".py") else sh_code(text)


def refs(f):
    """scripts/ files that f's code names (by file name) or imports."""
    out = set()
    for piece in code_of(f):
        for m in SCRIPT.finditer(piece):
            if m.group(1) in HAVE:
                out.add(HAVE[m.group(1)])
    if f.endswith(".py"):
        for m in re.finditer(r'^\s*(?:import|from)\s+([A-Za-z0-9_]+)', Path(f).read_text(), re.M):
            if f"{m.group(1)}.py" in HAVE:
                out.add(HAVE[f"{m.group(1)}.py"])
    return out


# scripts CI runs: named in the code of ci.yml's run steps, plus run_tests.py (ci_local's
# kernel-examples step), and the scripts their code names or imports, transitively
import yaml
wf = yaml.safe_load(Path(".github/workflows/ci.yml").read_text())
todo = {"scripts/run_tests.py"}
for step in wf["jobs"]["build"]["steps"]:
    for piece in sh_code(step.get("run", "")):
        for m in SCRIPT.finditer(piece):
            if m.group(1) in HAVE:
                todo.add(HAVE[m.group(1)])
seen = set()
while todo:
    f = todo.pop()
    if f not in seen:
        seen.add(f)
        todo |= refs(f) - seen

found = set()
for f in sorted(seen):
    for piece in code_of(f):
        if DOC.search(piece):
            found.add((f, piece.strip() if not f.endswith(".py") else piece))
new = sorted(found - set(ALLOWED))
stale = sorted(set(ALLOWED) - found)
for f, lit in new:
    print(f"FAIL tripwire: {f} mentions a documentation path: {lit[:100]!r}")
for f, lit in stale:
    print(f"FAIL tripwire: stale allowance {f}: {lit!r}")
if new or stale:
    sys.exit(1)
print(f"ok   tripwire ({len(seen)} CI scripts: {', '.join(sorted(Path(x).name for x in seen))}; {len(found)} allowed mentions)")
EOF

# --- 3. the tracer's control
out=$(python3 scripts/ci_local/trace_reads.py --only-inject \
  '(cd scripts && python3 -c "open(\"../notes/ci-local.md\").read()")' 2>&1)
if grep -q "union: \['notes/ci-local.md'\]" <<<"$out"; then echo "ok   tracer sees a read from another directory"
else echo "FAIL tracer control: $out"; fails=$((fails + 1)); fi

rm -rf "$T"
if [ "$fails" -eq 0 ]; then echo "test_docs_only: all cases ok"; else echo "test_docs_only: $fails failed"; exit 1; fi
