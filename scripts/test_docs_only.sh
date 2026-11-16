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
fails=0
D=scripts/ci_local/docs_only.sh

# mkcommit EDIT...: HEAD's tree with edits "add:PATH" (new content), "rm:PATH", "mv:OLD:NEW"
mkcommit() {
  local idx="$T/index" e blob tree n=0
  GIT_INDEX_FILE=$idx git read-tree HEAD
  for e in "$@"; do
    n=$((n + 1))
    case "$e" in
      add:*) blob=$(printf 'docs_only self-test %s\n' "$n" | git hash-object -w --stdin)
             GIT_INDEX_FILE=$idx git update-index --add --cacheinfo "100644,$blob,${e#add:}" ;;
      rm:*) GIT_INDEX_FILE=$idx git update-index --force-remove "${e#rm:}" ;;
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
    ("scripts/check_lemma_map.py", "notes"): "--map default ROOT/notes/lemma-map.md: in READ_BY_CHECKS",
    ("scripts/check_lemma_map.py", "lemma-map.md"): "same",
    ("scripts/test_check_lemma_map.py", "good.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "bad.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "stmt.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_lemma_map.py", "warn.md"): "fixture file in a ~/scratch temp dir",
    ("scripts/test_check_failure_sites.py", ".md"): "fixture ADR in ~/scratch/test_check_failure_sites",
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
    ('scripts/run_route_corpus.py', '{imports}\n\n/-!\n# The compiled routed check (ADR 0017 T3; lead, 2026-11-11)\n\n{gen}\n\n`routecheck` runs, compiled, the routed answers that are too slow for `Test/` under `#eval`:\nSq\'s {n_sq} slow routed entries on `tag2 (routeExpr2 pr pr2 e)` and ADR 0014 R3\'s 4 on\n`tagR (routeExpr pr e)` ({total} checks). Each computes the routed answer and compares it with the\nrecorded one. It is evaluated code, like `#guard`, compiled to native code instead of interpreted:\nthe same definitions, not a kernel proof. Local CI runs it (`scripts/ci_local/routecheck.sh`) when a\nmerge touches the routed code or this data, and always before a release tag.\n\nUsage:\n- `routecheck [--jobs N]`: every check, `N` at a time; exit 0 iff all {total} run and match.\n- `routecheck --only ID`, `--limit K`: a subset (then the count is not checked).\n- `routecheck --wrong ...`: **negative control** (CLAUDE.md rule 9). Each selected check is compared\n  with a deliberately wrong expectation; exit 0 iff at least one is selected and every one FAILS.\n\nOutput: one line per check, `PASS|FAIL <id>: got <answer>, expected <answer> (<ms> ms)`, then\n`routecheck: N checks, P pass, F fail, J jobs, T ms`.\n-/\n\nset_option compiler.extract_closed false\n\nnamespace RouteCheck\n\n/-- The number of checks the data holds (written by the generator). -/\ndef expectedTotal : Nat := {total}\n\n/-- One check: compute, compare, print a line. -/\ndef runOne (c : Check) (wrong : Bool) : IO Bool := do\n  let t0 ← IO.monoMsNow\n  let got := c.run ()\n  let want := if wrong then c.wrong else c.expected\n  let ok := got == want\n  IO.println s!"{{if ok then "PASS" else "FAIL"}} {{c.id}}: got {{got}}, expected {{want}} ({{(← IO.monoMsNow) - t0}} ms)"\n  (← IO.getStdout).flush\n  return ok\n\ndef argVal (args : List String) (flag : String) : Option String :=\n  match args.dropWhile (· != flag) with | _ :: v :: _ => some v | _ => none\n\nend RouteCheck\n\nopen RouteCheck in\ndef main (args : List String) : IO UInt32 := do\n  let wrong := args.contains "--wrong"\n  let only := argVal args "--only"\n  let limit := (argVal args "--limit").bind String.toNat?\n  let jobs := max 1 (((argVal args "--jobs").bind String.toNat?).getD 1)\n  let all : Array Check := {alls}\n  if only.isNone && limit.isNone && all.size != expectedTotal then\n    IO.eprintln s!"routecheck: the data holds {{all.size}} checks, expected {{expectedTotal}}"\n    return 2\n  let sel0 := all.filter fun c => only.all (· == c.id)\n  let sel := match limit with | some k => sel0.extract 0 k | none => sel0\n  if sel.isEmpty then\n    IO.eprintln "routecheck: no check selected"\n    return 2\n  let t0 ← IO.monoMsNow\n  -- `jobs` dedicated threads; thread k takes the checks i with i % jobs = k\n  let tasks ← (List.range jobs).mapM fun k => IO.asTask (prio := .dedicated) do\n    let mut res : Array Bool := #[]\n    for h : i in [0:sel.size] do\n      if i % jobs == k then\n        res := res.push (← runOne (sel[i]\'h.upper) wrong)\n    return res\n  let mut pass := 0\n  let mut fail := 0\n  let mut done := 0\n  for t in tasks do\n    match ← IO.wait t with\n    | .ok rs =>\n      done := done + rs.size\n      for r in rs do if r then pass := pass + 1 else fail := fail + 1\n    | .error e => IO.eprintln s!"routecheck: a worker failed: {{e}}"\n  let ran := done == sel.size\n  IO.println s!"routecheck: {{sel.size}} checks, {{pass}} pass, {{fail}} fail, {{jobs}} jobs, {{(← IO.monoMsNow) - t0}} ms{{if wrong then " (--wrong: every check must FAIL)" else ""}}{{if ran then "" else s!"; only {{done}} ran"}}"\n  if !ran then return 1\n  return if wrong then (if pass == 0 && fail == sel.size then 0 else 1)\n    else (if fail == 0 && pass == sel.size then 0 else 1)\n'):
        "the template of the generated Scripts/RouteCheck.lean; its 'CLAUDE.md rule 9' is a citation",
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
