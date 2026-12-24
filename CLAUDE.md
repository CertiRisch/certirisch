# CLAUDE.md

Instructions for Claude Code working in this repository. Read this first,
then `PLAN.md`. This file holds the rules; `PLAN.md` holds the roadmap.

## Project

A Lean 4 / Mathlib formalization of the Risch algorithm, starting with
rational integration and then transcendental exp/log towers over a field with
decidable constants. Scope and non-goals: `README.md` (the v2.0 README is `notes/README-v2.0.md`), `PLAN.md` §2,
`notes/feasibility.md`.

## Commands

```bash
scripts/capped.sh 16384 -- lake build    # full build; must be green before any commit (rule 18's cap)
scripts/capped.sh 16384 -- lake build Risch.Rational.Derivation   # build one module while iterating
scripts/capped.sh 16384 -- lake env lean -DautoImplicit=false path/to/File.lean   # one file (autoImplicit off, as the lakefile)
scripts/check_axioms.sh             # axiom audit
python3 scripts/check_imports.py    # every Risch/*.lean imported from Risch.lean
python3 scripts/check_lemma_map.py  # every `proved` lemma-map row names audited declarations
python3 scripts/extract_subagent_report.py <agent-…jsonl> --compare <note>  # sub-agent report copy (rule 10)
scripts/fullsuite.sh                # full local suite (JOBS=N for the parallel test phase)
python3 scripts/run_tests.py        # just the Test/*.lean files: parallel, then timing-sensitive ones
scripts/ci_local.sh <commit>        # local CI, the merge gate: ci.yml's steps + kernel examples in Podman; record in notes/ci-runs/
scripts/ci_local/docs_only.sh A B   # is A..B documentation-only (no local-CI record needed)?
scripts/ci_local/sync_build.sh WT  # copy main's .lake/build into worktree WT (rule 21's checks first); see rule 21
```

Single-file checks of tests and drafts run with `-DautoImplicit=false`, matching the lakefile:
plain `lake env lean` turns auto-bound names on, so a file can pass it and fail `lake build` (lead,
2026-11-30, after an auto-bound `inp` in ADR 0058 part B's B1).

Every `.lean` file under `Risch/` must be imported (directly or transitively)
from `Risch.lean`, so `lake build` and CI cover it.

The Lean toolchain, Mathlib and CompPoly are pinned (`lean-toolchain`,
`lakefile.toml`, `lake-manifest.json`; currently Mathlib v4.35.0 and CompPoly
`9be21b0`). Never run `lake update` or change these files unless the human
explicitly asks. CompPoly pins Mathlib itself, so a Mathlib bump needs a
matching, re-audited CompPoly commit (ADR 0003 §2).

## Hard rules

1. **No invented names.** Before using any Mathlib lemma or definition,
   confirm it exists on the pinned version with `#check` or loogle. This
   applies to docs too: `notes/lemma-map.md` may mark something `mathlib` only
   with a name you have `#check`ed. The map is tables only (its rules and notes
   are in `notes/lemma-map-README.md`), merged with git's `union` driver; a new
   row's ID is `RISCH-<ADR>-<k>` (e.g. `RISCH-0030-7`), numbered by the ADR's
   own session, so sessions merging at once never collide (lead, 2026-11-16).
   When more than one session adds rows for the same ADR, each takes its `<k>`
   from a reservation first (lead, 2026-12-12): under
   `flock ~/scratch/lemma-map-ids.lock`, read the highest `<k>` for that ADR in
   `origin/main`'s `notes/lemma-map.md` (after `git fetch`) and in
   `~/scratch/lemma-map-ids.md`, then append one line there:
   `RISCH-<ADR>-<k1>..<k2>  <branch>  <date>`. Use only reserved IDs; unused
   ones are simply skipped (gaps are allowed, a repeated ID is not).
2. **No `sorry` on `main`.** Scratch work with `sorry` stays on a branch and is
   never reported as done.
3. **Axiom policy.** Declarations in `Risch/` may depend only on `propext`,
   `Classical.choice`, and `Quot.sound`. Anything else fails CI, including
   `sorryAx` and the axiom `native_decide` adds (on this toolchain, Lean
   4.35, an auxiliary axiom named `<decl>._native.native_decide.ax_…`, not
   `Lean.ofReduceBool`), unless the human has whitelisted that specific use.
4. **Small commits.** One definition or one theorem per commit, with a message
   saying what was proved and what was not.
5. **Report honestly.** Never mark a checkbox in `PLAN.md` done unless you ran
   the check that proves it. When summarizing work, say exactly which commands
   you ran and what they output.
6. **Respect read-only requests.** When asked for an audit or review, change
   no files. When asked for specific fixes, change only those; list anything
   else you notice instead of fixing it.
7. **Keep git clean.** New files you create get committed with the work that
   uses them. Don't leave work untracked. Push every branch to `origin` as
   soon as it has commits (backup), not only after merging.
   Creating the task's branch (in its own worktree, rule 13) is the first
   action of every task, before any edit.
   Commit with explicit paths (`git commit -- <paths>`); never
   `git commit -a`. Why: twice in one task (2026-11-07) a commit swept in
   unrelated changes, once through `-a` and once through files already staged
   by `git checkout <rev> -- <paths>`.
   Never `git push --force`. Rewriting pushed history needs
   `--force-with-lease` and the lead's sign-off (lead, 2026-11-14). Why:
   on 2026-11-13 a backup push written as a force-push of `gc-g1a`
   overwrote `spike/general-curves` for about a minute (restored at
   `6bb2a36`; nothing lost).
8. Scratch files go in ~/scratch, not /tmp (/tmp is a tmpfs on the main
   machine too, so it counts against memory). This is a personal machine
   that also runs the owner's workloads (Ollama, Lean jobs): memory limits
   are per job or relative to MemTotal, never an absolute system-wide
   figure.
9. Every validation step (checker, cross-check script, test harness)
   must include negative controls: deliberately wrong inputs that it
   is shown to reject.
9b. A checker's negative controls must include **adversarial
    forgeries**, not only perturbations of an honest certificate: inputs
    built to satisfy as many of the checked conditions as possible while
    the claim is false (degenerate data such as zero denominators or zero
    scale factors, evidence moved outside the range a check reads,
    non-canonical encodings such as trailing zeros). Each forgery found
    becomes a permanent test.
9c. **Witnesses, not instances.** Certificates and the inputs of algorithm
    stages carry only witnesses: solutions, Bézout and inconsistency
    vectors, checked oracle answers. They never carry problem instances.
    Checkers (and stages) compute every sub-problem from `f` and the
    witnesses, and each stage's soundness lemma holds for **any** witness
    that passes its checks (ADR 0005 §8; both P7.5 reviews found forgeries
    through author-chosen sub-instances).
    **Any output that cites or depends on a sub-problem** (certificates,
    `unknown` reasons, cited questions) must use sub-problems **computed
    by the run from `f` and from the checked answers the run has
    received**, never chosen by a producer outside a checker. "Computed
    from `f`" means by the specification program for `f` with the
    library's fixed oracle. Its statements must say so: the driver's
    body equations fix where each cited sub-problem comes from (ADR 0005
    P11.14–P11.15; review 3's fakes cited chosen questions and satisfied
    every weaker statement).
    - **Dependence on checked answers must be stated.** A statement
      about cited questions names the checked answers they may depend on
      (e.g. "a function of `f` and of the checked answers on the run's
      path", ADR 0034 S5 `cited_congr`). Where a stage receives a choice
      the mathematics leaves free (a basis, a solution, a normalization
      up to constants), that freedom is part of the statement, not
      hidden.
    - **Completeness and `unknown`-iff statements are invariant under
      the choice of correct answers.** Any statement that claims
      completeness, totality, or an iff for `unknown` (in the shape of
      `risch_unknown_iff`) must hold whichever **correct** answers
      (answers whose stated meaning holds; not necessarily checkable)
      the run's questions receive, and say so, in one of two forms:
      (a) **canonical checked answers:** the checker accepts at most one
      answer per question (e.g. a reduced row-echelon basis over the
      constants, a normalized log part, recomputation of a verified
      procedure); the statement is about the canonical checked answers,
      and the cited set is invariant under them (ADR 0034 S6
      `cited_invariant`); or (a′) **the ∀-choice form:** the statement
      is proved for every correct answer function (e.g. every correct,
      decisive oracle, as `runUW_int_iff_of_correct`), or is proved in
      the library as an instance of such a lemma (e.g.
      `risch_unknown_iff`: `runUW_trueOracle_int_iff` is proved from
      `runUW_int_iff_of_correct`, `4bcf2fe`). A statement whose
      conclusion mentions cited questions (e.g. `risch_unknown_local_iff`'s
      `q.Good`) also needs those questions computed by deterministic,
      verified procedures, or by canonical answers.
    - The provenance-body sign-off (under "Definitions need human
      sign-off") is unchanged: the type system enforces neither form.
    (Lead, 2026-11-16; the rule-9c audit and ADR 0034's reviews.)
9d. **Every run entry point has a guard on an unreduced input** (lead,
    2026-12-01): at least one `#guard` that runs it on an input with
    `num.length > C.n` (the same function as a reduced input, e.g. `t`
    added at `yⁿ` and `t·lowᵢ` at `yⁱ`) and checks the answer agrees with
    the reduced input's. Why: ADR 0058 part B's `rbBranch2` read `inp`
    instead of `red inp` for its residue pieces, and an unreduced copy of
    Rubi 1.3.2 #145 answered `notElementary` where the reduced input
    answers `integral` (found at B5, guard `Test/Adr58BB5Unreduced.lean`).
10. Independent review sessions change no repo files, unless the
    lead's brief asks the session to commit its review note (then it
    commits only that note, on the branch the brief names; lead,
    2026-12-08, after ADR 0062's top-level review did so). They work in
    ~/scratch/review-<topic>/ and write their final report to
    REPORT.md there, as well as printing it. The main session then
    copies the report verbatim into notes/reviews/ (or, when the
    reviewer committed the note, merges it), adding how each
    finding was resolved.
    - **Reviews that gate a sign-off or a release run as top-level
      sessions**, briefed by the lead, and write their own REPORT.md.
      (The harness refuses report files from sub-agents: 2026-11-04/05,
      six of six refused.) **For a top-level review, REPORT.md is the
      canonical copy**, not the session's chat summary: the note copies
      REPORT.md, and its provenance check compares REPORT.md with the
      reviewer's own writes of it in the transcript (2026-11-06: a
      reviewer printed only a summary while saying the report was
      printed).
    - **Sub-agent reviewers are for lighter checks only.** Their report
      is their final message (the `SubagentHandback` message). The main
      session saves it with `scripts/extract_subagent_report.py
      <transcript> -o ~/scratch/review-<topic>/REPORT.md`, copies it
      into the note unchanged (preamble lines included), and records in
      the note the output of `--compare <note>` (identical, or the diff).
11. Never use pkill or killall with a pattern. Kill processes only by
    PID, and only processes this session started: this is a personal
    machine that also runs the owner's workloads (Ollama, Lean jobs), and
    a loose pattern has already matched this session's own shell twice.
    - **A hook enforces this** (lead, 2026-11-11, after the fourth slip in
      two days): `.claude/settings.json` runs `scripts/hooks/no_pattern_kill.py`
      before every Bash command and refuses, in command position, `pkill` and
      `killall`; `pgrep` or `pidof` together with `kill`; `xargs … kill`; and
      `kill` with computed PIDs (`$(…)`, backticks). It also reads `bash -c`,
      `sh -c` and `eval` strings and heredocs fed to a shell. `kill <PID>`,
      `kill "$var"` and `kill -0` (no signal) are allowed. It is a guard
      against slips, not a sandbox: it does not follow `python3 -c` or
      script files. Its self-test, `scripts/test_no_pattern_kill.py`, is a
      gate step. Since 2026-11-15 it also refuses (R5, rule 13) `git checkout`
      or `git switch` to another commit: any target but a new branch
      (`-b`/`-B`, `-c`/`-C`) or `git checkout [HEAD] -- <paths>`.
      Since 2026-12-03 it also refuses (R6) a `while`/`until` loop that runs
      `pgrep -f` in its condition or body (lead, after a sub-agent's slip);
      `pgrep` run once before a `kill -0 "$pid"` loop stays allowed.
      Live-checked 2026-11-11 in a fresh session started from main (47c0bd5):
      `pgrep -f zz-no-such | xargs -r kill` was refused before running, citing
      R2 and R3.
    - **It is installed user-level too** (lead, 2026-11-15), so it reaches
      every session of this account and its sub-agents, including worktrees
      older than the hook: `~/.claude/settings.json` runs a copy of main's
      script, `~/.claude/hooks/no_pattern_kill.py`. **Refresh step:** after a
      merge that changes `scripts/hooks/no_pattern_kill.py`, run
      `python3 scripts/hooks/install_user_hook.py` (it fetches origin and
      copies `origin/main`'s script). Pre-flight checks the copy against
      `origin/main`'s script (`install_user_hook.py --check`) and fails, for
      every session's merge, until someone refreshes it. Self-test:
      `scripts/test_install_user_hook.py`.
      Live-checked 2026-11-15 after installing main's e59b79c copy (R1–R5):
      `pkill -0 -x zzNoSuchProc` (R1) and `git -C /nonexistent-zz checkout
      origin/main` (R5) were refused before running in a fresh `claude -p`
      session started in `wt-adr8` (no project-level hook), in a sub-agent
      that session started, and in an already-running session started in a
      worktree without the hook (no restart needed).
    - **Waiters wait on a specific PID**, captured when the waited-on
      process is started (`cmd & pid=$!`, or `pgrep` run once, its result
      checked, before the loop): `while kill -0 "$pid"; do sleep 15; done`.
      Never loop on `pgrep -f PATTERN`: the waiter's own command line
      contains the pattern, so it matches itself and never exits
      (2026-11-11: three such waiters ran for up to 22 hours).
12. **Local CI gates `main`; GitHub CI runs only by hand.** (Policy:
    `notes/ci-local.md` §5, signed off 2026-11-07.)
    - **Before any gate** (lead, 2026-12-12): `git fetch origin && git merge
      origin/main` on the branch first, then rebuild and run pre-flight on the
      result, so the gate tests what you have already built and checked, and a
      conflict or a breakage from `main` shows up on the branch, not in the gate.
    - **Tests before a gate** (lead, 2026-12-23): run the branch's own new and changed `Test/` files, and the `Tool`
      set below when it applies. The full set of Test files that depend on the change is no longer required
      beforehand: the gate runs every test and is the check. A session may still run that set for a risky change
      (an edited linter, a widely used definition). If gates fail on correctness more than about 1 in 20, bring it
      to the lead. Why: from 2026-12-08 to 2026-12-22, 239 gate runs, 28 failed; the Test step failed in 11, of which
      4 were correctness failures in dependent tests (a pre-run would have caught them: 1.7% of gates), 2 Tool-text
      failures (the rule below), 3 an environment-sensitive file and 2 busy-host timeouts (no pre-run catches those).
      After the dependent-test pre-run became the practice (2026-12-22), 19 gates had 1 failure (a busy timeout), and
      the 7 pre-runs found caught no failure in an existing test. A pre-run held the gate lock 15-25 minutes per gate
      to save under a minute per gate on average; a nearest-tests filter would have caught 1 of the 4 (the failing
      tests sat 2-11 import hops from the change, or imported all of Risch).
    - **Changes to the tool's own texts run every `Tool` test before the gate** (lead, 2026-12-21; widened
      2026-12-23): any change to text the tool prints (answers, status lines, theorem lines, `--details`, help,
      `coverage.json`), that is, any change under `Tool/` or `web/` or to `coverage.json`, runs the whole set of tests
      that pin such text, never a subset. The set comes from the source, not from a hand-kept list:
      `python3 scripts/tool_text_tests.py` prints whether it applies and the files (every `Test/*.lean` and
      `Test/Kernel/*.lean` that imports a `Tool` module or runs the built binary, `bin/certirisch`). Why: gate
      `a2962452` failed on `Test/Adr70Gloss.lean` (a gloss missing from a new coverage row, and one wrapped across
      lines by a longer `:help` sentence) after a pre-gate run of 4 of those files; gate `1932e3ec` failed on
      `Test/Adr70UR.lean`, from a branch that changed printed status lines but not coverage or help (the first
      failure under "Tests before a gate"); gate `8d035e11` failed on `Test/Adr70URNotice.lean`, which imports
      nothing and checks the binary's time-limit text through `scripts/check_still_working.py`.
    - Merges to `main` go through `scripts/ci_local/gate_merge.sh BRANCH
      [MESSAGE]` (lead, 2026-11-08). Holding the gate lock throughout, it
      fetches, merges `origin/BRANCH` into `origin/main` in a fresh detached
      worktree, runs pre-flight tier 0 (`scripts/ci_local/preflight.sh`: the
      sorry check, imports, `check_lemma_map.py --text-only`), runs
      `scripts/ci_local.sh` on the exact merge result, and pushes the merge
      together with a follow-up commit that adds its record
      `notes/ci-runs/<sha>.md` and nothing else, only if the gate passed and
      `main` has not moved. If `main` moved, nothing is pushed: merge again.
      That record commit is documentation-only and needs no record of its
      own. A record also covers a later commit with an identical tree (the
      record names the tree). Run `preflight.sh` and, on the built branch,
      `scripts/ci_local/pregate_t8.sh` (the T8 binder scan, when the branch
      changes `Risch/G5/K/` or `Risch/AlgC/M2/`; it needs the branch's
      `.olean`s, which the wrapper's fresh worktree lacks) yourself before
      calling the wrapper. Why: the B4+B5 gate failed after 38 minutes on
      that 30 s scan (2026-12-02; lead). Run the full check_lemma_map.py
      (not --text-only) against your built worktree before starting a gate.
      Why: gate `a7f011e9` (adr69-f3) failed at the lemma-map step on a row
      that `--text-only` accepted (2026-12-17; lead). The wrapper stops code moves only if every session that
      merges code uses it.
    - **Gates and the daily run have no network** (lead, 2026-12-19): `gate_merge.sh` and
      `daily_full.sh` run `ci_local.sh` with `CI_LOCAL_NETWORK=none` (the Lake packages come from the
      local mirror, the toolchain and Mathlib cache from the kept caches), so a step that fetches fails
      visibly. A gate whose merge changes `lake-manifest.json` runs with the network, and its record
      says why; release-tag runs (`CI_LOCAL_FRESH_DOWNLOADS=1`) keep the network.
    - Documentation-only changes need no record and do not use the
      wrapper:
      `scripts/ci_local/docs_only.sh origin/main HEAD` must print
      `docs-only`. Documentation is `notes/**`, `bibliography/**`,
      root-level `*.md` and `sources/SOURCES.md`, except files a check reads; today that is only
      `notes/lemma-map.md` (`READ_BY_CHECKS` in that script; ADRs in
      `notes/decisions/` are not read).
    - Documentation-only merges to `main` take the gate lock too, with a
      time limit as for everything under it: fetch, merge, run
      `docs_only.sh` and push inside one
      `flock ~/scratch/ci-local/lock timeout 900 <script>`. So they wait
      for a running gate instead of moving `main` under it. Why: the
      wrapper pushes nothing when `main` moves during the gate, even by
      documentation only (the documentation-only re-merge was deferred),
      so such a move forces the gate to start over (2026-11-09: ADR
      0010's gate `3c64a91` passed, and was re-run because of a
      documentation-only commit; lead).
    - A run takes about an hour, and only one runs at a time on this
      machine (the wrapper and the script wait on a lock). Start it in the background,
      continue with other work, and read the record at the next natural
      stop point.
    - **A session compiles during its own gate only as capped builds**
      (lead, 2026-12-17; replaces "does not compile", 2026-11-26):
      `scripts/build_run.sh MB -- lake build …` (MB ≤ 24576), in
      `rischbuild.slice`. That slice has 8 CPUs and 24 GB for all sessions
      together, at idle weight, and is the only one allowed swap. Every gate
      freezes the slice from the end of its build to the container's end
      (the timing window, markers in `~/scratch/ci-local/timing.d`); a build
      started inside a window waits for it to end. `gate_merge.sh`'s quiet
      wait (`GATE_QUIET_CORES`, default 4 over 60 s; it starts anyway after
      `GATE_QUIET_MAX_SECS`, one hour) leaves the slice out. Capped builds may
      run whether or not the gate lock is held; anything else (more than one
      build, corpus, mutation and timing runs) still waits for the lock as
      below. Start them in the background: one may wait or freeze for most
      of an hour. Why: the serialized lock idled every session for ~50 min
      per gate; the gate's own build has no time limit, but every S2 and S3
      step has one (L2's statement scripts reach 790–900 s of 900).
      **Freezable work** (lead, 2026-12-17) may use the build slice too:
      multi-process Lean work whose results do not depend on wall-clock
      time. Its per-item limits are CPU-time limits (`ulimit -t`, e.g. 30 min
      per compile), never wall-clock: a frozen process uses no CPU, so a
      freeze cannot trip them, and a hang is still caught. It runs as one
      job, `scripts/build_run.sh MB -- CMD` with MB ≤ 16384 and its compiles
      inside that scope (no `capped.sh` per compile), with a generous
      wall-clock backstop on the whole job (`build_run.sh`'s `--backstop`,
      default 4 h; rule 13); split work into jobs
      run one after another, never concurrently. Examples: a statement
      script's negative controls, the wrong-reason scan. Still heavy, waiting
      for the lock: anything with wall-clock per-item limits (corpus runners,
      `run_tests.py`, `fullsuite.sh`, the mutation harness). Gate-like runs
      (`ci_local.sh`, `run_negctl.sh`, `daily_full.sh`) take the lock;
      `build_run.sh` refuses them. Timing measurements still take the lock.
    - **Merge at milestones**: a group of related stages, or the end of a
      timebox, not after every stage, unless another session is waiting on
      your work. Keep each stage's commits separate on the branch, so a gate
      failure that covers several stages is easy to diagnose. Why: with
      several build tracks, a gate per stage queues the others behind the
      lock (lead, 2026-11-09).
    - **Only timing measurements take the gate lock** (lead, 2026-11-11).
      Corpus and correctness runs never take it: `run_route_corpus.py`,
      the other corpus runners (`run_corpus.py`, `run_expcorpus.py`,
      `run_expr_corpus.py`, `many_logs.py`) and mutation runs. Run the
      corpus runners with `--no-lock`, their correctness mode: the lock is
      not taken, the run's times are not measurements, and outputs chosen
      by time are not rewritten (`run_corpus.py`'s
      `Test/CorpusCertificates.lean`, `many_logs.py`'s kernel-time table;
      `run_route_corpus.py --time-tests` refuses `--no-lock`). Timing
      measurements take the lock, run on candidates only, and are brief:
      the corpus runners without `--no-lock`, and any other timing or
      profiling measurement under `scripts/timing_run.sh SECS -- <command>`
      (2026-12-23; it replaces `flock ~/scratch/ci-local/lock timeout SECS
      <command>`): it waits for the lock, runs the command in a systemd scope
      of its own without the lock's descriptor, stops every process of the
      scope at the end or at the limit (the scope also has a RuntimeMaxSec
      backstop), refuses to run where user scopes are unavailable, and prints
      (`--record FILE`: appends) an outcome; only `outcome=ok` is a timing,
      never `timeout`, `failed`, `killed`, `leftover` or `stopped`. Why: on
      2026-12-23 a `--internal-child` of a timed `certirisch` run outlived its
      `flock … timeout 360` parent for over 40 minutes, holding the lock
      through an inherited descriptor, and every gate waited behind it.
      `run_tests.py`, `fullsuite.sh` and
      `array_timing.py` still take the lock themselves (`proclimit.gate_lock`;
      lead, 2026-11-08). Why: in the 41 h measured to 2026-11-11 17:16, the
      lock was held 21.0 h, 8.9 h of it by measurements and corpus runs
      outside gates; one corpus run held it for 4 h 23 m overnight
      (2026-11-10 22:37 to 03:00) and kept a documentation merge waiting
      4 h 14 m.
    - **Heavy runs do not start while the gate lock is held** (lead,
      2026-11-28). Corpus runs, multi-file compiles and long spikes still
      do not take the lock, but they start only when it is free
      (`flock -n -s ~/scratch/ci-local/lock true` succeeds: a shared test,
      so it fails while a gate holds the lock exclusively, but two heavy
      runs checking at once never refuse each other; lead, 2026-12-07), and they run at
      `nice -n 19` with at most 8 concurrent jobs (a quarter of the
      host's 32 cores). Start them through `scripts/heavy_run.sh COMMAND
      [ARG]...`: it runs the command at `nice -n 19` only if the lock is
      free, and otherwise exits 75 without running it (self-test
      `scripts/test_heavy_run.sh`). It checks only at start and does not
      set the job count: pass the job's own `-j`/`--jobs` (8 at most).
    - **Light jobs may run during a gate** (lead, 2026-12-08). A
      light job is at most 2 Lean processes: a single compile, a short
      check; never a `lake build`, which `heavy_run.sh --light` refuses
      (exit 2), as it refuses `run_negctl.sh` (lead, 2026-12-17, after
      multi-module builds ran as light jobs and skipped the lock): builds go
      through `scripts/build_run.sh` or heavy mode.
      Start it with `scripts/heavy_run.sh --light COMMAND [ARG]...`:
      it runs whether or not the lock is held, at `nice -n 19`, in
      `rischlight.slice`, which holds every session's light jobs together
      to 2 CPUs (`CPUQuota=200%`) at `CPUWeight=idle`. Everything else
      (more than 2 Lean processes, any corpus or batch run) is heavy: it
      waits and pauses as above, and `heavy_run.sh` runs it in
      `rischbg.slice` at `CPUWeight=idle`. The gate's container runs in
      `rischgate.slice` at `CPUWeight=10000` (`scripts/ci_local.sh`; the
      record's "CPU priority" line). `scripts/capped.sh` inside either kind
      of job keeps to its slice. **Swap** (lead, 2026-12-17): none for the
      gate (`rischgate.slice` and its container), light and heavy jobs
      (`MemorySwapMax=0` on their slices) and every `capped.sh` scope, so a
      job fails at its memory cap instead of crawling in swap; only the
      capped-build slice swaps, so its builds, frozen during a gate's timing
      window, can be paged out. The record's "Busy" leaves out the light
      slice; its CPU-seconds during the gate are on the record's own "Light
      jobs" line (per sample: `host.tsv` column `light_cores`), so a
      timeout that coincides with a light job can be checked (lead,
      2026-12-08). Why: under cgroup v2, `nice` orders
      processes only within one cgroup, and a session's jobs and the gate
      are in different ones, so a nice-19 job sharing the gate's CPU took
      half of it (a test file 66 s → 133 s); in an idle slice it cost
      nothing (66 s). Measured with a 2-process light job beside a gate
      test file: 1–2 % (`~/scratch/cpuprio`, 2026-12-08). Weights do not
      stop a busy SMT sibling (66 s → 130 s) or the all-core clock drop
      (30 busy cores: 76 s), which is why heavy jobs still wait.
      **Open item: hyperthread sharing.** A light job can still run on the
      other hyperthread of a core the gate uses; pinning (cpuset, which
      needs a root change to delegate) is deferred. The intended fix is a
      dedicated gate host (lead, 2026-12-08).
    - **Long heavy runs pause between batches while the gate lock is held**
      (lead, 2026-12-07). A corpus sweep or a batch of probes calls
      `scripts/heavy_pause.sh` before each new batch: it returns at once
      if the lock is free, and otherwise waits, testing the lock (never
      holding it) every 30 s, until it is free. So a gate's quiet-host
      wait (`gate_merge.sh` 1c) succeeds once the running batch ends: keep
      batches to 30 minutes at most. Why: gate (a)'s two runs of
      2026-12-07 met other sessions' long runs started before the gate
      (mean 7.6–7.9 busy cores outside the container) and failed on
      300 s limits.
    - Anything run under the gate lock has a time limit **inside** the
      flock (`flock ~/scratch/ci-local/lock timeout 900 <command>`), so a
      slow or runaway run cannot hold the lock indefinitely. Why: on
      2026-11-09 an interpreted `#eval` that built a `Lvl 3` tower held the
      lock for over an hour and blocked two other sessions' gates (lead).
      The gate itself is bounded the same way (lead, 2026-11-10): a
      `Test/` file with no BUDGET or TIMED entry has `run_tests.py`'s 300 s
      default limit (×4 on GitHub), `ci_local.sh` stops its container after
      `CI_LOCAL_TIMEOUT_SECS` (3 h), and `ci.yml`'s job has
      `timeout-minutes: 240`.
    - To release a lock held by a flock-wrapped command, stop the whole
      chain (flock, its timeout, the runner and its children): children
      inherit the lock's file descriptor, so killing flock alone leaves the
      lock held. Verify with `flock -n` afterwards. (Found by the g5
      session, 2026-11-16.) Rule 11 still applies: by PID, only this
      session's own processes.
    - A FAILED or ERROR record blocks the push: stop and report it before
      anything else. One exception: if the record says `Busy: yes`, its
      only failures are time limits (any timeout, array timing, the 300 s
      certificate budgets), and everything that completed passed, the
      gate may be re-run once on a quiet host; both records are kept. A
      record whose "Capped builds" line says `FREEZE FAILED` counts as busy
      (its Busy line says so). A
      correctness failure (a wrong result, a failed check, an error that
      is not a time limit) is never re-run. (Lead, 2026-11-19, after
      record 4f45792f: a busy gate timed out on `Test/Adr35Checks.lean`
      and `scripts/test_adr39_statements.py`; widened 2026-11-28 to any
      timeout on a busy record, not only in steps the merge does not
      affect.) A second exception (lead, 2026-12-18, after two gates failed
      within minutes on GitHub SSL timeouts): a failure **before
      compilation** caused by a network fetch (a Lake dependency clone or
      fetch, the Mathlib cache download, the toolchain download: the build
      step's log shows the fetch error and no Lean file was compiled) may be
      re-run once, like a time-limit failure; both records are kept. A
      fetch failure after compilation started, or any other build failure,
      is not re-run.
    - GitHub CI (`ci.yml`, `workflow_dispatch` only) runs before every
      release tag, and weekly once the Education minutes are active. The
      lead dispatches it: sessions' tokens are read-only. Check a run with
      `gh run view <id> --json status,conclusion`, not `gh run watch`
      (HTTP 403). If GitHub CI fails where the local record passed, the
      tag waits until the cause is understood and reported.
    - The compiled routed check (`routecheck`, ADR 0017 T3; lead,
      2026-11-11) runs in local CI only when the merge touches
      `Risch/Route/`, `Risch/Build/`, `Risch/Sqrt/` or its data
      (`Scripts/RouteCheck*`). Otherwise the record has an explicit
      `skipped (no relevant change; ...)` row naming the paths checked, and
      a record with neither row is an ERROR. The same kind of path rule,
      decided against the first parent, governs the mutation harness
      self-test's slow cases, the Lean lanes (`Test/` files and kernel
      examples run only when a Lean input changed) and each statement
      script (it runs only when one of its inputs changed); each is
      recorded, and a disagreeing record is an ERROR (lead, 2026-11-19
      and 2026-11-20). **Before every release tag**, run
      `CI_LOCAL_ROUTECHECK=always CI_LOCAL_MUTATE_SELFTEST=always
      CI_LOCAL_LEAN=always CI_LOCAL_STATEMENTS=always CI_LOCAL_COLD=1
      CI_LOCAL_FRESH_DOWNLOADS=1 scripts/ci_local.sh <commit>` on the tagged
      commit, so that everything runs whatever changed, from a cold build,
      with every dependency fetched as a fresh runner would. Every other
      gate takes the Lake packages from the local mirror (`$CI_LOCAL_DIR/deps`,
      `scripts/ci_local/deps.py`: the manifest's exact revisions, verified)
      and keeps the toolchain and Mathlib-cache downloads (lead, 2026-12-18),
      so it does not depend on GitHub being reachable. `scripts/ci_local/daily_full.sh` runs the same full set on
      `main` once a day when the machine is quiet, and pushes its record
      like a gate's; a daily record that is not `passed` is reported
      like a failed gate. It runs from the user crontab at 03:30
      (`notes/ci-local.md` §3 has the line and its removal command) and
      writes one line (date, PASS / FAIL / NOT-RUN, the record path) to
      `~/scratch/ci-local/daily.last`. **Each morning the main session
      reads that file and reports to the lead any line that is not PASS,
      or that is not dated today** (the run did not start).
    - **Warm builds (T1; lead, 2026-12-17).** A gate's build may start from
      a seed: the container's own `.lake/build` of the last gate that
      passed and was pushed (`gate_merge.sh` keeps it in
      `~/scratch/ci-local/seed/`, read-only, with every file's SHA-256).
      By default (`CI_LOCAL_SEED=use`, the lead, 2026-12-18, after the
      measurement: a gate 47 → 24 min with identical results; `off` builds
      cold), `ci_local.sh` verifies the seed, copies it
      into the clone, removes artifacts of modules deleted since, and Lake
      rebuilds whatever its traces show changed. Cold (`CI_LOCAL_COLD=1`, or
      automatically): the daily run, every release tag, any change to
      `lean-toolchain`, a lakefile or `lake-manifest.json`, a new image, a
      seed that fails its check. The record's "Build" line says which.
      **Safeguard:** if the cold daily run fails where the warm gates since
      the previous one passed, report it to the lead at once and set gates
      cold until the cause is understood.
    - **The routed G0-F corpus run** (lead, 2026-11-16): before any merge
      touching `Risch/Route/` or `Risch/G0F/`, run
      `scripts/run_route5_corpus.py` in full on the branch (no gate lock,
      `nice -n 19`, its default 2400 s per entry, about 2x the slowest
      entry's solo time; lead, 2026-11-20), and record its result
      line (`route5: N g0f integral of 71; {...}`) in that merge's message.
      Why: `routecheck` re-checks only the R5 entries that finish within
      600 s; the 7 slower `g0f` answers (929–1,199 s) are checked by this
      run alone (ADR 0031 amendment R §8).
    - **Commits a self-test replays stay referenced** (lead, 2026-11-29): each has a ref under
      `refs/keep/` (`git update-ref refs/keep/<test>-<what> <sha>`), pushed to `origin`, added in the
      same change that starts replaying it. Today: `refs/keep/test_preflight-rat6c-before` (`e20a78d`),
      `-fixed` (`7ad4843`) and `refs/keep/test_preflight-t8-scope-before` (`43bcdf6c`). Why: `test_preflight.sh` replayed `bf12fef`, an unpushed gate merge, and
      a `git gc` in the shared repository pruned it on 2026-11-29, failing every gate's host self-test
      (record `e580337a`).
    - After any change to a script reachable from CI (anything `ci.yml` or
      `scripts/fullsuite.sh` runs or imports, not only `scripts/ci_local*`
      and `ci.yml`), run `scripts/test_ci_local.sh`,
      `scripts/test_docs_only.sh`, `scripts/test_gate_merge.sh`,
      `scripts/test_preflight.sh` and `scripts/test_pregate_t8.sh`. Why: `test_docs_only.sh`'s tripwire scans
      every CI-reachable script for documentation paths; ADR 0039's
      follow-up gate failed on it (record `7cf4085a`: the new
      `scripts/test_adr39_statements.py` mentioned `notes`) (lead,
      2026-11-18). After a
      change to the image, the build or the step emulation, also re-run
      the real-Lean controls with `scripts/ci_local/run_negctl.sh <base>`:
      each must FAIL at its intended step (the type error at the build,
      `sorry` at the host self-test `test_preflight.sh`, and since T1 a
      deleted module that is still imported, at the build, warm from a
      seed); one failing
      elsewhere is an error, not a pass (lead, 2026-11-11). The container's
      "Reject sorry and admit" step is the same scan as preflight's. Since
      T4 (lead, 2026-12-17) the host self-tests run beside the container,
      so the `sorry` control fails at both (run_negctl.sh judges by the
      host row, listed first; 2026-12-17: H1 FAILED at 240 s, the
      container's scan at 1 s).
13. **One session per checkout.** Several sessions work on this machine at
    once, and a branch switch in a shared checkout silently redirects
    another session's commits (2026-11-05). So:
    - branch work happens in a worktree under `~/scratch`, created with
      **`scripts/new_worktree.sh ~/scratch/wt-<topic> <branch> [base]`**
      (`--detach` instead of a branch for reviews and merges), which links
      `.lake/packages` to the shared checkout's and checks the pins. Never
      run a Lake command in a worktree without that link: on 2026-12-16 a
      worktree made by hand with `git worktree add` alone began a full
      Mathlib clone on its first `lake env lean` (lead). Self-test:
      `scripts/test_new_worktree.sh`;
    - a new worktree should start from a copy of an up-to-date
      `.lake/build` at the same (or a nearby) base, then rebuild; only
      changed files and their dependents recompile (minutes, versus a
      long from-scratch build). Copy with a script, never by hand
      (`cp -a`): `scripts/ci_local/seed_copy.sh TARGET` from a gate
      seed (default `~/scratch/ci-local/seed/current`), or
      `scripts/ci_local/sync_build.sh [--from SRC] TARGET` from another
      checkout. Both copy into `TARGET/.lake/build` and restore write
      permission on the copy only (lead, 2026-12-21). Why: a hand
      `cp -a` of a seed keeps the seed's read-only modes, so
      `git worktree remove` failed halfway (wt-adr75, 2026-12-21), and
      `cp -a` onto an existing `.lake/build` nested the copy as
      `.lake/build/build`, leaving no usable build (oom-guard,
      2026-12-22). Copy, never symlink, `.lake/build`; `.lake/packages`
      stays a symlink to the shared checkout's (`scripts/new_worktree.sh`
      makes it). Why: ADR 0039 M2 rebuilt in 1m52s this way,
      where a from-scratch build was two-thirds done after much longer
      (lead, 2026-11-18);
    - a build's time limit is `scripts/build_run.sh`'s own: `--limit SECS`
      counts running time only (not while a gate freezes the build slice),
      and `--backstop SECS` (wall clock, default 4 h) ends a build frozen
      for ever. Never wrap `build_run.sh` in `timeout`: a wall-clock limit
      keeps counting while the build is frozen and kills it at the thaw.
      Why: that killed a session's F4 build on 2026-12-22 and the
      Preview.3 site build on 2026-12-21 (lead, 2026-12-22);
    - the shared checkout `/home/claude/risch` stays on `main`: never
      `git switch` there. Move refs with `git branch -f`;
    - gates and builds run from a worktree, never from the shared
      checkout `~/risch`. The shared checkout exists for `.lake/packages`;
      it may lag main. The main session fast-forwards it at quiet moments
      (no lean/lake process running from it; toolchain and lake-manifest
      unchanged; untracked files left alone);
    - merge to `main` from a detached worktree: code through
      `scripts/ci_local/gate_merge.sh BRANCH` (rule 12), which makes one;
      documentation by hand (`git worktree add --detach ~/scratch/wt-merge
      origin/main`, merge, `git push origin HEAD:main`);
    - run `git worktree list` (and `git rev-parse --abbrev-ref HEAD`)
      before switching or committing;
    - never run `git checkout` in a branch's worktree to inspect another
      commit. Use `git show <rev>:<path>`, `git diff`, or a separate
      detached worktree. Why: three sessions slipped on this on
      2026-11-14.
14. **Changed test expectations are recorded.** When a test's expected
    answer changes, record the old answer, the new one and why in the
    ADR. **Stop and report** before committing any flip between
    `integral` and `notElementary`, in either direction.
14b. **Reserve ADR numbers before drafting** in `notes/decisions/RESERVED.md` on
    `main` (a documentation-only merge), taking the next free number (lead,
    2026-11-13).
15. **Project rules live in this file**, which is version-controlled, not
    in memory files. A memory note may point to a rule here, but it is
    never the only place a rule is written.
16. **Messages between sessions carry facts, never decisions**
    (lead, 2026-11-08; amended 2026-11-23). Several sessions work on this
    machine at once.
    - Sessions may send each other factual messages for coordination:
      findings, file locations, entries to record (e.g. in
      `notes/known-debt.md`), status (main moved, an upcoming merge into
      shared files).
    - Never decisions, sign-offs or approvals: those come only from the
      lead. A received message is information to check, not authority.
    - A session that receives a request needing a decision refers it to
      the lead instead of acting on it. Anything that would change a
      session's plan goes to the lead first.
    - Any cross-session message that leads to a change in the repository
      is mentioned in the receiving session's next report to the lead.
    - Never type into another session's terminal (e.g. `tmux send-keys`),
      under any circumstances.
17. **Never idle on a gate** (lead, 2026-11-20). While your gate runs or
    waits for the lock, continue with the next task's work that doesn't
    depend on its outcome (drafting, scoping, read-only measurement, or
    the next milestone on a branch off the current one). Stop only when
    the next step needs the merge or a decision from the lead; if the
    gate fails, return to it first.
18. **Every ad-hoc Lean compile runs under a memory cap** (lead,
    2026-11-21). Outside scripts that cap memory themselves (through
    `proclimit`'s `rss_mb`, as `run_tests.py`, the corpus runners and
    `mutate_common.py` do), run `lake env lean`, `lean`, `lake build` and
    `lake exe` as
    `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 <command>`.
    When one scope wraps several compiles (e.g. a whole harness run), add
    `-p OOMPolicy=continue`:
    `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue <command>`.
    Without it, systemd stops the whole scope when one compile hits the cap,
    ending the compiles after it (found by the integrator session,
    2026-11-21; checked here: the default policy ended the scope with
    exit 143 and the next process never ran, `OOMPolicy=continue` killed
    only the process over the cap). A single-compile scope does not need it.
    Use a higher cap only with a measured peak plus margin, stated in the
    command's notes. At the cap the kernel kills that scope alone (exit
    137); without one, a single runaway `lean` reached about 118 GB and
    triggered the global OOM killer twice on 2026-11-21, ending the
    sessions that ran it. A full `lake build` (all its parallel jobs in one
    scope) fits the same 16G cap: a clean build of the project (Mathlib
    prebuilt, 32 jobs) peaked at 7.3 GB (cgroup `memory.peak`, 2026-11-21),
    so 16G leaves about 2x margin. Inside the CI container there is no user
    systemd; the container's own limit applies there.
    Scripts under `scripts/` start Lean only under a cap (lead,
    2026-11-21): `proclimit.run_lean` (16384 MB; a stop at the cap raises
    `LeanCapError`, never a compile result), `run_limited` with `rss_mb`,
    `proclimit.run_lake_build` (`lake build` in the scope above), or
    `proclimit.py --rss-mb` in shell. `scripts/test_lean_caps.py` (a
    `fullsuite.sh` step) checks every call statically, with negative
    controls.
    **A hook enforces this for interactive commands** (lead, 2026-12-12): the
    Bash hook of rule 11 (R7) refuses `lake build`, `lake env lean` and
    `lake lean` unless the same simple command has a cap wrapper before them:
    `scripts/capped.sh MB --`, `systemd-run` with `-p MemoryMax=…` (unquoted),
    `proclimit.py --rss-mb`, or `podman run`/`podman exec` (CI's container).
    `scripts/heavy_run.sh` alone does not count: it sets CPU weight and nice,
    not memory; write `scripts/heavy_run.sh --light scripts/capped.sh 16384
    -- lake env lean FILE` for one file, and `scripts/build_run.sh 16384 --
    lake build` for a build (`build_run.sh` caps memory itself). A cap before `bash -c` or a heredoc fed to a shell covers
    the code it runs. Not refused (gaps): bare `lean`, `lake exe`, and
    compiles started from script files.
19. **Known debt is recorded in `notes/known-debt.md`** (lead, 2026-11-23).
    Any debt found during a build or review goes there: a duplicated proof,
    a deliberate inefficiency, a deferred generalization, a lemma copied
    rather than refactored. One entry per item, giving:
    - what the debt is;
    - where it is, cited by name: a file plus a declaration name, or an ADR
      section, that exists on `main`. Never by line number: names are
      stable, line numbers go stale;
    - why it is debt;
    - the suggested fix;
    - which ADR or review found it.

    An ADR may also record debt in its own text, but the file is the index:
    each debt an ADR records gets a one-line pointer there.
    **Entry IDs** (lead, 2026-12-17, after three numbering collisions in
    a day): a new entry is headed `## YYYY-MM-DD-slug. Title`, the date
    it is written and a short slug of lowercase letters, digits and single
    hyphens (e.g. `## 2026-12-17-g0k-repeated-root. …`), and is referred
    to as "known debt 2026-12-17-g0k-repeated-root". Entries 1–55 keep
    their numbers; no new numbered entry. `scripts/check_known_debt.py`
    (pre-flight tier 0, and `docs_only.sh` when a documentation-only
    change touches the file) refuses any other heading form, a number
    above 55, and any number or ID that appears twice. The file merges
    with git's union driver (`.gitattributes`), so two branches' appended
    entries are both kept; the same driver also keeps both sides of a
    conflicting edit to one entry, so after a merge read the entries you
    edited (a doubled heading fails the check).
20. **Shell pitfalls in check scripts** (lead, 2026-12-12).
    - Never combine `set -o pipefail` with `grep -q` reading a pipeline
      (`cmd | grep -q x`). `grep -q` exits at its first match, `cmd` then
      dies of SIGPIPE, and pipefail turns that into a failure, so the check
      reports "absent" exactly when the text is present, and only
      sometimes (it depends on output size and timing). Count instead
      (`n=$(cmd | grep -c x)`), or capture the output first
      (`out=$(cmd)`, then `grep -q x <<<"$out"`).
    - Diff a branch against its merge base, never two-dot against
      `origin/main`: `git diff "$(git merge-base origin/main HEAD)"`
      (equivalently `git diff origin/main...HEAD`). A two-dot diff
      `git diff origin/main HEAD` also shows, reversed, everything merged
      to `main` since the branch started, as if the branch had undone it.
21. **Don't rebuild under a reader** (lead, 2026-12-12). A corpus run, a
    timing measurement or a probe reads a worktree's `.lake/build` while it
    runs; rebuilding that worktree under it (`lake build` after an edit, a
    merge, a copy of `.lake/build`) changes the code mid-run, so its results
    mix two builds, and timing results are wrong. Before rebuilding, check
    for running jobs in that worktree: list this user's `lean`, `lake` and
    runner processes (`ps -eo pid,args | grep -E '[l]ean|[l]ake|[r]un_|[p]robe'`)
    and their directories (`readlink /proc/<PID>/cwd`). If one is running
    there, wait for it (rule 11's PID waiter) or build in another worktree.
    **After merging a foundational change into a branch** (one that most of
    the library imports, e.g. ADR 0065 C5c-1's GC/K generalization), first run
    `scripts/ci_local/sync_build.sh <worktree>` (lead, 2026-12-15): it copies
    `.lake/build` from the main build (`/home/claude/risch` by default;
    `--from` another tree), so `lake build` recompiles only what differs on the
    branch. It refuses if `lean-toolchain` or `lake-manifest.json` differ, if a
    `lean`, `lake`, runner or probe process is running in the worktree (this
    rule), or if a `lean` or `lake` process is running in the source (a gate or
    build writing it), and prints the commit the source is at. Lake checks every
    copied `.olean` against its trace, so the copy cannot make a build wrong.
    Self-test: `scripts/test_sync_build.sh`.
22. **Before asking the lead to decide, search for a prior sign-off** (lead,
    2026-12-12). Search the ADRs (`grep -rn` in `notes/decisions/`, including
    amendments and review notes), this file, and `notes/known-debt.md` for
    the question's key names and terms. If a decision is already
    recorded, follow it and cite it (ADR and section) instead of asking. If
    you still ask, say what you searched and what you found, so the lead can
    see the question is new, or how it differs from the recorded one.
23. **Remove a branch's worktree when it merges** (lead, 2026-12-16). Once a
    branch is merged to `main`, remove its worktree: `git worktree remove
    <path>` (no `--force`: it refuses uncommitted or untracked work, which
    is then committed, saved or reported, not discarded), then `git worktree
    prune`. Keep it only while a session is still using it (a running job
    there, or the next stage branched from it), and remove it when that
    ends. The same holds for sub-agent worktrees (`.claude/worktrees/`) and
    detached merge worktrees. Don't keep worktrees around for their build
    copies: when you need a built tree, make the worktree then and copy
    main's build into it with `scripts/ci_local/sync_build.sh <worktree>`
    (rule 21's checks first). Why: on 2026-12-16 the disk reached 97 % (115
    GiB free of 3.6 TiB); 387 merged, idle worktrees of about 7 GB each
    (927 GiB) and 19 sub-agent worktrees (87 GiB) made up most of
    `~/scratch`. Pre-flight refuses a gate below 100 GiB free
    (`preflight.sh`'s "disk space" check, signed off 2026-12-16, branch
    `preflight-disk`, merged with the next gate).
    - **Standing cleanup rules** (lead, 2026-12-20, after the disk reached 91 %):
      (1) after a passed push, `gate_merge.sh` names the merged branch's worktree to remove, and
      pre-flight warns above 3 stale merged worktrees; (2) self-tests remove their `~/scratch/test_*`
      work dirs on every exit, keeping them only when a run ends with failures, and
      `scripts/scratch_sweep.sh` (run by the daily run) removes those older than 3 days; (3)
      `ci_local.sh` removes its clones on every exit path; (4) the daily run writes a dry-run report
      (`scripts/scratch_report.py`) once a week to `~/scratch/cleanup-logs/`, which the main session
      brings to the lead before anything else is removed, and pre-flight warns above 85 % full.
    - **Before removing anything, search for references to its path** (the repository and
      `~/scratch`'s scripts and data files) and skip what is referenced; merged, clean and idle is
      not enough (2026-12-20: a removed worktree's `node_modules` was in use by the web parity setup).
      Uncommitted files go to a pushed `archive/<name>` branch first. Removals are logged in
      `~/scratch/cleanup-logs/` (`recreate-index.tsv`; `notes/ci-local.md` §7 says how to recreate one).
    - **The automatic sweep is the only exception to the lead's approval** (lead, 2026-12-21, at
      `cleanup-rules`' sign-off). `scripts/scratch_sweep.sh` may delete only `~/scratch/test_*` and
      `~/scratch/test-*` directories that self-tests create, older than 3 days, not in use (no process
      with its working directory inside) and not referenced (a `git grep` of the directory's name over
      the repository, and a search of `~/scratch`'s scripts and data files, as the weekly report does).
      It logs every removal (name, age, and whether the run that created it failed: the self-tests'
      EXIT traps leave a `.selftest-failed` marker when they keep a dir for failures) to
      `~/scratch/cleanup-logs/sweep.log`. The standing approvals are (a) worktree removal after a
      merge (rule 23), (b) self-tests deleting their own work dirs on a passing exit, (c) the
      sweep, as scoped here, and (d) deleting a branch, locally and on `origin` (lead, 2026-12-22), once
      it is fully merged into `main`, its worktree is removed, and nothing else refers to it (no open
      plan, script, or other session's work; the reference search above). A historical mention that
      cites a commit (which stays reachable) is not a live reference (lead, 2026-12-22). Each deletion is logged in
      `~/scratch/cleanup-logs/deleted-branches.log` with its tip sha, so it can be recreated. A branch
      not fully merged still needs the lead's approval. Every other deletion still needs the lead's
      approval.
24. **The architecture document follows the code** (lead, 2026-12-22). A merge that changes a layer,
    an interface or a top-level theorem, or retires a run, updates
    `notes/research/integrator-architecture/ARCHITECTURE-current.md` (its layer table, interfaces,
    top-level theorem or retirement table) in the same branch, or in a documentation-only merge right
    after it. Why: the architecture review of 2026-12-22 found the previous document's status table and
    stage order out of date (`ARCHITECTURE.md` §G.2–§G.3).
25. **Timings come from compiled executables** (lead, 2026-12-22). A time that is reported, compared or
    used to decide anything is measured on a compiled executable: the `certirisch` CLI, or a
    `lake exe` target. Never from `#eval` or from a test file run through `lake env lean`: both run
    Lean's interpreter, whose times differ from the compiled code's. Every report of a time says
    which executable it was measured on.
26. **Who does a shared piece of work** (lead, 2026-12-23). When two sessions have to agree who does
    something (both touch the same definitions, inductions or files), the session whose branch lands
    first owns it. If their messages cross, both stop and put the question to the lead in one line,
    instead of sending another round. Why: on 2026-12-23 main and the analytic session crossed four
    times over who adds `DExpr.y` and `DExpr.arccos`, each answering before reading the other's reply,
    until the lead decided.

## Definitions need human sign-off

The compiler catches wrong proofs, not wrong definitions. **Stop and ask
before creating or changing** any of these:

- anything in `Risch/DifferentialAlgebra/` (derivations, constants, monomials,
  towers, elementary extensions, `HasElementaryIntegral`);
- any `instance` of `Differential` (instances are global and silently
  change meaning elsewhere);
- `Risch/Certificate/Checker.lean` and the certificate language;
- the statement (not the proof) of any headline theorem: Liouville,
  `risch_sound`, `integrateRational_sound`, `risch_correct_logTower`,
  `risch_ne_unknown_of_logTower`, `risch_unknown_sound`, `risch_unknown_iff`,
  the local corollary (`risch_unknown_local_iff`, `risch_unknown_local_imp`),
  P11b's totality headline (`risch_ne_internal`: `risch` never answers
  `notYetImplemented` or `internalError`; since ADR 0006's switch on every tower,
  not only regular ones), ADR 0006's signed-off statements (Appendices A and C
  as amended at the switch (D4, H7; 2026-11-06); checked by
  `Test/Adr6Statements.lean`, except binder kinds and docstrings), and the
  `Examples/` theorems;
- definitions in `notes/formal-spec.md` §2–§5.
- any new definition that a headline statement (or a statement signed off in
  an ADR) depends on, **in any directory** (e.g. `IsNormalPoly`,
  `IsSimpleElt` in `Risch/Monomial/Hermite.lean`, signed off as ADR 0005 S23).
- **P11b's provenance bodies** in `Risch/P11b/Exec.lean`: `coreG`,
  `expRounds`, `primRounds`, `paramPrimX0`, `intLimFrom`, `liFromParam`,
  `rdeFromParam`, `ippLoop3`, `stepLogW`, `stepExpR` (signed off 2026-11-05,
  ADR 0005 "P11b statements v4"). Why: the statements pin the questions a
  level asks itself (S5a, S8c), but which sub-problems are passed *down* a
  level, whose questions come back as lifts, is fixed only by these bodies
  (rule 9c; review M-2, option (b)). A change to them can make `unknown`
  cite a chosen question while every statement still holds.
- **ADR 0006's definitions D1–D4** in `Risch/Structure/Check.lean` (D4 as
  amended at the switch, 2026-11-06).
- **ADR 0008's definitions D1–D8** in `Risch/Build/` (signed off 2026-11-09,
  with the `κ = −1` rule): D1–D2 in `Expr.lean`, D3–D6 (the checker) in
  `Check.lean`, D7 (the builder) in `Builder.lean`, D8 in `Integrate.lean`.
- **ADR 0008's provenance bodies** in `Risch/Build/Builder.lean`:
  `visitOrder`, `decide`, `build` (signed off 2026-11-09, re-review M-2).
  Why: as for P11b's, soundness does not need them (every certificate the
  checker accepts gives a true answer), but they fix which true answer
  `integrateExpr` gives, and so where every cited sub-problem comes from
  (rule 9c). The rest of D7 (`ratOf`, `freeVal`, `elPos`, `logSig`, `genAt`,
  `liftK`, `dedupKeep`, `powRatio`, `groupBases`) are untrusted helpers.
- **Checker scripts (the trust base)**: `scripts/check_lemma_map.py`, the
  statement checks (`Test/*Statements.lean` and their negative-control scripts),
  `scripts/check_axioms.sh`, and the CI scripts (`scripts/ci_local.sh`,
  `scripts/ci_local/`, `scripts/fullsuite.sh`, `scripts/run_tests.py`), and
  `scripts/heavy_run.sh` and `scripts/heavy_pause.sh` with their self-test
  `scripts/test_heavy_run.sh`, and `scripts/capped.sh` with its self-test
  `scripts/test_capped.sh` (lead, 2026-12-08). Propose
  any change to their logic for sign-off before merging, as for a definition
  (lead, 2026-11-07). Why: they decide what counts as checked, so a weakened
  checker passes everything silently. This includes a fix found while doing an
  approved change, however small: it comes to the lead before merging (lead,
  2026-11-08; the `min(4 GB, MemTotal/16)` memory reserve, found while
  reconciling the GitHub runner size, was merged first and accepted after the
  fact). Adding rows to a statement-check negative-control script in its
  established pattern (logic unchanged) does not need prior sign-off, but must
  be reported; changing a script's logic does (lead, 2026-11-15).
  A statement-check script whose run nears its step limit is **split**: its later
  stages' rows, pins and path pins move unchanged to a new file and script, which
  joins `ci.yml`'s statement step in the same merge (rule 14). `run_selftests.py`
  warns when a statement script passes after more than 75% of its limit. Example:
  ADR 0069's `test_adr69b_statements.py` (`Test/Adr69StatementsB.lean`, stages
  from §28 on), split when `test_adr69_statements.py` timed out at 900 s in gate
  `f0cce754`, and `test_adr69c_statements.py` (`Test/Adr69StatementsC.lean`,
  A6e-1 to A6e-2), split so every script runs well under 75% of its limit on a
  busy host (lead, 2026-12-17, ADR 0069 §29.13).

When proposing a definition, also give **sanity tests** that would fail if it
were vacuous or trivial: for example, `X′ = 1` in `K(X)`, `c′ = 0` for
constants, some element that is *not* a constant, `t′ = -2 * X * t` for the
Gaussian monomial. Prove these in `Test/` alongside the definition. Never test
only against the zero derivation.

### Pre-sign-off checklist

Run this on every draft before asking for sign-off or an independent
review, and include the results in the ADR:

1. **Rule 9c table.** List every input of every stage and checker and
   classify it as a witness or as problem data computed from `f`. No
   problem data may be supplied.
2. **Degenerate settings.** Try each statement in characteristic `p`,
   with the zero derivation, with zero or constant inputs, and with
   repeated factors, and with **degenerate witnesses** too: zero,
   constant or trivial witness data (a zero common multiple, a zero
   special part, a zero log-derivative witness, an empty answer).
   Add the needed hypotheses. Back every degenerate
   row with a **machine-checked test** where one is feasible (Lean or
   `#guard`), not only a stated reason: a reason alone is how a wrong
   row slips through (P8 review 2: "`a = b = 0` in SPDE" was argued safe
   and was not).
   Item 2 also covers inputs outside the call-site shape: when a
   statement is more general than its uses (e.g. arbitrary a, B where
   callers pass a remainder mod d), test it on inputs that violate the
   call-site invariants. Either the generality holds, or the statement
   needs the invariant as a hypothesis.
   **Run these rows on every new statement before review, from its
   text, not from memory** (lead, 2026-11-28): in particular
   call-site generality and transcendental (or otherwise unexpected)
   constant fields. ADR 0058 part A's confirmation found two statements
   false off their call sites that the checklist had passed (M-A1:
   `gcd(n, deg T) = 1`; M-A2: `K` algebraic over ℚ).
   **Zero multipliers row** (lead, 2026-12-01), run mechanically on
   every new or amended statement: every multiplier, scale or exponent
   the statement quantifies over is tried at `0`, and either the
   statement holds there or it gets the hypothesis that excludes it.
   The lead's sign-off of an amendment includes this row. Why: ADR
   0058's M2-S17 (signed off, v3 and §11i) was false at `mᵢ = 0`
   (`Test/Adr58BB4S17Counter.lean`).
   Check each degenerate row against every stage statement's own
   hypotheses, not only against the run: a statement may assume fewer
   checks than the run performs (ADR 0032's GI-S6 omitted `checkHerm`
   and was false; found by its review, H-1; lead, 2026-11-15).
   **Two standing probes** (lead, 2026-12-16), run on every new
   statement, each backed by a machine-checked instance:
   - **degenerate sizes:** `n = 1`, empty lists, more requested than
     available (`d > g`), zero rows or columns, and list lengths that
     disagree with the sizes the statement names;
   - **trivial witnesses:** a checker, prime, oracle or certificate
     that rejects everything, and one that accepts everything. A
     structure such as `DegOnePrime` whose fields mean nothing without
     a `Realizes`-style hypothesis must carry that hypothesis.
   Why: ADR 0065 C5c-5's L8-P was signed off without `δ.length = n`
   (false at `n = 1`, `δ = [0, 2]`: no rows but `g = 1`) and without
   `R.Realizes σ` (false for a prime whose `isInt` rejects everything);
   both were found at build (§19.32; `Test/Adr65C5c5.lean`).
3. **Honest-input controls.** For every "no" or reject exit, a test
   with an ordinary or solvable input showing it is *not* rejected
   (e.g. `Dy = −1/x²` must not reach reject).
4. **No unstated signatures.** Every stage has a stated lemma; nothing
   is signed off on prose alone.
5. **Path coverage.** Trace the top-level algorithm on the exit's
   target class (e.g. IntegratePrimitive on log towers) and confirm
   that every branch it can take lands in a stated stage of this task
   or an explicitly assigned later one. Include at least one end-to-end
   path test on a real example of the exit's target class: the example
   must actually flow through every stage, not just have each branch
   land in a stated stage.
   A fate table is checked against the README's claims as well as
   against the signed-off statements (ADR 0007: the switch's fate table,
   built from the signed-off statements, missed the README's H2 claim).
6. **Stand-ins are temporary.** A path test may hand-supply a stage's
   output (instead of computing it) only temporarily. Record each
   stand-in in the ADR, and re-run the test with the computed output
   before signing off that stage's completeness.
7. **Failure-site table.** Every row of the ADR's failure-site table
   names, in its "excluded by" cell, at least one lemma declared in the
   draft file, and every Lean name it cites exists (draft or `Risch/`).
   Run `python3 scripts/check_failure_sites.py <ADR> --section "<status
   heading>" --draft <draft.lean>` and include its output (P10c review
   H-1: three rows were folded into one lemma and signed off on prose).
8. **Mutation table from the shared harness.** Every new ADR's mutation
   table comes from `scripts/mutate_common.py`, run on a spec kept beside
   the draft (`~/scratch/adrNN/mutants.json`: draft, tests, proved
   helpers, mutants, argued-equivalent mutants with reasons). Include the
   command, its printed table and its exit code. Reviews re-run the same
   spec rather than a harness of their own. Why: ADR 0020's own harness
   counted proof breakage as caught (re-review M-1); the shared one uses a
   fresh copy per mutant, `sorry`s proved helpers, and counts only
   `#guard` failures (lead, 2026-11-11).
   New ADR mutation tables and reviews run the harness with
   `--strict-listings`: a listing (`equivalent`, `required`,
   `prop_survivors`) whose mutant is caught, or that names no mutant, then
   fails the run instead of only warning (harness rule 9). Why: a stale
   listing would silently cover its mutant if the catching test were later
   weakened or removed (lead, 2026-11-18).
   At the build merge, the ADR's spec is re-targeted at the library
   (harness rule 10): its `draft` lists the merged modules, its `tests`
   name committed test bodies (no `import` lines; only those modules and
   their dependencies), and its mutants' `old` patterns follow the merged
   text. Re-run it with `--strict-listings` on the merge and record the
   table in the ADR. Why: a scratch draft that imports `Risch` redeclares
   the merged code (0022 and 0028R fail at BASE) or drifts from it
   silently (lead, 2026-11-18).
9. **Corpus reach is measured through the Lean entry points.** A corpus
   reach claim in an ADR (how many entries the change answers) is measured
   through the Lean entry points' checks themselves, not through prototypes
   or untrusted producers alone. Why: ADR 0022 planned 86 trig entries from
   a Python prototype that reduced the radicand to a squarefree polynomial;
   the signed-off design did not, and Hyp's `checkCurve` refused all but
   the 5 G0 entries (stop trigger 4; lead, 2026-11-13).
10. **Non-vacuity.** If any answer's meaning quantifies over all
    realizations, the ADR must state that a realization exists
    (non-vacuity), with a failure-site row "no realization exists". Why:
    ADR 0031's review H-1 found it missing; ADR 0009 had it as G5 (lead,
    2026-11-15).
11. **Routing changes test conservativity.** Any routing change must
    include a guard where the existing router answers through a producer
    (not only a direct answer), showing the new route leaves that answer
    intact. Why: conservativity proved but not tested has come up in
    ADR 0017 (M-2), ADR 0024 (L-1) and ADR 0028 amendment R (M-1) (lead,
    2026-11-15).
12. **Negative controls are non-vacuous.** A negative control must fail
    for a reason connected to what it tests, not because its input is
    trivially refused (e.g. the empty certificate is refused for every
    input, so swapping it in tests nothing). Show each control is
    non-vacuous: its perturbation is genuinely false, or its forgery is
    near an honest certificate. Why: ADR 0030 S7d review, M-1 (lead,
    2026-11-15).
13. **Implementations of a level's questions prove `ImplSound`, and
    `ImplDecides` for any completeness claim.** Every stage ADR that
    implements a level's questions must prove `ImplSound` for its
    implementations (`flatten_sound`'s obligation, ADR 0034): every
    explicit `no` an implementation returns is true. **Prefer a checkable
    negative answer (`.ans no`, re-checked); use `.no` only where the
    class has none.** An implementation that cannot decide returns
    `open`; its question is passed through and cited (an `unknown`). But
    an implementation that claims `no` falsely makes a composed run
    answer `notElementary` with nothing cited, and nothing checks this
    at run time. **A producer never determines a `.no`;** the stricter
    rule "untrusted producers sit only at leaf oracles, never inside an
    implementation" is kept, because it is easy to audit and one
    refactor away from the precise one. **Any completeness,
    `unknown`-iff or never-`unknown` claim also proves `ImplExact` and
    `ImplDecides`** (`flatten_complete`'s and `no_passthrough`'s
    obligations): without `ImplDecides`, a do-nothing implementation is
    exact and its composition "complete" while every run cites the upper
    question itself. Every class that can be cited (every leaf and every
    implemented class) has a realization-independent, faithful `Pess`
    (`PessFaithful`, with a question where it holds and one where it
    fails). Why: ADR 0034 §6.3, §7.2 (the `implNone`, `implLiar` and
    `implNone_not_decides` tests) and its reviews (lead, 2026-11-16).
14. **A new ADR's statement check joins ci.yml's statement step in the
    same merge that adds it to fullsuite.sh** (`ci.yml`'s trust-base
    self-tests step). Why: ADRs 0028R, 0031, 0031R, 0032 and 0033's
    statement checks ran only in `fullsuite.sh`, so no gate ran them,
    until `e332b8b` (lead, 2026-11-16).
15. **A signed generalization keeps its original's hypotheses.** Every
    hypothesis of a signed statement's original (e.g. a `K` text's ℚ
    original) appears in the generalized text, unless the ADR records
    why not (renamed, replaced by an equivalent, a type parameter).
    Run `python3 scripts/check_k_hyps.py <ADR> --allow <ADR's allow
    file>` and include its output; every absence it reports is either
    restored or listed, with its reason, in the allow file and the
    ADR. Why: ADR 0057's K0-H15 dropped `main`'s `hpn` (`p ∤ n`) and was
    false; it was found only when ADR 0058 part A's S2 tried to prove
    it (lead, 2026-11-29).
    - **Every implied-fact absence is a finding until disproved.** An
      allow-file entry for an absent implied fact (an `IMPLIED` line,
      allowed as `implied:g`) states why the statement genuinely does
      not need that fact. "The scope change" is never sufficient on
      its own (lead, 2026-12-02).
16. **Try an adversarial instance of every structure a hypothesis
    quantifies over.** For each hypothesis that quantifies over a
    structure (branches of `log` or of roots, exp/log structures and
    domains, realizations, run parameters such as producers), build by
    hand, before sign-off, an instance that meets every stated
    condition while being as unlike the intended one as the
    conditions allow (another branch, a shifted logarithm, a domain
    holding only the required germs), and check the conclusion
    against it. Record each instance tried, and its outcome, in the
    ADR's checklist. Why: ADR 0069's A6d-2-P (`trig_pullback_gen`)
    was signed off with `KHypsK`'s arbitrary branch `L` and a
    conclusion in the principal branch; `L = Log + 2πi` on the
    radicand meets `KHypsK` and flips the square root's sign, so the
    statement was false. It was found at the start of the build
    (ADR 0069 §22.11; lead, 2026-12-16).
17. **No signed statement relies on a section hypothesis it does not
    mention.** Lean includes a section `variable` in a theorem only if
    the statement mentions it (or, for instance binders, if what they
    depend on is included), so an unmentioned hypothesis is silently
    dropped and the statement claims more. State every hypothesis in the
    theorem itself, or put `include … in` before it. Run
    `~/scratch/adr65/scan_omit.py <draft>` (a heuristic; it skips
    instance binders and honours `include`) and record its output in the
    checklist. Why: ADR 0065 C6c-4b's signed `checkPlaceK_red` never
    mentioned `hR : R.Realizes σ`, so it held for any `DegOnePrime`, and a
    fake prime sending everything to 0 refuted it; pin binder checks
    compare two copies elaborated alike, so they cannot see this (ADR 0065
    §28.25; lead, 2026-12-19).
18. **A `Prop` structure named by a signed statement is body-pinned by its
    constructor's type**: `example : type_of% @S.mk = ∀ …, (field₁) → … →
    S … := rfl`, listing every field's type in order (field names are not
    compared). Its perturbation removes or weakens one field. When a
    perturbation's removed binder also takes an implicit argument out of
    the statement, pass that argument as `sorry` by name
    (`f (σ := sorry) sorry …`). Why: a structure has no body for `rfl`, and
    a field dropped from it weakens every statement that takes it (ADR
    0065 §28.30, `ModRed` and `GateAt`; lead, 2026-12-19).

## Lean conventions

- Differential fields use Mathlib's `Differential` (a `Derivation ℤ R R`) and
  the `′` notation (`open scoped Differential`). **Never** use
  `Derivation K K K` as the derivation of `K`: it is `K`-linear, which forces
  it to be zero.
- Write `Differential.logDeriv` (or `open Differential`). Plain `logDeriv`
  under only `open scoped Differential` resolves to the calculus `logDeriv`.
  Likewise never use `deriv` for the differential-field derivative; it is the
  real-analysis one.
- `structure … : Prop` cannot have data fields. Structures carrying data
  (towers, monomial descriptions) are `Type`-valued; use `Nonempty` for
  existence.
- Build on Mathlib's Liouville development
  (`Mathlib/FieldTheory/Differential/Liouville.lean`): `IsLiouville` (a
  descent property, coefficients in the base field), `IsLiouville.trans`
  (needs `ContainConstants`), `isLiouville_of_finiteDimensional`. Extend it;
  don't write a parallel theory.
- Mathlib has no derivation on `RatFunc`, `FractionRing`, or localizations;
  the project builds this (`Risch/Rational/Derivation.lean`).
- Executable code and specifications are separate: computable `def`s with
  proofs relating them to Mathlib's noncomputable objects.
- `Risch.RatFn`'s `=` is **representational** equality (`1/2 ≠ 2/4`).
  Checkers and soundness statements compare `RatFn` values with
  `RatFn.Equiv`, or with `=` only after `RatFn.normalize`, never with `=` on
  unnormalized data.
- Kernel-side checks (`decide +kernel`) must not compute gcds. Certificates
  carry Bézout coefficients and similar evidence, so the kernel only
  multiplies and compares (ADR 0003 §6).
- Negative kernel tests (`decide`/`by rfl` on a checker) must be stated as
  `check … = false`, which the kernel proves; stating a false certificate
  as `= true` fails with "stuck", not "false", so it cannot serve as a
  negative control. (Found by the number-fields spike, 2026-11-15.)
- New test files import only the Risch modules they use (`import Risch.X.Y`),
  never all of `Risch`: the whole library costs about 5.45 GB per Lean
  process, against `run_tests.py`'s 6,144 MB per-job cap, where a narrow
  import costs about 3.9–4.5 GB. Scripts that generate test files emit
  narrow imports too. Exception: a file whose header states why it needs all
  of Risch (e.g. `Test/Axioms.lean`). (Lead, 2026-11-17.)

## Mathematical sources

Papers are in `sources/` (manifest: `sources/SOURCES.md`), with reading order
in `bibliography/README.md`. **Copyrighted sources** (publishers' PDFs, books,
anything not under an open licence) live in `~/sources-local/`, outside the
repository and any checkout. They are never committed: read them from there,
and never copy them into a worktree, `sources/` or a commit. Each one is
recorded in `sources/SOURCES.md` as a bibliographic entry only (authors,
title, venue and year, DOI or link, local path, what it is used for), taken
from the file's own first page, not its filename.

- **Adding a source:** put the untouched PDF in `~/sources-local/originals/`,
  then run `~/sources-local/ocr-sources.sh`. It writes a copy with a text layer to
  `~/sources-local/` (`ocrmypdf --skip-text --optimize 0`: pages that already have
  text are kept and the page images are untouched). Then record that copy in
  `sources/SOURCES.md`: its SHA-256, and a text layer of "OCR" (added by the script)
  or "native" (already in the original).
- **OCR text layers are for searching only** (`pdftotext`, `grep`). Check exact
  statements, formulas and page citations against the page images.

When formalizing a paper lemma, read the actual
PDF, cite page and proposition numbers, and add a row to `notes/lemma-map.md`
(paper reference → Lean name → status). Bronstein's *Symbolic Integration I*
(2nd ed.) is `~/sources-local/bronstein-symbolic-integration-i.pdf`; its text
layer is OCR, so check garbled formulas against the page image. Don't cite
any source from memory as if verified; mark a citation you have not checked
against the PDF "unverified." Citations use the printed page numbers of the
edition listed in SOURCES.md, never PDF page indices.

**Schanuel's conjecture** (lead, 2026-12-13) is claimed proved by OpenAI (`openai/math` `0a7d702`;
the formal proof is external and **not imported**). Multiple independent kernel checks have passed;
the final whole-closure Lean kernel replay and human review of the paper are pending (Andrew
Sutherland's page <https://math.mit.edu/~drew/schanuel/>, last updated 2026-12-12 22:01 UTC;
`notes/2026-12-13-schanuel-claim.md`). It may be planned around as very likely true, but it is
**never an axiom** (rule 3): in Lean it is the proposition `Risch.Transcendence.SchanuelConj`, and our
results that use it stay conditional on `SchanuelConj`, taken as an explicit hypothesis.

**Mathlib gaps are recorded (lead, 2026-12-10).** Whenever you work around a
gap in Mathlib, append an entry to `notes/mathlib-feedback.md`. A gap is
something Mathlib lacks, or has but cannot compute usefully: a noncomputable
definition, slow compiled or kernel code, missing theory. The entry gives what
is missing, where you hit it (ADR and file), your workaround and its rough
cost. Computational gaps matter most to the Mathlib maintainers. The note is
feedback for them.


## Current state (2026-11-06)

Pointers only; the ADRs and `PLAN.md` hold the decisions and the history.

- **Done:** Phases 1–2 (ADRs 0002–0004). Phase 3 (ADR 0005), tag `v1.0` (2026-11-06): `risch`
  sound on regular exp/log towers, total on log towers, `unknown` only as Bronstein's §7.3
  heuristic's failure (with the iff).
- **ADR 0006 Part A (the structure theorems, the tower check): done on branch
  `structure-descent`, awaiting the gating review; not merged.** Thm 9.3.1 by tower descent
  (constants ℚ), Cor. 9.3.1, `checkTower` proved correct, and the switch: `risch` now checks the
  tower and answers `invalidTower` on an irregular one, so the headlines hold on every tower
  except `risch_correct`/`risch_correct_logTower`, which keep `IsRegularTower`.
- **Next:** the gating review of Part A, then landing it. After it: Part B (the `unknown` gap;
  its spike, ADR 0006), P14 (the fast producer, `notes/p14-slow-inputs.md`), and the suite/CI
  profiling and CI proposal (ADR 0006, "After Part A lands"). The algebraic case is at the scoping
  stage (`notes/research/algebraic-case-bronstein-1990.md`,
  `notes/research/v2-structure-theorems.md`).

Need human decisions:

- **`formal-spec.md` §7:** Q5 (field vs function statements), Q6 (certificate format beyond
  rational integration).
