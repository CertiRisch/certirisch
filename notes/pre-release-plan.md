# Pre-release plan: third-party material and the repository's history (2026-11-21)

The lead's decisions of 2026-11-21: copyrighted sources live in `~/sources-local/` and are never
committed (CLAUDE.md, "Mathematical sources"; their bibliographic record is
`sources/SOURCES.md`, "Catalogue of `~/sources-local/`"). Step 1 below is done; the history
rewrite waits for publication.

**Status (2026-12-03): publication is paused until milestone 3 (ADR 0060, all superelliptic
curves) is merged** (the lead, 2026-12-03). §2's procedure was executed and rehearsed on
2026-12-03 and pushed nowhere; §4 records it as scripts (`notes/pre-release/`) to be redone from
a fresh mirror at publication time. Before publishing, the README draft's status table must be
updated to milestone 3's results (§4, step P8).

## 1. Licences of the third-party material in the repository

None of the copyrighted books and papers in `~/sources-local/` was ever committed: `git log --all
--diff-filter=D -- 'sources/*'` showed no deletion before step 1, and their paths have been in
`.gitignore` since they moved (2026-11-08). The question was the PDFs committed under `sources/`.
Licences are as stated in or for each file ("likely": not legal advice). arXiv licences are from
arXiv's own metadata (OAI-PMH, `metadataPrefix=arXiv`), read on 2026-11-21.

**Keep** (openly licensed, committed with their licence):

| Path | Work | Licence |
|---|---|---|
| `sources/arxiv2510.pdf` | Jaoui & Kirby, arXiv:2510.26248 | CC BY 4.0 |
| `sources/chen2022-stability.pdf` | Chen, arXiv:2202.06305 | CC BY 4.0 |
| `sources/du-gao-li-li-complete-reduction-for-derivatives-in-a-primitive-tower.pdf` | Du, Gao, Li & Li, arXiv:2510.13456 | CC BY 4.0 |
| `sources/sympy-1.14.0-test_rationaltools.py`, `sources/sympy-1.14.0-LICENSE.txt` | SymPy 1.14.0 test file | 3-clause BSD (licence alongside) |
| `sources/rubi-algebraic/`, `sources/rubi-trig/` (each with `LICENSE`, `SHA256SUMS`) | Rubi's test suite | MIT, ©2018 Rule-based Integration |
| `corpus/LICENSE-rubi-testsuite.txt` and the corpus files derived from Rubi and SymPy | integrands parsed from the files above | MIT / BSD, as their sources |

**Removed from `main` on 2026-11-21** (step 1; copyrighted, no licence permitting redistribution):

| Path (git blob, the only version in history) | Work | Likely status |
|---|---|---|
| `sources/raab2013.pdf` (`065c0fe0`) | Raab, arXiv:1305.1481 | arXiv's non-exclusive licence: rights granted to arXiv only |
| `sources/hebisch2021.pdf` (`4ce826c7`) | Hebisch, arXiv:2104.06226 | same |
| `sources/lie2018.pdf` (`4bd0478e`) | Khovanskii, arXiv:1808.06326 | same |
| `sources/risch1969.pdf` (`faacfbe3`) | Risch, *Trans. AMS* 139 (1969) | ©AMS; JSTOR scan |
| `sources/risch1970.pdf` (`6ba0ded8`) | Risch, *Bull. AMS* 76 (1970) | ©AMS |
| `sources/rosenlicht1972.pdf` (`d0947c31`) | Rosenlicht, *Amer. Math. Monthly* 79 (1972) | MAA; JSTOR scan |
| `sources/rosenlicht-1976.pdf` (`ac9bf4f5`) | Rosenlicht, *Pacific J. Math.* 65 (1976) | free to read; not a licence to redistribute |
| `sources/marchisotto.pdf` (`6aa3a16d`) | Marchisotto & Zakeri, *College Math. J.* 25 (1994) | MAA; JSTOR scan |
| `sources/trager1984-thesis.pdf` (`e798b3d2`) | Trager, MIT thesis (1984) | © the author; permission granted to MIT only |
| `sources/kauers2008.pdf` (`59b7dfa3`) | Kauers, ISSAC '08 | preprint of an ACM paper |
| `sources/xu2021-verified-integrals.pdf` (`ab322138`) | Xu, Li & Zhan, LNCS (2021) | authors' copy of a Springer paper |
| `sources/hku1996-integration-finite-terms.pdf` (`e514ff9b`) | Siu, in *Vita Mathematica* (MAA, 1996) | scan of a book chapter |
| `sources/bronstein1998-tutorial.pdf` (`4113bd8a`) | Bronstein, ISSAC '98 tutorial | author's notes, no licence stated |
| `sources/conrad-elemint.pdf` (`3a6c98ce`) | Conrad, notes | author's notes, no licence stated |
| `sources/churchill2006.pdf` (`029c7836`) | Churchill, KSDA notes (2006) | author's notes, no licence stated |
| `sources/davenport2016.pdf` (`f5393b8d`) | Davenport, ICMS 2016 slides | author's slides, no licence stated |

Full blob IDs: `git rev-list --all --objects -- 'sources/*.pdf'` on any clone before the rewrite
(each removed path has exactly one blob in history). Where an author's page grants reuse, a file
can come back with that licence after a check.

**Step 1, done (2026-11-21):** the 16 PDFs were copied to `~/sources-local/` (each SHA-256 equal
to the committed file's) and `git rm`'d; their paths are in `.gitignore`; their SOURCES.md rows
became bibliographic entries with DOIs, arXiv abstract pages or author pages; the notes citing them
point at `~/sources-local/` (except the verbatim review notes, rule 10, and logs of commands run at
the time); `bibliography/references.bib` marks them `localcopy`. Nothing that runs reads them (no
script, Lean file or `ci.yml` step; `scripts/test_docs_only.sh` names `sources/risch1969.pdf` only
as a synthetic path). `scripts/ci_local/docs_only.sh` does not count a PDF deletion or
`.gitignore` as documentation, so step 1 merged through `scripts/ci_local/gate_merge.sh`.

## 2. Publication plan (when the project is published)

1. **On a fresh mirror clone**, never in the working repository or a session's worktree:
   `git clone --mirror git@github.com:mctague434/risch.git risch-public.git`, then
   `git filter-repo --invert-paths --paths-from-file removed.txt` with the 16 paths above
   (and any found by the pass in §3). Keep filter-repo's `filter-repo/commit-map`.
2. **Push the filtered history to a new public repository.** The current private repository
   stays unchanged and private: no force-push (the "never force-push" rule stands), no stale
   `refs/pull/*`, cached views or forks on GitHub carrying the old objects, and every session's
   worktree and its branches (469 when this was written; 625 on 2026-12-03, plus `refs/keep/*`)
   keep working against it. **Decided (the lead, 2026-12-03): publish only `main` and the release
   tags** (no branches, no `refs/keep/*`).
3. **Publish the commit map** as `notes/history-rewrite-map.txt` in the public repository
   (old SHA → new SHA). Every commit SHA changes, so the CI records `notes/ci-runs/<sha>.md` and
   the tags `v0.1`…`v2.0` name old commits; the records keep their old names, and the map links
   them. A record's "identical tree" claim carries over only for trees that never contained a
   removed file; commits before 2026-11-21 that had `sources/` PDFs get new trees.
4. **Verification** on the filtered mirror, before the first push:
   - `git rev-list --objects --all | git cat-file --batch-check` lists none of the 16 blob IDs
     above (exact match on the full IDs);
   - `git log --all --oneline -- <each removed path>` is empty;
   - the only PDF blobs left are the three CC BY files' (`6b7703a3` arxiv2510, `d33d9e45` chen2022,
     `bb8e14b9` du-gao-li-li);
   - a fresh clone of the result builds (`lake build`), `scripts/ci_local/docs_only.sh` and its
     self-test pass, and the statement checks pass (one `scripts/ci_local.sh` run on the published
     `main`, its record kept);
   - the commit map covers every published commit.
5. **Fallback, lossy:** one squashed initial commit. It loses the history, including the CI
   records' provenance, so only if the rewrite runs into trouble.

## 3. Pending pre-release pass

- **Long verbatim quotations in the notes.** Some notes transcribe passages from copyrighted
  sources (e.g. `notes/research/rosenlicht-1976-read.md`, page-by-page reads of Bronstein and
  Trager). Short quotations with citations are normal; a pass looks for long verbatim runs
  (e.g. a script comparing the notes against the sources' text layers in `~/sources-local/` for
  shared runs of 40+ words) and paraphrases or trims them. Anything found that cannot stay goes
  into `removed.txt`'s history rewrite as a blob replacement (`git filter-repo --replace-text`),
  decided case by case.
  **Done 2026-12-03 (the pre-publication audit):** `notes/pre-release/verbatim.py` compared the
  text layers of all 59 files in `~/sources-local/` with every version of every `.md`, `.lean`,
  `.txt` and `.bib` file in history (8,719 blobs): **no shared run of 40+ words**. On `main` the
  longest is 37 words (a cited Bronstein quotation, `notes/reviews/2026-11-06-adr0006-v3.md`); all
  21 runs of 20+ words are short cited quotations. Controls: a planted 60-word passage is found, a
  30-word and a shuffled one are not. Limit: words only (letters), so transcribed formulas are not
  compared. Re-run at publication on the notes added since.
- **Other third-party files**: re-run the licence inventory just before publication (any file
  added under `sources/`, `corpus/` or elsewhere since 2026-11-21).
  **Done 2026-12-03:** Rubi's test suite (MIT, `sources/rubi-*/LICENSE`, corpus notice), SymPy
  (3-clause BSD: `sources/sympy-1.14.0-LICENSE.txt`; the 22 `corpus/explog.json` entries from
  `test_risch.py` get a notice in the public copy, §4 P5), three CC BY 4.0 arXiv PDFs; no vendored
  code. The project itself had no licence: Apache-2.0 in the public copy (§4 P4). Also checked: none
  of the other 43 files in `~/sources-local/` was ever committed (blob hashes against all 33,805
  objects, and file names against all paths); no tokens, keys or session transcripts in any blob
  (`notes/pre-release/secrets.py`). Kept as they are (the lead, 2026-12-03): the author email on
  every commit (mapping it to a GitHub noreply address through filter-repo's mailmap stays
  possible) and the `/home/claude` paths.
- **Binary distribution: the legal checklist (the lead, 2026-12-15; ADR 0070 §11, stage UP).** Before the
  first wheel is published:
  - **GMP (LGPL-3.0) is statically linked** into `certirisch` (kept static, the lead). The wheel's
    `THIRD_PARTY_NOTICES.txt` carries GMP's LGPL-3.0 and the GPL-3.0 text it refers to, and states that the full
    source at the release tag and the build instructions allow relinking with a modified GMP (LGPL-3.0 §4).
    **Check that statement before publishing.**
  - **The bundled notices are complete:** CertiRisch (Apache-2.0), the Lean 4 runtime and Batteries
    (Apache-2.0), Mathlib (Apache-2.0), CompPoly (Apache-2.0; confirmed from its `LICENSE`, 2026-12-16), libuv (MIT),
    SymPy and mpmath (BSD-3-Clause).
  - **The logo and avatar** (`assets/`). **Closed 2026-12-15 (the lead):** AI-generated with Google Gemini (Nano
    Banana), then cropped. Under current US law, purely AI-generated images are not copyrightable, so they are
    **not** licensed under Apache-2.0 or CC. The README's licence section and `THIRD_PARTY_NOTICES.txt` state
    their provenance and carry the usage note: "The CertiRisch name and logo identify this project; please don't
    use them in ways that suggest endorsement."
  - **Licence files on main (the lead, 2026-12-18):** `LICENSE` (the pinned Apache-2.0 text), `NOTICE` (the copyright
    line, Apache convention), `THIRD_PARTY_NOTICES` (Rubi, SymPy, the CC BY papers; the binary's statically linked
    GMP 6.3.0 with relinking steps, the Lean runtime and libraries, lean4-cli, libuv, mimalloc, LLVM's C++ runtime;
    the logo's usage note). `prepare_public.sh`'s P4 now only checks `LICENSE`'s checksum when it is already there.
    **Open for any binary release** (not for a source-only snapshot):
    - **mimalloc's exact notice:** `THIRD_PARTY_NOTICES` §2.5 copies mimalloc's MIT licence from another build's copy
      ("Copyright (c) 2018-2025 Microsoft Corporation, Daan Leijen"); check it against the mimalloc version in the Lean
      runtime of the release's toolchain.
    - **GMP's source offer** (LGPL-3.0 §4 and GPL-3.0 §6 for the statically linked GMP 6.3.0): bundle GMP's source
      with the binary or give a written offer; `THIRD_PARTY_NOTICES` §2.1 only points to gmplib.org.
  - **The PyPI name** `certirisch`: checked by the lead. **2026-12-16 (the lead):** PyPI and TestPyPI accounts
    are created, with 2FA on; `certirisch` is still free on PyPI (404 on 2026-12-16). Publishing steps: P11 below.
- **A README line for P8 (the lead, 2026-12-13; ADR 0067 §12).** The README's statement of what is proved
  gets one line on the algebraic side:
  > The algebraic integrator's realization-based claims (milestones 1–4: every answer holds in every realization
  > of the curve, `CompleteOn`/`CompleteOn2`) are proved, and they are not vacuous: concrete realizations
  > (`ℂ(z, Y)` with `Y` a branch of `y`) exist for all inputs in milestones 1–3's scopes (and the S3 part of
  > milestone 4's); class-P inputs await A8-B′ (ADR 0067).

  **Status (2026-12-14):** ADR 0067's stages A8-R (merge `ed4c2eac`, record `fcaf4579`: `germReal`,
  `realization_exists`, `sound_M1`..`sound_M4` on `y² = x³ + 1`) and A8-B (this merge: `realization_superM1` for
  milestones 1–2's scopes, `realization_S3` for milestone 3's and the S3 part of milestone 4's) are on `main`. The
  wording above is the lead's (2026-12-14). Milestone 4's class-P inputs (plane curves, not superelliptic) have no
  realization proved yet: A8-B′, deferred until class C's C2.

## 3b. The single path to the public repository (the lead, 2026-12-18)

Three scripts in `notes/pre-release/`, replacing §4's procedure:
- `prepare_public.sh WORK`: a fresh mirror clone of the private repository, `main` only (no other branch, no tag);
  filter-repo removes every `sources/*.pdf` from all history; further passes rewrite the commit ids
  `scripts/test_preflight.sh` replays, to a fixed point; **no commit is added**, so the public history is a
  deterministic function of the private main (everything the public copy needs is on the private main itself).
- `verify_public.sh WORK`: refs, no PDF (path and content), gitleaks with a planted-token control, the licence files,
  README checks, the public tree's `test_docs_only.sh` and `test_preflight.sh`, the rewrite map, **determinism** (a
  second independent run from the same source commit) and **fast-forward** against the public `main`.
- `publish_public.sh WORK`: refuses without a terminal or under CI, re-verifies, and pushes `main` only after the
  person types `publish <sha12>`; never forced.

**First full dry run (2026-12-18, source `pub-pipeline` `e7523dab`):** prepare 1 m 28 s (P3's fixed point after 4
passes); verify 6 m 37 s, every check passed except the README's draft marker (the lead's review, P8) and the public
repository (`git@github.com:CertiRisch/certirisch.git`: "Repository not found"). Determinism: the repeat run gave the
same public main `84e3c252`. Fast-forward: a run from the parent commit gave `45b3000e`, an ancestor of `84e3c252`.

**First publication (2026-12-18):** the lead ran `publish_public.sh` on `~/scratch/publish-20261218b`: public `main`
`163e9fba3edf77903e9467ad12fd4ddb5fe01760` (from private `main` `5d6bbdb4`) at `CertiRisch/certirisch`, pushed through
its own deploy key (`~/.ssh/id_ed25519_certirisch`, the `~/.ssh/config` alias `github-certirisch`).

**The daily re-run** (`notes/pre-release/daily_public.sh`; user crontab, 05:17 local, after the 03:30 daily full run):
prepare and the full verify on the private `main` into `~/scratch/publish-daily/<UTC date>`, with the scripts from
`origin/main`; one status line in `~/scratch/publish-daily/last`: `UP-TO-DATE`, `READY` (verify passed, new commits;
the line gives the publish command) or `FAIL`. **It never pushes:** each push is the lead's, through
`publish_public.sh` and its typed confirmation. The main session reads `last` each morning with `daily.last` and
reports anything but `UP-TO-DATE`. Tested 2026-12-18: `UP-TO-DATE` against the published main (the prepare
reproduced `163e9fba` exactly), and `READY` from a branch one commit ahead (verify passed, fast-forward of the public
main).

**Proposal, not adopted (for the lead): a safe automatic variant.** Push without a person only when every one of these
holds, and otherwise leave the run `READY` for the lead:
1. verify passed in full (determinism, fast-forward, no PDF, gitleaks with its control, the licence files, README
   checks, the public tree's self-tests);
2. the private `main` it was built from has a passed local CI record for its tree, or differs from one only by
   documentation-only commits (`docs_only.sh`);
3. **a day's delay:** the same candidate (same public `main`) was already `READY` on the previous run and nothing
   vetoed it: the lead can stop it by creating `~/scratch/publish-daily/HOLD`;
4. an explicit switch: `~/scratch/publish-daily/AUTO` exists (absent by default);
5. the push is `main` only, never forced, through the deploy key that can write only `CertiRisch/certirisch`.
Every automatic push is announced in `last` and in the morning report. Even then a bad commit can only be undone by a
new commit, since the history is never rewritten.

## 4. The publication procedure, executed and rehearsed (2026-12-03)

The lead's instructions (2026-12-03): §2 as updated by the pre-publication audit; filter a fresh
mirror clone, never the private repository; remove the 16 PDFs from all history; keep the author
email; publish only `main` and the release tags; before pushing, add a root `LICENSE`
(Apache-2.0, as Mathlib), a SymPy notice in `corpus/`, the logo, and the README; leave the
`/home/claude` paths. Then publication was paused until milestone 3 is merged. Nothing was pushed
anywhere public.

### 4.1 Redo it at publication time

The procedure is two scripts, kept here so that it can be redone from a fresh mirror:
`notes/pre-release/prepare_public.sh` and `notes/pre-release/verify_public.sh`. They need
`git-filter-repo` (`python3 -m venv V && V/bin/pip install git-filter-repo`; the rehearsal used
`a40bce548d2c`), Pillow, `curl`, and the logo's source image (below).

| step | what | how |
|---|---|---|
| P0 | before: re-run §3's two passes on the notes added since 2026-12-03 (`notes/pre-release/verbatim.py`, `secrets.py`) and the licence inventory | anything found that cannot stay is added to `removed.txt` or a `--replace-text` rule, decided case by case |
| P1 | fresh mirror; **remove its `origin` first** (a mirror's `git push` would mirror-push to the private repository and delete its branches); delete every ref except `refs/heads/main` and `refs/tags/v*` | `prepare_public.sh WORK_DIR` (a new directory, e.g. `~/scratch/publish-YYYYMMDD`) |
| P2 | remove the 16 PDFs: `git filter-repo --force --invert-paths --paths-from-file removed.txt` (`--force` because the remote was removed on purpose; the 16 paths are in the script) | same script |
| P3 | working clone `wt-public` of the mirror (its `origin` is the local mirror), committer `Carl McTague <carl.mctague@bc.edu>` | same script |
| P4 | `LICENSE`: Apache-2.0, verbatim from `https://www.apache.org/licenses/LICENSE-2.0.txt` (SHA-256 `cfc7749b96f63bd3…`, checked; Mathlib's copy differs only in the appendix's placeholder brackets) | same script |
| P5 | `corpus/LICENSE-sympy-test_risch.txt`: a preamble naming the 22 `corpus/explog.json` entries from SymPy 1.14.0's `test_risch.py`, then `sources/sympy-1.14.0-LICENSE.txt` verbatim (the script stops if the count is no longer 22) | same script |
| P6 | `notes/history-rewrite-map.txt`: filter-repo's `commit-map` and `ref-map` with a header (§2.3) | same script |
| P7 | `assets/certirisch-logo.png`: 640×640 PNG (the lead, 2026-12-13; was a JPEG), no ancillary chunks (no EXIF, XMP or ICC profile), from `~/scratch/publish/logo-source.jpg` (SHA-256 `66ac6da0b1f667b4…`, a copy of `~/risch/standing-on-the-shoulders-of-giants.jpg`, 719×719, 596 KB; **never committed to the private repository**, the lead) | same script |
| P7b | **`scripts/test_preflight.sh`'s replayed commits under their new ids** (approved by the lead, 2026-12-03): the self-test replays commits by fixed id (2026-12-03: `e20a78d`, `7ad4843`, `43bcdf6c`), which the rewrite renames, so the first local CI run on the rewritten `main` failed there (record below). The script **regenerates** the substitution: every id `test_preflight.sh` executes is looked up in the commit map and replaced throughout that file, after checking that the files the test reads are identical at the old and new ids; which ids are executed is decided by `notes/pre-release/exec_ids.py` (the lead, 2026-12-13: an argument of any `git` command or of any shell function the file defines, naming a commit of the private repository; it replaced a pattern naming the helpers one by one, which missed `row0051`; self-test `notes/pre-release/test_exec_ids.sh`); it then runs the self-test, and **stops if any other script executes a fixed id** (that would need its own sign-off). Ids in comments elsewhere (gate records cited in `run_tests.py` and others) stay: the map resolves them | same script |
| P8 | **the README**: since 2026-12-13 the draft is `README.md` on `main` (the v2.0 README moved to `notes/README-v2.0.md`, the lead, F3), so the mirror carries it with its `BEFORE PUBLISHING` marker. After the lead's review and approval: delete the marker line in `wt-public`, commit, and `git push origin main` (the local mirror); a README-only change is documentation-only, so P9's record still covers the code | by hand |
| P9 | the checks (§2.4 and more): `verify_public.sh WORK_DIR` (below), then local CI on the public `main` from a fresh clone of the mirror with every lane forced: `git clone WORK_DIR/risch-public.git WORK_DIR/wt-verify && cd WORK_DIR/wt-verify && CI_LOCAL_ROUTECHECK=always CI_LOCAL_MUTATE_SELFTEST=always CI_LOCAL_LEAN=always CI_LOCAL_STATEMENTS=always scripts/ci_local.sh <public main>`; commit its record to the public `main` | `verify_public.sh`, `ci_local.sh` |
| P10 | push the mirror's `main` and tags to the new public repository (the lead creates it; sessions' tokens are read-only) | the lead |
| P11 | **the PyPI release** (the lead, 2026-12-16). (a) Create `CertiRisch/certirisch` on GitHub. (b) On **both** PyPI and TestPyPI, add a *pending* trusted publisher for project `certirisch`: owner `CertiRisch`, repository `certirisch`, workflow file **`release.yml`** (`.github/workflows/release.yml`, ADR 0070 §11, proposed for sign-off with stage UP), environments `testpypi` and `pypi` respectively (the environment with the lead as required reviewer; names approved by the lead, 2026-12-16). (c) Upload to **TestPyPI first** and check `pipx install --index-url https://test.pypi.org/simple/ --pip-args="--extra-index-url https://pypi.org/simple/" certirisch` (the dependencies come from PyPI); (d) then PyPI | the lead (accounts, repository, publishers); the release workflow (uploads) |

`verify_public.sh` checks, and exits 0 only if all pass:
the mirror has no remote and only `main` and `v*` tags, every tag on `main`; none of the 16 blob ids
is reachable (control: all 16 exist in the private repository); no commit touches a removed path
(control: the private repository has 32); the only PDF blobs, by path and by content (`%PDF`), are
the three CC BY files (`6b7703a3`, `bb8e14b9`, `d33d9e45`); the commit map covers every published
commit except the ones added after the rewrite, and names no unpublished one; `LICENSE`'s
checksum; the SymPy notice; the logo a 640×640 PNG with no ancillary chunk, and no JPEG logo (since
2026-12-13; before, a 640×640 JPEG with no metadata); `test_docs_only.sh` and
`test_preflight.sh` pass on the public tree; `README.md` has no `BEFORE PUBLISHING` marker.

### 4.2 The rehearsal's results (2026-12-03)

- **First run, by hand** (`~/scratch/publish/`): private `main` `690a53a6` → rewritten `d69f6d6f`;
  5,414 commits kept (none dropped), the 9 tags rewritten, the pack 43.3 → 27.9 MiB. filter-repo
  reported 7 short ids in commit messages that name commits on dropped branches
  (`1a7e4e4`, `db1a20e`, `63da9bb`, `59346ddc`, `d48bba81`, `fde26ca96b511e5d`, `7968e45c`); they
  stay as written. Five commits added (P4–P7b), public `main` `ffca1e0a`.
- **Rehearsal of the scripts on a second fresh mirror** (`~/scratch/publish-rehearsal/`):
  `prepare_public.sh` reproduced the first run exactly: the same rewritten commit
  (`690a53a6 → d69f6d6f`) and, after its five commits, the **same tree** as the hand-made `ffca1e0a`
  (`72aa9b87`). P7b regenerated the same three substitutions (`e20a78d → fee3e3fd`,
  `7ad4843 → e718f02e`, `43bcdf6c → 5dcecab6`; `test_preflight: all cases ok`).
  `verify_public.sh` on it: **all checks ok** (exit 0).
- **Negative controls of `verify_public.sh`** (rule 9b: near-honest forgeries of the rehearsal's
  copy), each rejected by its intended check, exit 1: (a) `sources/risch1970.pdf`'s exact blob
  re-added in a commit on `main`: 4 checks fail (the blob, the path, the PDFs by path and by
  content); (b) a stray branch in the mirror: the refs check fails; (c) the logo re-saved with one
  EXIF field: the metadata check fails; (d) the README draft with its marker as `README.md`: the
  README check fails, and passes without it.
- **Local CI** (P9, full lanes, from fresh clones of the mirror):
  - `c37f4559` (before P7b): **FAILED** at the host self-test `test_preflight.sh` (exit 2:
    `fatal: invalid object name 'e20a78d'`); the container was not started. Record kept:
    `~/scratch/publish/records/c37f45595a64043c3ffe22e6fb208ba3f8568b78.md`.
  - `ffca1e0a` (with P7b): **FAILED on a time limit only** (wall time 1h06m14s; `Busy: yes`: up to 29
    active lean/lake processes outside the container). Steps 1–7 (the build, the sorry scan, the
    imports, the axiom audit, the lemma map, …), 9–11, 15, 18 and 20–23 passed; step 8 (trust-base
    self-tests) failed on one of 75 scripts, `scripts/test_s2b_statements.py`, which timed out at
    its 900 s limit; steps 12–14, 16, 17 and 19 (the test files' timed phase) were skipped after it.
    Not caused by the rewrite: the private `main`'s own gate of 2026-12-03 15:37 (run
    `2e3f0b5c`) passed that script in 896.2 s, 4 s under the limit; its times grew from 199 s
    (2026-12-01) to 576–738 s (2026-12-02/03 overnight; 350–390 s on a quiet machine) as S2b's
    statement additions merged. Reported to the lead as a finding for `main`. Not re-run: publication
    is paused, and P9 runs local CI again at publication time. Record kept:
    `~/scratch/publish/records/ffca1e0a88b090219aa65a496172493745910e25.md`.
- Working copies (scratch, not durable): `~/scratch/publish/` (first run, `ci_local-*.log`,
  `records/`), `~/scratch/publish-rehearsal/`, the audit's outputs `~/scratch/audit-pub/`.

## 5. At each release: the benchmarks (the lead, 2026-12-22)

- **MIT Integration Bee, indefinite integrals** (a fixed benchmark). The 284 indefinite problems of the posted
  qualifier and round sets, 2010–2026, with the published answers.
  - **Private:** the problem sets are MIT's and not under an open licence, so the PDFs and the corpus stay in
    `~/sources-local/mit-integration-bee/` (`benchmark/`), never in the repository.
  - **Rerun at each release** on the release binary: `benchmark/bee.sh BINARY <version>` (a light job). It reports
    by outcome: printed and agreeing with the published answer up to a constant; printed and correct where the
    published answer is not; root sums; proved but not printed; not elementary; refused, by reason; time limit. It
    also reports the change from the previous release. Every printed formula is also checked against the integrand,
    independently of the tool.
  - **Report** the numbers, and how they moved, with the release.
  - **Preview.3** (`a12cd43e8`, default 60 s limit): 171 agree with the published answer; 7 differ, with the tool
    correct (2 published misprints, 3 published answers valid only on an interval, 2 comparison noise); 2 root sums;
    7 proved but not printed; 85 refused; 12 time limits. No wrong printed formula.
- **The FriCAS-gap entries** (the 20 of the CHANGELOG): rerun at `--time-limit 300` and at the default limit.
