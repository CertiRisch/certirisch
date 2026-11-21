# Pre-release plan: third-party material and the repository's history (2026-11-21)

The lead's decisions of 2026-11-21: copyrighted sources live in `~/sources-local/` and are never
committed (CLAUDE.md, "Mathematical sources"; their bibliographic record is
`sources/SOURCES.md`, "Catalogue of `~/sources-local/`"). Step 1 below is done; the history
rewrite waits for publication.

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
   worktree and its 469 branches keep working against it. Which branches and tags to publish is
   decided then (at least `main` and the release tags).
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
- **Other third-party files**: re-run the licence inventory just before publication (any file
  added under `sources/`, `corpus/` or elsewhere since 2026-11-21).
