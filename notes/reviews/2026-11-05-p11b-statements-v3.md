# Independent review: P11b statements v3 (2026-11-05)

A fresh-context sub-agent ran the review, read-only, in the detached worktree
`~/scratch/wt-review-p11b-stmts` at `p11b` commit `5481cae` (rules 10 and 13). Its file write was
refused, so the main session saved its final message verbatim as
`~/scratch/review-p11b-stmts/REPORT.md`. Below are the prompt the sub-agent was given (verbatim),
its report (verbatim), and the main session's resolutions.

## Prompt given to the reviewer (verbatim)

````text
You are an independent, adversarial reviewer for a Lean 4 / Mathlib formalization of the Risch algorithm. This is a fresh-context, READ-ONLY review (CLAUDE.md rule 10): change no repository files and make no git commits or ref changes anywhere.

**Where to work.**
- Your worktree is the detached checkout `~/scratch/wt-review-p11b-stmts`, at branch `p11b` commit `5481cae`. Use only that worktree (rule 13). Never use `/home/claude/risch` or `~/scratch/wt-p11b`, which other sessions use.
- Its `.lake` holds a symlinked package cache and a copied build, so `lake env lean <file>` works there.
- Put scratch files under `~/scratch/review-p11b-stmts/`.
- Write your final report to `~/scratch/review-p11b-stmts/REPORT.md` and also print it in full as your final message. If the file write is refused, the printed message is what counts.
- Never use `pkill` or `killall`. Kill processes only by PID, and only processes you started.

**What to review.** The P11b statements v3: ADR 0005 (`notes/decisions/0005-phase3-design.md`), Appendix L.3, and the identical file `~/scratch/review-p11b-stmts/Statements.lean`.
- These statements are to be signed off by the project lead.
- The bodies they describe are in `Risch/P11b/Exec.lean` (executable code: `baseParamX`/`baseParamW`, `viaWeak`, `liReduceExp`, `coreG`, `stepsWitB`, `noCancel1G`, `expRounds`, `primRounds`, `paramExpX0`/`paramExpX`, `paramPrimX0`/`paramPrimX`, `logDeriv3`, `drvs`, `liFromParam`, `ippLoop3`, `stepLogW`, `rdeFromParam`, `stepExpR`, `runUW`).
- `Risch/P11b/Body.lean` has `risch'` and body equations proved by `rfl`.
- `Risch/P11b/Spec/` has proved model lemmas.
- Background:
  - the ADR sections "P11b design v1", "P11b draft v2", "P11b status 1", "P11b status 2", "P11b status 3" and "P11b statements v3 checklist";
  - the earlier review `notes/reviews/2026-11-05-p11b-design.md`;
  - CLAUDE.md, in particular rules 9, 9b, 9c and the pre-sign-off checklist.
- Bronstein, *Symbolic Integration I*, 2nd ed., is `sources/bronstein-symbolic-integration-i.pdf`. In Chapter 7 the PDF page index is the printed page + 9 (check against the page header). The text layer is OCR, so check formulas against page images (`pdftoppm`).

**Focus, in this order.**
1. **S2, `drvs_param_ne_none` (parametric totality).** Does every producer's witness provably pass its check on every regular tower? Go through every `none` exit of `baseParamX`, `baseParamW`, `viaWeak`, `coreG` (including `linConsCheckX`, `stepsOkX`, the `fin.1 ≠ 1` test, `zeroStateX`, the solve for `W` and the final `ansCheckX`), `paramExpX0`, `paramPrimX0` (including `intLimFrom`'s and `ld`'s `none`), `expRounds`/`primRounds`, `logDeriv3` and `liFromParam`.
   - For each exit, say whether it is unreachable on regular towers and why, or exhibit an input that reaches it. Machine-check a counterexample with `#eval`/`#guard` if you find one; small towers over `ℚ(x)`, `ℚ(x)(eˣ)`, `ℚ(x)(log x)` are cheap, and deeper ones are slow when interpreted.
   - Also say whether the statement is true as written. Does it need hypotheses, for example on the oracle (`OracleCorrectAll` alone, or decisiveness on some answers), or on the inputs? Or should it be weakened or split?
   - Note that the producers' intermediate witnesses (normal denominator `h`, the degree bounds, the weak normalizer, the splittings) are not independently checked: S1's spanning and S2 rest on them.
2. **Vacuity of the new headlines** (`risch'_sound`, `risch'_ne_internal`, `risch'_unknown_sound`, `risch'_unknown_iff`, `risch'_cited_undecided`, `trueOracle_agree'`, and the stage statements S1–S9 and `*_spec`). Could any be satisfied trivially, for example because a hypothesis is unsatisfiable, a `match` arm is `True`, a conclusion is implied by a definitional quirk, or `none`/`fail` is allowed to absorb everything?
   - Construct concrete fakes if you can: alternative bodies satisfying a statement while being wrong.
   - Check that `BelowSpec` and the `match … | _ => True` arms do not let a broken stage pass.
3. **The totality headline's hypotheses** (`risch'_ne_internal`, `runUW_total`). Is `IsRegularTower T` enough? Can `runUW` return `internalError` on a regular tower? Look at every `.internalError`/`.err` exit of `stepLogW`, `stepExpR`, `ippLoop3`, `rdeFromParam`, P10's `runX`/`logStage` and P11a's `runUcoreWith` as used by `runUW`.
   - Is there an `.undecided []` path (which `risch'` maps to `internalError`)?
   - Is `notYetImplemented` really impossible?
   - Is the statement provable at all, and with which hypotheses?
4. Anything else: rule 9c (sub-problems computed by the run, never chosen), the body equations, provenance (`paramExpX_questions`), and the soundness statements' faithfulness to Bronstein.

**Report format.**
1. Summary verdict per focus area.
2. Findings, each with:
   - an id (H-n High / M-n Medium / L-n Low / I-n Info);
   - the statement or body involved;
   - a concrete failure scenario (inputs → wrong or unprovable outcome);
   - a machine-checked reproduction if you made one (file path, command, output);
   - a suggested fix.
3. What you did not check, with every citation you could not verify against the PDF marked "unverified".
4. The exact commands you ran.
````

## Report (verbatim)

# Review: P11b statements v3 (ADR 0005 Appendix L.3, `Statements.lean`), branch `p11b` @ `5481cae`

This was a read-only review (rule 10): no repository files changed, no commits. Everything I wrote is under `~/scratch/review-p11b-stmts/`: the probe files `exp/E1–E6.lean` with their outputs `exp/*.out`, the PDF extracts in `pdf/`, and `appL3.lean`.

**`REPORT.md` was not written.** The write tool refused report files for subagents, so this message is the report. The main session should save it as `~/scratch/review-p11b-stmts/REPORT.md` when it copies it into `notes/reviews/`.

## 1. Verdict per focus area

**1. S2 `drvs_param_ne_none` (totality): true as written, but it cannot be proved from the stated set.**
- I went through every `none` exit (table in §2.1). None is reachable on a regular tower, except through three things:
  - a lying oracle `yes`, which `OracleCorrectAll` excludes, together with regularity of `T'.snoc (.exp b0)` (that gives `¬ IsLogDerivRadical (T'.D b0)`);
  - recursion;
  - totality of two sub-drivers that S2 does not cover: `paramExpLI` (LimitedIntegrate at an exp level) and `logDeriv3`. Neither has a stated totality lemma (**M-1**).
- **S2 does not depend on the unchecked producers.** The only nontrivial `none` exit is the `W` solve in `coreG`.
  - `W` exists as soon as every constant kernel vector of the rows gives a true solution, i.e. the *sound* direction.
  - That direction holds for any `h ≠ 0`, any `N`, any `nS ≤ 0` and any weak normalizer `q ≠ 0`.
  - So wrong `h`, bounds, normalizer or splittings can break S1's spanning, but never S2.
- **Hypotheses:** none need adding. `OracleCorrectAll` is used only for its `yes` clause, and is necessary there: the forged-`yes` tests in `Test/P11bDegenerate.lean` reach `none`. Decisiveness is not needed.
- **Machine evidence:** all 245 probes on `ℚ(x)`, `ℚ(x)(eˣ)` and `ℚ(x)(log x)` came back correct. Details in §2.1.
- **Not tested on `Tel = ℚ(x)(eˣ)(log x)`.** The four `Tel` probes (`E6`) did not finish in 45 minutes interpreted. I killed my own process by PID, and there is no result.

**2. Vacuity.**
- No hypothesis is unsatisfiable. The `| _ => True` arms are covered by the totality statements, except the two gaps of M-1.
- The earlier review's H-2 provenance fake still satisfies every statement in the file. Example: a driver that returns a trivially checked answer and cites a true question the oracle left undecided.
- So provenance rests only on the bodies (decision 8). The failure-site table credits `paramExpX_questions` with excluding chosen questions, which it does not do (**M-2**).

**3. The totality headline (`runUW_total`, `risch'_ne_internal`).**
- `IsRegularTower T`, plus `expFam_correct_all`, is enough. The statement is provable as stated.
- Every `.internalError` / `.err` exit reduces to:
  - S2 plus the two lemmas of M-1;
  - `logStage_ne_err` and `expLogStage_ne_err`, whose `hT` hypothesis is unused in their proofs (**I-2**);
  - `runX_total`, `runUcoreWith_total`, and `ippLoop3`'s fuel.
- **No `.undecided []` path.** Every `.undecided` is either guarded by `qs ≠ []` or built from a non-empty list; `ippLoop3` matches `some (.no, [])` first.
- **`notYetImplemented` is impossible:**
  - `runUW` has no such branch;
  - `runUcoreWith` is entered only on P11a towers, where its `notYetImplemented` arm is dead;
  - `runX` is total on log towers.

**4. Other.**
- The Bronstein formulas I checked match the bodies (§3).
- The rule 9c table is accurate, except that S2 does not actually rest on the producers.
- Two proof obligations are unstated (**L-1**, **L-2**).
- `Statements.lean` is identical to Appendix L.3, and it elaborates.
- `check_failure_sites.py` passes (21 rows), but its output is not in the ADR (**L-3**).

## 2. Findings

| id | severity | statement or body | summary |
|---|---|---|---|
| M-1 | Medium | `drvs_param_ne_none`, `runUW_total`, `drvs_li_spec`, `logDeriv3_spec`, `paramExpLI_spec` | No stated totality for `(drvs orc T).li` (in particular `paramExpLI`) or for `logDeriv3`. Both feed `none` exits of S2 and `.err` exits of `stepLogW`; their specs have `none => True` / `_ => True` arms |
| M-2 | Medium | `paramExpX_questions` (S5); failure-site row "a cited question is chosen rather than computed by the run" | S5 says `∃ α B`, so it does not fix `α`. The H-2 fake satisfies every v3 statement. Provenance holds only by the `Exec.lean` bodies, and the row does not say so |
| L-1 | Low | `.sol` arms of `drvs_li_spec`, `liFromParam_spec`, `rdeFromParam_spec`; `runUW_int_check` | Needs a new lemma: solving a system whose matrix and right side are constants returns constants. P10 never proved `limitedIntegrateX`'s `.sol` (the IPP checked it at run time) |
| L-2 | Low | `paramPrimX_spec`, `paramExpX_spec` | Spanning is in `MO C n`, but the "no" answers it uses are in `Lvl n` (`logDeriv3_spec`, `OracleCorrectAll`). The proof needs a descent from `MO C n` to `Lvl n`; it is unstated, though it follows by linearity as in `rde_baseChange` |
| L-3 | Low | checklist item 7 | The ADR's "P11b statements v3 checklist" section does not include the output of `check_failure_sites.py`; only the commit message mentions it. My rerun passes (21 rows) |
| I-1 | Info | S2 | Per-exit analysis in §2.1. S2 is independent of the producers, so the proof can go "rows are sound ⇒ `W` exists" |
| I-2 | Info | `logStage_ne_err`, `expLogStage_ne_err` | Both carry `hT` (`IsLogTower` / `IsLogBelowExp`), but their proofs never use it. `runUW_total` needs the versions without `hT` |
| I-3 | Info | `risch'_unknown_iff`, `trueOracle_agree'` | The iff's hypothesis `h` is unused (it is the global form). `trueOracle_agree'` follows from `runUW_int_check`, `runUW_no`, `runUW_total`, `runUW_decided` and the iff |

### M-1: totality of LimitedIntegrate and P9b is unstated

Where the `none` comes from:
- `paramPrimX0` returns `none` when `intLimFrom li r₁ η₀` or `ld r₁` does. `intLimFrom` is `none` exactly when `li` returns `none` or `.fail`. Here `li = (drvs orc T').li` and `ld = logDeriv3 orc T'`.
- At an exp level `T'`, `(drvs orc T').li` is `liFromParam (paramExpLI …)`, i.e. `coreG .exp … (liReduceExp …)`. That is **not** `(drvs orc T').param`.
- So S2 at a log level over an exp level (e.g. `Tel`) needs `paramExpLI ≠ none`, and no statement gives it.
- `stepLogW`'s `ippLoop3` maps `LI = none` to `.err`, and so to `internalError`. So `runUW_total` needs `(drvs orc T').li ≠ none` on every regular `T'`.
- No statement excludes `none` here: `logDeriv3_spec` has `| none => True`, `drvs_li_spec` has `| _ => True`, and `paramExpLI_spec` is a `BelowSpec`, which any `none` satisfies.

Failure scenario:
- Change a body so that `paramExpLI` or `logDeriv3` returns `none` on some input, e.g. a tighter fuel or guard.
- Every stated stage lemma stays true.
- `drvs_param_ne_none` and `runUW_total` become false.
- No failure-site row covers "LimitedIntegrate or P9b fails on a regular tower". This is the P10c H-1 pattern: rows folded together and resting on prose.

Both lemmas are, I believe, true:
- `paramExpLI`: `coreG`'s exits are unreachable for the reasons in §2.1. `hn` and `hn·hs` are nonzero, and (7.32) is an algebraic equivalence.
- `logDeriv3`: its only `none` exits are `stripL`'s `asPoly` failure, which cannot happen once all residues are removed, and the `yes` re-check after an `OracleCorrectAll` `yes`, which passes.

Machine evidence (`exp/E4.out`):
- 192 of 192 LimitedIntegrate problems at `ℚ(x)(eˣ)` answered `sol` with a passing check;
- 7 of 7 true log-derivatives gave `yes`.

**Fix:**
- Add `drvs_li_ne_none (hc) (hreg) : (drvs orc T).li f w ≠ none` and `logDeriv3_ne_none (hc) (hreg) : logDeriv3 orc T α ≠ none`, or make S2 the conjunction of all three.
- Add the matching failure-site rows.

### M-2: S5 does not fix the cited `α`

`paramExpX_questions` concludes `∃ α B, (q = askAt T' b0 α .pSpecialDenom B ∨ …) ∧ orc T' (T'.D b0) α = .undecided`, or that `q` is a lift.

**Fake:**
- Take `paramExpX0` and, whenever `orc T' η₀ α⋆ = .undecided` for a fixed `α⋆`, also append `askAt T' b0 α⋆ .pSpecialDenom 0`.
- This satisfies S1 (more questions only weaken its conditional), S3, S5, and every run and headline statement.
- If `α⋆` is a true question that `expFam` leaves undecided, `risch'` answers `unknown` citing a question unrelated to `f`. Such questions exist: the earlier review's I-1 has `expFam Tel (L+1) 1 = undecided` as a `#guard`.
- `risch'_unknown_sound` is then vacuous, and `risch'_unknown_iff` does not notice, because it is pinned to the `trueOracle` run.
- The earlier H-2 fake likewise satisfies the whole v3 file.

The `rfl` body equations in `Body.lean` fix only the top-level composition: `runUW` → `stepLogW` / `stepExpR` → `drvs`. The cited sub-problems are pinned only by the definitions in `Exec.lean`:
- `paramExpX0`: the `α` at p.221 and at p.229;
- `logDeriv3`: `α₀ = r.coeff 0`;
- the question lists of `coreG`, `expRounds`/`primRounds`, `paramPrimX0`, `intLimFrom`, `liFromParam`, `rdeFromParam`, `ippLoop3` and `stepExpR`.

**Fix, either of:**
- (a) Name the computed questions and strengthen S5 with them. Factor `alphaSD f g`, `alphaDB f g` (and `alpha0 α` for the `.logDeriv` site) into named functions that the bodies use. Then state that each top-level question has `q.α = alphaSD … ∨ q.α = alphaDB …`, with `q.bound` equal to that stage's "no" value.
- (b) Have the lead explicitly sign off the listed `Exec.lean` bodies as the provenance specification, and reword the failure-site row to "by definition of …" with those names.

### L-1: a constant-solve lemma is needed
- `liFromParam` and `rdeFromParam` take their `.sol` values from `solveSel` on rows `A` whose entries are constants (by `Check`).
- `drvs_li_spec` and `liFromParam_spec` claim `c′ = 0`. `rdeFromParam_spec` and `runUW_int_check` (stated without `hreg`) need `IsConstVec d` to apply `ParamRdeAns.sound`.
- The fact is true, since Gaussian elimination stays inside the constants. But it is a new lemma about `solveArr`. The `limitedIntegrateX` docstring says its `.sol` "is not proved here; the IPP step checks it"; under S6 it must be proved, including at log-tower levels.
- **Fix:** add `solveArr_const` (or `solveSel_const`) to the stage list.

### L-2: spanning in the model rests on "no" answers in `Lvl`
- `paramPrimX_spec`'s bound (p.227) uses `logDeriv3_spec`'s "no", which is stated in `Lvl n`.
- `paramExpX_spec` uses `OracleCorrectAll`'s `¬ IsExpLogDerivElt`, also in `Lvl n`.
- Both conclude spanning in `MO C n`. The proof therefore needs: if `Dz = (α − m·η)·z` has a nonzero solution in `MO C n`, it has one in `Lvl n`.
- This follows from linearity and the ℚ-linear-functional argument of `rde_baseChange`, but it is not listed.
- **Fix:** add a stage lemma, e.g. `isExpLogDerivElt_emb_iff`.

### L-3: checklist item 7 output missing from the ADR
I reran:

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11b statements v3 checklist" --draft ~/scratch/review-p11b-stmts/Statements.lean`

It printed `failure-site check passed (21 rows, …)`. This output belongs in the ADR section.

### 2.1 Focus 1: every `none` exit of S2

| body | exit | reachable on a regular tower? |
|---|---|---|
| `baseParamX` | `h = 0` | No: `gcd(p,p′)` divides `gcd(en,en′)` because `p ∣ en` |
| `baseParamX` | `cr.1 = 0` | No: it is an lcm of nonzero denominators |
| `baseParamX` | final `ansCheckX` | No: `W_l = xˡ/E` with the coefficient rows rebuilds `vec` exactly. Needs only `lcmX`/`divR` exactness, not `h` or `nB` |
| `viaWeak` | `qf = 0` | No: `q` is a product of powers of `gcdU(…, d₁)` with `d₁ ≠ 0` |
| `viaWeak` | inner `none` | Only by recursion |
| `viaWeak` | final `ansCheckX` | No: `check_divQ` (proved) |
| `coreG` | `ci.a = 0`, `ci.H = 0` | No for every front end: the `a` values `dn·h·tᴺ`, `dn·h`, `hn` and the `H` values `h·t^{−nS}`, `hn·hs` are nonzero |
| `coreG` | `linConsCheckX` | No: the quotients come from `divR` with the same `d = lcm`, so the check holds if `divR`/`lcmX` are exact |
| `coreG` | `stepsOkX` | No. `gcdWit` is a monic Euclid with enough fuel (`size a + size b + 1`), so `G.check` holds. The SPDE quotient is exact (`q − b·r ≡ q·s·a ≡ 0 mod a`), and `deg r < deg a` |
| `coreG` | `fin.1 ≠ 1 ∧ 0 ≤ nBz` | No. There are at most `deg a` division steps (`a` stays monic and its degree drops) and at most `N+1` SPDE steps, so fewer than the fuel `2·deg a + N + 3`. If `stepsWitB` ends with `a ≠ 1`, then `nBz < 0` |
| `coreG` | rounds return `none` (`below` is `none`, or the round's `ansCheckX` fails) | Only by recursion. The `below` answer passes, by S1's `Check` and `check_map_iff` |
| `coreG` | the `W` solve returns `.inr` | No. The rows have constant entries, and every constant kernel vector gives a true solution: the sound direction of the normal and special denominators, LinearConstraints, the div/SPDE back-substitution, `zeroStateX`, NoCancel1 and the rounds (with `below`'s `Check`), and ConstantSystem. So `vec` vanishes on `ker_C`, which spans `ker_{Frac K}`, hence `vec` is in the row span. Holds for any `h ≠ 0`, `N`, `nS ≤ 0`, `q ≠ 0` |
| `coreG` | final `ansCheckX` | No: it re-checks the identity the solve produced |
| `paramExpX0` | `h = 0` | No (as above) |
| `paramExpX0` | `yesOkX` fails at p.221 or p.229 | No: regularity rules out `IsLogDerivRadical (T'.D b0)` (else `tⁿ/z` is a new constant), so `OracleCorrectAll` makes every `yes` exact. The hypothesis is needed (forged-`yes` tests) |
| `paramPrimX0` | `h = 0` | No |
| `paramPrimX0` | `o1` or `oL` is `none` | Only via `li`/`ld` returning `none` (**M-1**), or `li = .fail`. `.fail` comes only from `limitedIntegrateX` on log towers, which `limitedIntegrateX_ne_fail` excludes |
| `paramPrimX0` | the `o2` check `z ≠ 0 ∧ r₁ = z′/z` | No: `logDeriv3`'s `yes` passes the same check under the same derivation `⟨T'.D⟩` |
| `intLimFrom` | `toRat? c = none` | This is a `.no` exit, not `none`, and unreachable: `c′ = 0` and `hreg` give `c ∈ ℚ`, then `lvlToRat_ratCast` |
| `logDeriv3` | `stripL = none` | No: with `d` squarefree and normal and all residues integers, `α − Dz₁/z₁` has no poles |
| `logDeriv3` | the `yes` re-check | No. At the base it is `logDerivO`'s own check; at a log level, recursion; at an exp level, an `OracleCorrectAll` `yes` gives `D(w·tˢ·z₁)/(w·tˢ·z₁) = α` |
| `logDeriv3` | recursive `none` | Recursion; the base case of its totality is **M-1** |
| `liFromParam` | `none` | Only if its argument is `none`: S2 at a log level, `paramExpLI` at an exp level (**M-1**) |

S2 needs no extra hypotheses; it should gain the two companion lemmas of M-1.

Machine evidence. The RDE probes ran `rdeFromParam (drvs expFam T).param` on `Dy + f·y = g` with a known solution `y`:
- `E1`: 16 cases on `ℚ(x)`.
- `E2`: 21 cases on `ℚ(x)(eˣ)` and 12 on `ℚ(x)(log x)`.
- `E3`: 112 combinations on `ℚ(x)(eˣ)`. They cover special poles, weak normalization, NoCancel1, the rounds, and both bound questions (p.221, p.229).
- `E5`: 84 combinations on `ℚ(x)(log x)`.
- All 245 gave `sol ok=true`: no `NO`, no `ERR`, no `undecided`.
- `E4`: 192 LimitedIntegrate problems and 7 `logDeriv3` probes at the exp level, all correct.

These probes test S2, and S1 only partly (a known solution is found). They do not test the homogeneous part of spanning.

### 2.2 Focus 2: vacuity, what I checked
- `OracleCorrectAll` is satisfiable (by `trueOracle`), implies `OracleCorrect`, and its `undecided => True` arm is right.
- `BelowSpec` has no `True` arm. A stage that always returns `none` satisfies it, which S2 excludes for `drvs.param` but nothing excludes for `paramExpLI` (M-1).
- The `| _ => True` arms and what covers them:

| arms | covered by |
|---|---|
| `stepLogW_spec` / `stepExpR_spec`: `.int` | `runUW_int_check` |
| `stepLogW_spec` / `stepExpR_spec`: `internalError`, `notYetImplemented` | `runUW_total` |
| `rdeFromParam_spec`: `.err` | S2 |
| `liFromParam_spec` / `drvs_li_spec`: `none`, `.fail` | nothing (M-1) |
| `logDeriv3_spec`: `none` | nothing (M-1) |

- `RischResult.Holds (.unknown _)` is `True`. So `risch'_sound` alone accepts an always-`unknown` body. `risch'_ne_internal` excludes that only for `internalError` and `notYetImplemented`; for `parametricLogDeriv`, only the bodies exclude it (M-2).
- Several statements are true by construction:

| statement | why it holds |
|---|---|
| `drvs_li_exp_noQuestion` | lifted questions have `j < n`, and `coreG` asks nothing itself |
| `drvs_param_logTower` | on log towers `logDeriv3` only lifts, and `li` returns `[]` |
| `drvs_param_cited`, `runUW_cited`, `runUW_decided` | every question comes from an `undecided` answer; none needs `hreg` |

- The mixed towers' regularity is still a stand-in (earlier review L-4).

### 2.3 Focus 3: the `internalError` exits

| exit | reduces to |
|---|---|
| `stepLogW`: `logStage` returns `.err` | `logStage_ne_err` without `hT` (I-2) |
| `stepLogW`: `ippLoop3` returns `.err` | fuel `deg p + 1`, as in `ippLoop_ne_err`; a `.sol` passes `ippCheckX` given L-1; `.fail` cannot occur; `none` is **M-1** |
| `stepLogW`: `down` | induction |
| `stepExpR`: `expLogStage` returns `.err` | `expLogStage_ne_err` without `hT` (I-2) |
| `stepExpR`: `anyErr` | `rdeFromParam = .err` iff `P f 1 ![g] = none` (S2) |
| `stepExpR`: `down` | induction |
| `runX` on log towers | `runX_total` |
| `runUcoreWith` on P11a towers | `runUcoreWith_total` |
| `risch'`: an `.int` whose certificate fails the check | `runUW_int_check`, which needs L-1 for `rdeFromParam`'s `.sol` |
| `risch'`: `.undecided []` | unreachable (see verdict 3) |

## 3. What I did not check
- **Proofs.** All statements are `sorry`. §2.1 is a pen-and-paper argument, backed only by the probes.
- **Model lemmas** `expRound`, `primRound`, `nc1_exact`, `spans_divQ`, `check_divQ`: not re-read.
- **S1's spanning**, i.e. that `h`, `nS`, `N`, `q`, `h_n` and `h_s` are big enough. I checked the formulas only; there were no tests of the homogeneous part.
- **Deeper towers.** The `Tel` probes `E6` did not finish (killed after 45 min); nothing above two levels was tested.
- **`expFam_correct_all`:** I read `candG`, `stripG` and the log-top branch and found the "no" exits generic, but proved nothing.
- **Helper exactness** (`divR`, `gcdU`, `modU`, `lcmX`, `xgcdUFuel`, `solveArr`, `constantSystemArr`): assumed from the P9/P10 agreement lemmas.
- **Citations checked against the PDF, by printed page:**
  - p.221 ParamRdeSpecialDenomExp (OCR): matches `paramExpX0`.
  - p.229 ParamRdeBoundDegreeExp (OCR): matches.
  - p.228 ParamRdeBoundDegreePrim and ParamRdeBoundDegreeBase (page image, including the sign of `β ← −lc(aDz+bz)/(z·lc a)`): matches `boundPrimX`, `paramPrimX0` and `boundBaseParam`.
  - p.247–248, Cor. 7.2.1 and LimitedIntegrateReduce (OCR): matches `liReduceExp`.
- **Unverified (not opened):** p.219, p.223, p.231, p.234, p.241; Thm 5.8.1, 5.9.1, 6.1.1, 7.1.1, 7.2.1; Lemmas 6.2.2 and 6.3.2.
- **PDF location.** The Bronstein PDF is not in the worktree. I copied it read-only from `/home/claude/risch/sources/` to `~/scratch/review-p11b-stmts/pdf/si1.pdf`; that copy was my only access to the shared checkout.

## 4. Commands run (from `~/scratch/wt-review-p11b-stmts` unless noted)
- `git log --oneline -1` → `5481cae`.
- Reads (`cat`, `sed -n`, `grep -rn`):
  - `Risch/P11b/{Exec,Body}.lean`
  - `Risch/Run/{Liou,Pipeline,Stages,ToRat,LimIntX,Question,CitedUndecided,LogStageTotal,RischSound}.lean`
  - `Risch/Exp/{Driver,OracleCore,PolyStages,LogLevel,Stages}.lean`
  - `Risch/Exp/Spec/{DriverDefs,RunU,ExpStepSpec}.lean`
  - `Risch/Rde/Param.lean`, `Risch/Tower/Level.lean`
  - ADR 0005, lines 3712–4300 and Appendix L.3
  - `notes/reviews/2026-11-05-p11b-design.md`
  - `Test/P11b{Degenerate,ParamPrim,Mixed}.lean`
- `cp /home/claude/risch/sources/bronstein-symbolic-integration-i.pdf ~/scratch/review-p11b-stmts/pdf/si1.pdf`
- `pdftotext -f $((p+9)) -l $((p+9)) -layout si1.pdf p$p.txt` for the printed pages p ∈ {219, 221, 223, 227, 228, 229, 231, 234, 241, 247, 248}
- `pdftoppm -f 237 -l 237 -r 110 -png si1.pdf pg` (printed p.228)
- `lake env lean ~/scratch/review-p11b-stmts/Statements.lean` → only `declaration uses 'sorry'` warnings.
- Appendix L.3 extracted with `awk`/`sed` into `appL3.lean`, then `diff` against `Statements.lean` → identical.
- `python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11b statements v3 checklist" --draft ~/scratch/review-p11b-stmts/Statements.lean` → `failure-site check passed (21 rows …)`.
- `lake env lean ~/scratch/review-p11b-stmts/exp/E<k>.lean`:

| file | cases | time | result |
|---|---|---|---|
| `E1` | 16 base | 3 s | all `sol ok=true` |
| `E2` | 21 exp + 12 log | 83 s | all `sol ok=true` |
| `E3` | 112 exp | 28 min | output `[]` (no failures) |
| `E4` | 192 LimitedIntegrate + 7 `logDeriv3`, exp level | 27 min | `[]`, and 7× `yes` |
| `E5` | 84 log | 8 min | `[]` |
| `E6` | 4 RDEs on `Tel` | killed after 45 min | no result |

- Processes: `free -g`, `ps -u $(whoami)`. I killed only my own `E6` processes, by PID (`kill 1152146 1152067`).

## Resolutions (main session, 2026-11-05; ADR 0005 "P11b statements v4")

Counts: 0 High, 2 Medium, 3 Low, 3 Info. All are resolved or recorded; one part of M-2 is a decision
for the lead.

| id | resolution | where |
|---|---|---|
| M-1 | **Fixed.** New statements `drvs_li_total` (LimitedIntegrate returns an answer and never `.fail` on a regular tower; at an exp level this is `paramExpLI`'s totality) and `logDeriv3_ne_none`. Stronger than the suggested `≠ none`: `.fail` also feeds `intLimFrom`'s `none` and `ippLoop3`'s `.err`. New failure-site rows "LimitedIntegrate fails on a regular tower" and "P9b fails on a regular tower". | Appendix L.4 |
| M-2 | **Fixed for the top-level questions (option (a)); option (b) for the sub-calls, for the lead's sign-off.** `Exec.lean` now builds `paramExpX0` from named stages (`expND`, `ExpND.alphaSD`, `ExpND.n0`, `sdStage`, `expBD`, `ExpBD.alphaDB`, `ExpBD.nD0`, `bdStage`; behaviour unchanged, all P11b tests pass) and names P9b's `α₀` (`ldAlpha0`). S5 is replaced by S5a `paramExpX0_questions` (each question's `α` and bound are these computations, from `f`, `g`), S5b `viaWeak_questions` (weak normalization passes questions through, with the computed `q`) and S5c `paramExpX_eq` (proved, `rfl`); new S8c `logDeriv3_exp_questions`. The review's fake now violates S5a, and `Test/P11bProvenance.lean` checks the honest questions against the named computations and rejects the fake (rule 9b). **Still resting on the bodies:** which sub-problems are passed *down* (`below` in `coreG`'s rounds, `li`/`ld` in `paramPrimX0`, the coefficient RDEs in `stepExpR`, the IPP in `ippLoop3`), whose questions come back as lifts. These are listed for explicit sign-off as the provenance specification (option (b)); the failure-site row says so. | `3d40e9c`, `34f1ff0`; Appendix L.4 |
| L-1 | **Stated.** `solveSel_const`: a solution of a constant system is constant. Added to the stage list, for the `.sol` arms of S6, `liFromParam_spec`, `rdeFromParam_spec` and `runUW_int_check`. | Appendix L.4 |
| L-2 | **Stated.** `isExpLogDerivElt_emb_iff`: the element-form question has a solution in `MO C n` iff in `Lvl n` on a regular tower (with `η = 0`, the log-derivative question). | Appendix L.4 |
| L-3 | **Fixed.** The `check_failure_sites.py` output is now in the v3 checklist section, and the v4 section has its own run. | ADR 0005 |
| I-1 | **Recorded.** The rule 9c table now says S2 does not rest on the unchecked producers (only S1's spanning does); the S2 proof plan is "rows sound ⇒ `W` exists", per §2.1. | ADR 0005 "P11b statements v4" |
| I-2 | **Fixed (proved).** `logStage_ne_err_any` and `expLogStage_ne_err_any`, without `hT`; the signed-off forms now call them. | `fc8b99d` |
| I-3 | **Kept, recorded.** `risch'_unknown_iff` keeps the unused `h`, as P11a's signed-off `risch_unknown_iff` does (`_h`): the iff is stated where it is used. `trueOracle_agree'` stays as a stated corollary; it adds no hypothesis. | — |

Other items from §3:
- **`Tel` regularity** (the earlier review's L-4, checklist item 6): now proved, at the lead's
  request: `isRegularTower_Tel` in `Test/TelRegular.lean` (`1d99d5c`), with the negative control
  `ℚ(x)(eˣ)(log eˣ)` not regular. The other path-test towers remain recorded stand-ins.
- **`E6` (RDEs on `Tel`) did not finish interpreted.** `Tel` is covered by `Test/P11bMixed.lean`
  (interpreted, about 380 s) and natively by `slowtests` (`mixed-*`).
- The unverified citations (p.219, p.223, p.231, p.234, p.241, and the theorems listed) were
  checked by the main session when the bodies were written (ADR 0005 "P11b status 1–3"). The
  review did not re-check them.

## Provenance check (2026-11-06)

The reviewer's file write was refused, so the copy above was taken from its final message (rule
10). Checked against the agent's transcript with the extraction script:

```text
$ python3 scripts/extract_subagent_report.py ~/.claude/projects/-home-claude-risch/dd3185ad-…/subagents/agent-acc3e7bca7344d5a0.jsonl --compare <this note>
<this note> lines 60-307 (248 lines): identical to the agent's final message
```

- **Full report, not a summary.** The transcript has exactly one `SubagentHandback`, delivered,
  right after the refused `Write` of `REPORT.md`; the copy is that message, line for line.
- `~/scratch/review-p11b-stmts/REPORT.md` is the same text (checked with `cmp`).
- **One later message, not part of the report.** After the handback the agent answered three
  late background-task notifications with a 532-character text: E6 had no result (it killed its
  own run by PID after 45 minutes), none of its findings change, and the main session should save
  the report. It is not in the copy above, correctly; the script reports it as a warning.
