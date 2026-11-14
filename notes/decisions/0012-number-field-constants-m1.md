# ADR 0012: number-field constants, M1 (the parametric tower type; level 0 over quadratic fields)

Status: **Signed off as at `5a759ea` (lead, 2026-11-10).** In the lead's words: "Part R (the
parametric tower type with Lvl := LvlK ℚ, the bridge as listed, the structural argument as the
stated assumption for the rest, the revised T1 gate), Part G (level 0 over quadratic fields, with
integral meaning the certificate's identity), statements K0, K1, K1′, K2 and K3, the corpus
expectations (about 122/30), the stages with timeboxes and stop triggers, and the recorded
follow-ups." Next: S1 (the refactor) first, against the T1 gate, stopping at T1 if it fires; code
via `gate_merge.sh`, merged at milestones, with each new test's time and peak memory checked.
The text below is draft v2.1 (2026-11-10): v2 plus the targeted re-review's fixes
(`notes/reviews/2026-11-10-adr12v2.md`: one medium, four low; no statement changed).
Draft v1 (`b8f1dd3`) was reviewed by an independent session (`notes/reviews/2026-11-10-adr12.md`):
two high findings, three medium, three low. v2 answers them as the lead directed (2026-11-10);
"Changes from draft v1" lists each. The conj session's B1–B3 and headline are merged
(`4034c74`), so S1 may start after sign-off.

Inputs:
- the scoping note `notes/research/number-field-constants-scope.md` (branch `const-scope`;
  unreviewed), its §1.2 (the parametric type), §2 (arithmetic) and §6 (M1);
- ADR 0009 (G0-Q, whose run, checkers and meaning this ADR transports to a constant field `K`);
- ADR 0010's follow-up F2 (`corpus/g0q_rubialg_results.json`: the 152 refused conics);
- the review of v1 and the H-2 trial refactor (branch `adr12-trial-refactor`, not for merge).

## Status of the build (2026-11-10)

### S1 (Part R): done; the T1 gate passed

Branch `m1-s1` from `main` `88eb056`: `7807725` (the refactor and fix-ups), `75d17f7` (the
bridge test). Each T1 gate item, as signed off:

| item | result |
|---|---|
| 1. build green; no statement-check file edited; each passes; negative controls fail where intended | `lake build`: 3097 jobs, green. `git diff origin/main --stat` on the 12 files of gate item 1: empty. `run_tests.py --jobs 10` (all 155 files, under the gate lock): `tests fail=0`. `test_adr6_statements.py`: 2 positive, 11 negative controls passed; `test_adr7_statements.py`: 3 positive, 47 negative controls passed |
| 2. no signed-off definition body outside `Level.lean` changes its text | none does: the 20 changed lines outside `Level.lean` and the bridge are all in proofs, and are line-for-line the reviewed trial's (compared by script with `git diff 4b48ce3 0c01d88`). Other `Tower`-recursive definitions: the structural argument (Part R) |
| 3. `Test/LvlKBridge.lean` passes; its 15 mutants fail | passes (7.2 s, 4.85 GB in the suite); B1–B15 each exit 1 |
| 4. fix-ups ≤ 60 lines | 20 (11 files) |
| 5. cost (main `88eb056` vs the branch, interleaved, one script under the gate lock, 1-min load 2.0–3.8) | clean `lake build Risch` (Mathlib prebuilt): 225.6 s → 229.5 s (+1.7%), 3.50 GB both. `Test/Kernel/ExitExamples.lean`: 69.9 s → 68.9 s (−1.4%), 10.69 GB both. `Test/Kernel/QLogSemantic.lean`: 52.5 s → 53.8 s (+2.3%), 13.13 GB both. Exp corpus, our runner only (no SymPy; `~/scratch/m1/oursonly.py`, 120 s limit): 313.1 s → 313.2 s (+0.0%), **no answer changed** (122 `integral`, 49 `notElementary`, 2 `timeout`, both runs) |
| 6. `check_axioms.sh`, `check_lemma_map.py` | passed (8237 declarations); passed (0 warnings). Also `check_imports.py` and `preflight.sh`: passed |

S1 also adds two signed-off items the trial lacked: `LvlK.const` (E1) and R1 `levelDataK_rat`
(now `rfl`, since `levelData` is `levelDataK ℚ`). The definition bodies of E1–E3 are Appendix A's.

**Merged** through `gate_merge.sh`: `4e269a7`, record `05241a3` (local CI passed in 15 min 23 s;
the record says the machine was busy).

### S2 (quadratic fields, K0): done

Branch `m1-s2` (stacked on `m1-s1`): `a7cd925`, `fca53b1`.
- `Risch/Const/Quadratic.lean`: E4 (`QF`, `QF.ω`) and `QF.fact_not_isSquare` (the `Fact` for a
  given `d`, decided by the kernel). `Algebra.IsAlgebraic ℚ (QF d)` comes from instance search.
- **K0 `deriv_eq_zero_of_isAlgebraic` proved**, by a shorter route than the plan: the
  `ℤ`-derivation is `ℚ`-linear (`map_rat_smul`), so `Derivation.map_aeval` applies to the minimal
  polynomial, which is separable in characteristic 0. Standard axioms only.
- `Test/QuadraticConst.lean`: Appendix B's Part R/Q guards on the library names, and K0's sanity
  tests (it applies to `√3` in `ℚ(√3)(x)`; its hypothesis is load-bearing: `x` is not algebraic).
  4.2 s, 3.79 GB.

### S3 (Part G's proofs): done; T2 did not fire

`234e78d`, `d5f01bf`, `ec55dc9`, `cc8f5c3`, `afdaec5`.
- `Risch/G0K/Defs.lean`: E5–E9, Appendix A's text verbatim (checked by script).
- `Risch/G0K/Param.lean`: `checkParamK_sound` (ADR 0009's G1 over `K`: `IsParam.realize` with
  `agree`, the chain rule over `K` with K0 for the constants).
- `Risch/G0K/Answer.lean`: **K1, K1′, K3 proved.** `Risch/G0K/Exists.lean`: **K2 proved** (the
  model `C(s)` with `d/ds`, rescaled by `1/σ(X)′(s)` as ADR 0009's D7; its constants by
  `MO_constants` for the base tower).
- Every proof uses only `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`).
- **T2:** no generalization of v1's `Realization` or `Scaled` was needed (only ADR 0009's `IsParam`,
  generic already, and `MO_constants`); no signed-off G0 statement changed; S3 is 788 library
  lines (T2: 2,000).
- `Test/G0KSignedOff.lean`: R1, K0, K1, K1′, K2, K3 against the signed-off text, and the E7/E9
  bodies by `rfl` (2.1 s). Its negative control (a scratch script,
  `~/scratch/m1/s3/negctl.py`, not committed: a committed one would be a checker script needing
  sign-off): the honest copy passes, and 8 perturbations each fail (R1, K0 without the algebraic
  hypothesis, K1 without `Algebra.IsAlgebraic`, K1′ about the stored `f`, K2 without `σ`, K3 with a
  flipped clause, `Holds` without `steps = []`, `checkSrcK` without `isEmpty`).
- `Test/G0KChecks.lean`: Appendix B's Part G guards on the library names (46 guards, 10.6 s,
  3.98 GB).
- **The 16 mutants, re-run against the library** (lead, 2026-11-10;
  `~/scratch/m1f/mutate_lib.py` in a scratch worktree of `main` `1ecc76c`: each mutant applied to
  `Risch/G0K/Defs.lean` or `Risch/Tower/Level.lean`; Appendix B's guards compiled against
  `Risch.G0K.Defs` alone; then `lake build Risch.G0K.Exists`; the file restored, and the build
  green afterwards). Guards failing, as at v2.1: Q1 2, Q2 2, Q3 1, Q4 1, Q5 7, Q6 10, Q7 1, Q8 1,
  Q9 5, Q10 25, Q11 1; X1 0 (inert), X2 0. **R1–R3** (`Level.lean`): the library does not build
  (`Level.lean`'s own lemmas fail: 3, 1, 1 errors), so no guard runs. **Every mutant that builds
  also breaks a K1–K3 proof** (in `Param.lean` or `Answer.lean`), X1 and X2 included: on the
  library, X2 (no `agree`) is caught by `checkParamK_sound`'s proof, not only at the statement
  level.
- `scripts/test_g0k_statements.py` (signed off by the lead, 2026-11-10, as for ADRs 0006/0007;
  run by `scripts/fullsuite.sh`): the committed form of the negative control above, 2 positive
  and 11 negative controls.

### S4 (front end, producer, corpus): done; T3 and T4 did not fire

- `scripts/g0k_frontend.py` (untrusted): ADR 0009's rules 1–3 for the source; `K` from the
  residues (point at infinity, small `x₀`, rational poles); the parametrization, Hermite
  reduction and the log part over `K` exactly (SymPy's `QQ<sqrt(d)>`); self-checks mirroring
  `checkParamK` and `checkIntegral`, and `F′ = f` numerically at complex points.
- `scripts/test_g0k_frontend.py`: 22 checks pass: the four G0K path integrands get the ADR's
  fields and coefficients; six refusals; seven forgeries rejected with honest counterparts.
- `scripts/run_g0krubialg.py --write` on the 152 conics F2 refused: **122 `integral`, 30
  refused** ("no candidate field"). By field: `ℚ(√3)` 44, `ℚ(√35)` 25, `ℚ(i)` 24, `ℚ(√5)` 12,
  `ℚ(√11)` 7, `ℚ(√−3)` 6, `ℚ(√−2)` 2, `ℚ(√7)` 1, `ℚ(√2)` 1: the prototype's split exactly. 2 min
  13 s.
- Lean (`run_tests.py --only`, under the gate lock): `Test/G0KRubiAlg1–9.lean` (122 guards, each
  `integral`, Rubi's answer) and `Test/G0KPathTests.lean` (the four path tests re-run with the
  producer's witnesses: checklist item 6's stand-ins replaced) all pass; slowest 32.5 s, peak
  4.24 GB. A forged coefficient in a copy fails.
- **No rule-14 flip:** the 122 were refusals (`noCertificate` of G0-Q) and are now answered by a
  different entry point; `corpus/g0q_rubialg_results.json` is unchanged.
- README: the M1 section, and "Not covered" now reads "constants beyond quadratic fields, and
  quadratic fields only at level 0".
- Not done: lemma-map rows (ADR 0009/0010's G0 statements have none either; their statement
  checks are `Test/G0*.lean`, as here).

## Summary

**Two independent parts.**
- **Part R, the parametric tower type.** The executable levels, steps, towers and derivation of
  ADR 0005 (S10, S11) become generic in the constant field `K`: `LvlK K n`, `StepK K n`,
  `TowerK K n`, `TowerK.D`. Today's names are abbreviations at `K = ℚ` (`Lvl := LvlK ℚ`,
  `Tower := TowerK ℚ`, …), with `@[match_pattern]` abbreviations for the constructors
  (`Tower.base`, `Tower.snoc`, `Step.log`, `Step.exp`).
  - **Measured by a trial refactor** on current `main` (`4b48ce3`; branch `adr12-trial-refactor`,
    not for merge): `lake build Risch` and the full test suite are green after **20 changed lines, all in proofs**
    (13 theorems in 10 files, one test `example`).
    **No definition body outside `Level.lean` was edited**, signed off or not: ADR 0006's D1
    bodies, P11b's and ADR 0008's provenance bodies compile unchanged.
  - **The meaning bridge covers towers, not only levels** (review M-3). A test file keeps verbatim
    `Risch.Old` copies of `levelData`, `Lvl.up`/`x`/`t`/`gens`, `Step`, `Tower`, `Tower.D`, ADR
    0006's `theta`/`rad`/`w`, `IsLogTower`, `IsLogBelowExp`, `prefix` and P11b's model derivation
    `MD` (v2.1). It proves that each agrees with the generic definition, through a transport
    `Old.Tower n → Tower n` (a bijection), **for every tower**. Proved on the trial branch; each of
    15 mutants of the `Old` copies breaks it.
  - **Every other `Tower`-recursive definition** (the run: `runUW`, `drvs`, `logDeriv3`,
    `checkTower`, …) is covered by a stated **structural argument**, not by a theorem (v2.1,
    re-review M-1; Part R).
  - `IsRegularTower`, `TowerRelation`, `Realization` and everything above them stay `ℚ`-only in
    M1 (M2 generalizes them).
- **Part G, level 0 over a quadratic field.** G0-Q (ADR 0009) at tower height 0, over a computable
  constant field `K = ℚ(√d)` (Mathlib's `QuadraticAlgebra ℚ d 0`).
  - The untrusted front end chooses `K`, a point on the conic over `K`, the parametrization, and
    an integral certificate for the transformed integrand over `K`.
  - Lean checks the parametrization (ADR 0009's `checkParam`, over `K`), the source, and the
    certificate (Phase 1's generic `checkIntegral`). No root finder over `K` is needed in Lean.
  - **The radicand is rational** (v2, review M-2): `a ∈ ℚ(x)`, read in `K(x)` by `ofQ`. Every
    embedding of `K` then realizes the same user problem.
  - **`integral` means the certificate's identity in `L`** (v2, review H-1): the source integrand,
    in `x` and `y`, equals `(ρv)′ + Σ ρ(cᵢ)·(ρGᵢ)′/ρGᵢ`. v1's `HasElementaryIntegral` is now a
    corollary (K1′). v1's meaning held for every element at height 0, so it could not see the
    certificate. Under v2's meaning, the mutants v1's K1 could not see make K1 false
    ("Statement-level controls").
- **Corpus impact (prototype, untrusted):**
  - **122 of the 152** conics have every residue in one quadratic field and are expected to
    become `integral` (v1: 97). The prototype now also tries the integrand's rational poles as
    points (review M-1).
  - **30 stay refused:** their residues need a field of degree > 2.
  - Refused-to-`integral` changes are not rule-14 flips. They will be recorded.
- **Statements for sign-off:**
  - R1 (the level bridge), K0 (`K` lands in the constants), K1 (soundness: the identity, for every
    producer), K1′ (the elementary-integral corollary), K2 (realizations exist for **every**
    embedding `σ : K →+* C`), K3 (refusals, exactly);
  - definitions E1–E9;
  - S1's bridge test (Appendix C, proved on the trial branch).

  Lean text: Appendix A (compiles; `sorry` = to prove). Tests: Appendix B (56 guards and
  1 example, all pass). Of 16 mutants of the draft, 14 are caught by guards; X1 is inert,
  and X2 is caught at the statement level only.
- **Plan:** S1 (Part R, T1) → S2 (quadratic fields, K0) → S3 (Part G's proofs) → S4 (front end,
  producer, corpus). About 800–2,300 hand-written Lean lines, 1–2 weeks of calendar.

## Context

**What M1 is for.**
- **The 152 F2 conics** with no rational point (`corpus/G0Q_RUBIALG_RESULTS.md`, refused
  "conic: no rational point found").
  - Rubi's answers contain the surds (`∫ dx/√(3x² + 2) = asinh(√(3/2)·x)/√3`), so the constants
    are needed, not artifacts.
  - All 152 have tower height 0: `x` and one quadratic radical, no exp or log.
- **De-risking M2.** Generalizing `Lvl` is the first step of every later number-field stage (the
  scoping note's N4, 220 files mention `Lvl`). Taking it in M1, alone and measured, tells us early
  whether "the `ℚ` statements stay as they are" holds.

**What this ADR does not do:**
- towers over `K` (no exp/log steps over `K`: M2);
- the structure theorem over `K` (M2, `CC_9_3_1`-type);
- `K`-valued constants in the user's problem (the source and the radicand keep ADR 0009's rational
  constants);
- degrees above 2 (the 30);
- trigonometric functions (M2; their open risk is recorded in the scoping note's §6.2).

## Scope

- **In:**
  - E1–E3: the generic core of `Risch/Tower/Level.lean`, with today's names as abbreviations;
  - E4: the quadratic constant fields;
  - E5–E9: G0 at height 0 over `K`;
  - R1, K0–K3;
  - the front end and producer (untrusted Python) for the conics; the corpus run; tests;
    the README section.
- **Out:** everything in "does not do" above.

## Decisions proposed

1. **Generic core, ℚ abbreviations** (Part R, below). The lead's choice in the scoping review;
   T1 is its stop trigger.
2. **Constant fields are `QuadraticAlgebra ℚ d 0`** (`QF d`). It is computable, has
   `DecidableEq`, and `decide +kernel` works on it. Its `Field` instance needs
   `Fact (¬ IsSquare d)`, proved per `d` by `Rat.isSquare_iff` and `decide +kernel` (Appendix B).
   No new class: `LvlK` asks only `[Field K] [DecidableEq K] [CharZero K]`.
3. **The integral is a producer certificate, checked by `checkIntegral`**, not computed in Lean.
   Phase 1's checker is generic over `K` and proved sound and complete (`checkIntegral_sound`,
   `checkIntegral_complete`). The run never answers `notElementary`: at level 0 every rational
   function has an elementary integral over an algebraically closed `C`.
   - **For the same reason, `integral` means the certificate's identity, not "has an elementary
     integral"** (v2, review H-1). The latter is true of every element at height 0, so a meaning
     stated with it would hold whatever the run checked. The identity, read through the
     realization, is what the run's checks guarantee and what a user reads in the printed
     antiderivative. `HasElementaryIntegral` follows from it (K1′).
4. **No embedding `σ : K →+* C` in the realization** (the scoping note's question 5, revised).
   - `K` is algebraic over `ℚ`, so every element of `K` is a constant in any differential field
     of characteristic 0 (K0). A realization's `ρ` therefore sends `K` into the constants, i.e.
     into `C`, and determines the embedding.
   - Quantifying over realizations quantifies over embeddings, so the answers hold for both signs
     of `√3`. **Every embedding occurs** (K2, v2: one realization per `σ`, review L-1), and with a
     rational radicand (decision 6) each one realizes the same user problem (review M-2).
   - What is needed is `agree`: the problem's `K` is embedded the same way on the `t` side (`ρ`)
     and the `x` side (`ev`). Without it the coordinate `t = y − √3·x` could be read with
     `√3 ↦ −√3` on one side only. Under v2's meaning that reading makes K1 false (the review's
     example: `ρ(X) = −x`, so `ρ(t)′` changes sign), so `agree` is load-bearing.
5. **Refusals claim nothing**, as in ADRs 0009–0011. Two are new: `noIntegral` (the producer has
   no certificate over `K`) and `integralRejected` (a producer bug). A refusal does not say the
   input is unanswerable: v1's prototype refused 25 entries that are answerable (review M-1).
6. **The user's problem keeps rational constants:** the source (ADR 0009's `XYExpr`) and, in v2,
   the radicand `a : Lvl 0 = ℚ(x)` (review M-2; v1 allowed `a ∈ K(x)`, so `y² = x² + √3` passed).
   `K` enters only through the coordinate, the stored integrand and the witnesses.

## Part R: how the ℚ statements keep their meaning

**The change** (stage S1), in `Risch/Tower/Level.lean`:

| today | after S1 |
|---|---|
| `def levelData : ℕ → LevelData`, `0 ↦ Frac ℚ` | `def levelDataK (K) … : ℕ → LevelData`, `0 ↦ Frac K` (E1); `abbrev levelData := levelDataK ℚ` |
| `abbrev Lvl n := (levelData n).carrier`, instances | `abbrev LvlK K n := (levelDataK K n).carrier`, generic instances; `abbrev Lvl n := LvlK ℚ n` |
| `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens` | generic `LvlK.*`; the `Lvl.*` names are abbreviations at `ℚ` |
| `inductive Step n`, `inductive Tower : ℕ → Type` | `StepK K n`, `TowerK K` (E2); `abbrev Step := StepK ℚ`, `abbrev Tower := TowerK ℚ`, and **`@[match_pattern] abbrev` for every constructor**: `Tower.base`, `Tower.snoc`, `Step.log`, `Step.exp` (v2) |
| `def Tower.D` (`Differential ℚ := ⟨0⟩` at the base) | `TowerK.D` (E3: `Differential K := ⟨0⟩`, a `letI` inside the definition as today, not an instance); `Tower.D` an abbreviation |
| `Tower.IsLogTower`, the `@[simp]` lemmas | `TowerK.IsLogTower` generic, `Tower.IsLogTower` an abbreviation; the `@[simp]` lemmas keep their `ℚ` statements and names |
| `IsRegularTower`, `TowerRelation` | **unchanged** (`ℚ`-only; M2) |

### The field-notation effect (review H-2), and what the trial measured

**The effect** (Lean 4.35): a tower bound by `induction T` or `cases T` has the type
`TowerK ℚ n`, not `Tower n`. Generalized field notation `T.foo` then looks only for
`TowerK.foo`, so a `Tower.foo` defined outside `Level.lean` and used as `T.foo` on such a variable
stops elaborating.

**Pattern-bound towers are not affected once `Tower.snoc` is a `@[match_pattern]`
abbreviation.** In a pattern `.snoc T s` against `Tower (n+1)`, `.snoc` resolves to `Tower.snoc`,
whose binder has type `Tower n`, so `T : Tower n`. The review's mock (`probe/Abbrev.lean`) had no
`Tower.snoc`; with one added (`~/scratch/adr12/v2/probe/AbbrevSnoc.lean`) both of its pattern
errors disappear, and only a tower bound by `induction` still fails, as expected.

**The trial refactor** (branch `adr12-trial-refactor` from `main` `4b48ce3`, after the conj merge;
not for merge; 2026-11-10, within the one-day timebox):
- `Level.lean` rewritten as in the table above (+90/−49 lines, including docstrings). It compiled
  first time.
- `lake build Risch`, iterated to green in 9 rounds (each round stops at the first failing module
  and what depends on it). **All fix-ups are inside proofs: 19 changed lines in 13 theorem proofs
  in 10 files of `Risch/`, and 1 line in one `example` of `Test/G0SubChecks.lean` (20 in all).**
  By cause:

| cause | lines | where |
|---|---|---|
| `simp [Lvl.gens]` / `simp [Tower.IsLogTower]` now unfolds the abbreviation but not the generic definition's equations: add `LvlK.gens` / `TowerK.IsLogTower` to the simp set | 12 | `Tower/Realization` (2), `Tower/Uniqueness` (3), `Run/Run` (2), `Run/RunTotal` (1), `G0/Param` (1), `G0/Realize` (1), `Hyp/Field` (1), `Test/G0SubChecks` (1) |
| field notation on a tower bound by `cases`/`induction` (H-2): `T.isLogB` → `Tower.isLogB T`, likewise `IsLogBelowExp`, `isLogBelowExpB`, `w` | 8 | `Run/Headline` (2), `Run/UnknownLocal` (3), `Build/Model` (3) |

- **No definition body outside `Level.lean` was edited.** That includes ADR 0006's D1 bodies
  (`Tower.theta`, `rad`, `w`), `Tower.prefix` and `Tower.IsLogBelowExp`
  (`Risch/Run/Question.lean`), P11b's provenance bodies, and ADR 0008's builder. Each compiles
  unchanged. The 13 edited proofs keep their statements' text.
- The executables (`corpus`, `slowtests`, `expcorpus`) build.
- **The test suite** (`scripts/run_tests.py --jobs 10`, every `Test/*.lean` and `Test/Kernel/`,
  155 files including the new `Test/LvlKBridge.lean`; under the gate lock): **one failure,
  `Test/G0SubChecks.lean:114`** (`simp [Pstep, Tower.IsLogTower]` in an `example`, the first cause
  above), fixed by one line; that file and the bridge re-run: pass. **No statement-check file
  failed or needed an edit.** For information only (machine not quiet, 1-min load 10.5 at the
  start, and no `main` baseline in the same conditions): `Test/Kernel/ExitExamples.lean` 69.3 s,
  11.2 GB peak; `Test/Kernel/QLogSemantic.lean` 51.7 s, 13.6 GB.
- **Not measured against `main`:** the kernel examples' time and memory on a quiet machine, the
  full build's time, and the exp corpus. They stay in S1's gate (item 5).

**The review's question: would "elaborated term unchanged, proved by `rfl` against `Risch.Old`
copies" hold for each edited body?**
- **For the 14 edited bodies (13 theorems, 1 test `example`): the question does not arise.** All
  are proofs whose statement text is unchanged, so only the statement's meaning matters, and that is the bridge's
  job (next item).
- **For the signed-off definition bodies, literal `rfl` against an `Old` copy is not available**
  for a variable tower: `Old.Tower` is a different inductive type, so `Old.Tower.theta = Tower.theta`
  does not typecheck. Their elaborated terms do change (they now match on `TowerK ℚ`), although
  their text does not.
- **What does hold, for every tower:** the transport equation, e.g.
  `(Old.Tower.toNew T).theta = Old.Tower.theta T`, proved by recursion on `T`. Each case is
  definitional after rewriting with the induction hypothesis: `Tower.D` needs a two-line congruence
  for its `letI` instance, and the others need `simp only [defs, ih]`. At each fixed numeral the
  levels themselves agree by `rfl` (`example : levelDataK ℚ 3 = Old.levelData 3 := rfl`).
- **So the gate is stated as "text unchanged, and the transport equation proved"**, not as
  "`rfl` against `Old`".

### The meaning bridge (review M-3): `Test/LvlKBridge.lean`

Proved on the trial branch (Appendix C, verbatim; v2.1: 6.2 s, 4.1 GB). **Exactly what is
bridged** (re-review M-1):
- **levels:** `Old.levelData` (today's body, verbatim) and `levelDataK ℚ n = Old.levelData n` for
  every `n`, instances included;
- **towers:** verbatim `Old.Step`, `Old.Tower`, `Old.Tower.D` over `Lvl`, a transport
  `Old.Tower.toNew` with an inverse (`toNew_surjective`, `toNew_injective`: every new tower is a
  transported old one), and `(toNew T).D = Old.Tower.D T` **for every tower**;
- **`Lvl`'s helpers** (v2.1): `Lvl.up`, `Lvl.x`, `Lvl.t` and `Lvl.gens` (verbatim copies), equal
  to today's names for every `n`;
- **through the transport, for every tower:** ADR 0006's D1 (`theta`, `rad`, `w`), `IsLogTower`,
  `IsLogBelowExp` and `prefix`; and (v2.1) P11b's model derivation `MD`
  (`Risch/Tower/ModelOver.lean`), the meaning side of `Test/P11bStatements.lean`'s
  `letI : Differential (MO C n) := ⟨MD C T⟩`. `MD`'s bridge is the re-review's
  `probe/BridgeMD.lean`, adopted unchanged with attribution; its copy is verbatim up to the name
  (`Old.Tower.MD` for `MD`, three places) and fixes the constants' universe at `Type`;
- **nothing else.** In particular not the run (`runUW`, `drvs`, `logDeriv3` in
  `Risch/P11b/Exec.lean`), nor `checkTower` (`Risch/Structure/Check.lean`), nor the other
  `Tower`-recursive definitions (the re-review's scan found 27 with `.snoc`/`.base` arms in
  `Risch/`; approximate). They are covered by the structural argument below.
- **a negative control** inside the file: the log tower's and the exp tower's `D` differ on `t`
  (`decide +kernel`), so the bridge is not about a constant derivation;
- **mutation controls** (`~/scratch/adr12/v3/bridge_mut.py`): 15 mutants of the `Old` copies,
  each breaking the file: B1 `D`'s log step without `/u`, B2 `x′ = 2`, B3–B5 `theta`, `rad`, `w`,
  B6 `IsLogBelowExp`, B7 `prefix`, B8 level 0 `= Frac (Frac ℚ)`; the re-review's B9
  (`IsLogTower` on exp `True`) and B10 (`theta` on log); and (v2.1) B11–B13 `MD` (log step without
  `/u`, exp step without the factor `t`, `x′ = 2`), B14 `Lvl.gens`'s newest generator `x`, B15
  `Lvl.x 0 = 1`. B1, B2 and B11 break it by a heartbeat timeout, not a clean type error; B14 by
  the `show` in `gens_eq` failing.
- **the copies are over the new `Lvl`**, not over `Old.levelData`'s carrier (re-review M-1): `Old.Step`,
  `Old.Tower`, `Old.Tower.D`, `Old.Tower.MD` and the rest are today's text elaborated against
  today's name `Lvl n`, which after S1 is `LvlK ℚ n`. So "today's object" is the composition of
  two results: `levelDataK_eq` (the levels, proved) and the transport (the towers, proved). That
  the composition is today's object is **argued, not proved**: the `Old` text is the same text, and
  `Lvl n` unfolds to a carrier equal to `Old.levelData n`'s by `levelDataK_eq`.

**Why the levels and the transport suffice for the statements.** The statement checks
(`Test/*Statements.lean`) restate signed-off text and close it with the library lemma, so both
sides elaborate against the new definitions: they detect text changes, not meaning changes (review
M-3). A signed-off statement mentions `Lvl`, `Tower`, `Tower.D` and the D1/run definitions. The
bridge shows the listed ones are today's objects, transported, for every `n` and every tower. The
review found no statement whose meaning would shift; the `Algebra ℚ (QF 3)` instances agree by
`rfl`.

**The structural argument (an assumption of the gate, not a theorem; re-review M-1).** After S1,
*every* definition by recursion on `Tower` elaborates to a match on `TowerK ℚ`, so its elaborated
term changes although its text does not. For the definitions not listed above (the run: `runUW`,
`drvs`, `logDeriv3`; `checkTower`; the rest of the 27), the ADR relies on this argument:
- **the text is unchanged** (gate item 2 checks it);
- **it is elaborated against constructors the bridge shows to be a bijection**: `Tower.base`,
  `Tower.snoc`, `Step.log`, `Step.exp` are `@[match_pattern]` abbreviations of `TowerK`'s and
  `StepK`'s, and `Old.Tower.toNew` is a bijection (`toNew_injective`, `toNew_surjective`) that
  sends each `Old` constructor to the corresponding new one;
- **`D` and the levels are equal** (`D_toNew`, `levelDataK_eq`), as are `Lvl`'s helpers;
- so a definition whose arms are the same text, read through these, computes the same function
  of the transported tower. Proving it would need an `Old` copy of each definition and of
  everything it calls; for the run that means copying the run, which the re-review agreed is not
  worth it. The 5 statement-check files compiling unchanged on the trial is consistent with the
  argument, not a proof of it (they detect text changes only).

### What S1 must show (the gate for T1), revised from the trial

1. `lake build` green. No file under `Test/` that restates signed-off statements is edited
   (v2.1 names them, re-review L-4; found by `grep -l "as signed off\|signed-off text\|against
   their signed-off" Test/*.lean`, then read):
   - `Test/ExitStatements.lean`, `Test/P11bStatements.lean`, `Test/Adr6Statements.lean`,
     `Test/Adr7Statements.lean`, `Test/HypSignedOff.lean`;
   - the G0 statement checks: `Test/G0Param.lean`, `Test/G0Source.lean`, `Test/G0Answer.lean`
     and `Test/G0Scaled.lean`'s G2 check (ADR 0009); `Test/G0SubSource.lean` and
     `Test/G0SubAnswer.lean` (ADR 0010);
   - `Test/FastRoots.lean`'s O2-C example.

   Each still passes, and the negative-control scripts (`scripts/test_adr6_statements.py`,
   `scripts/test_adr7_statements.py`) still fail where intended. (The grep's other hits,
   `Test/B1Tests.lean`, `Test/BaseDecidedCex.lean` and `Test/BoundPrimCex.lean`, cite superseded
   or refuted versions, not current statements.) `Test/G0SubChecks.lean` is ADR 0010's signed-off
   *tests*, not statements; the trial's one-line proof fix there is counted in item 4.
2. **No signed-off definition body outside `Level.lean` changes its text.** (Trial: none did.) If
   one must, that body gets an `Old` copy in `Test/LvlKBridge.lean` and a transport equation
   proved for every tower, and the lead is told before merging. **For every `Tower`-recursive
   definition not bridged, this item rests on the structural argument above** (text unchanged,
   elaborated against constructors the bridge shows to be a bijection, `D` and the levels equal):
   an assumption, stated, not a theorem.
3. `Test/LvlKBridge.lean` (Appendix C) passes, with its 15 mutants each failing.
4. Proof fix-ups outside `Level.lean` stay under **60 changed lines** (trial: 20; v1 guessed
   "about 50" and set 150).
5. **Cost:**
   - the kernel examples (`Test/Kernel/ExitExamples.lean`, 85 s and 13 GB at the switch) stay
     within +25% time and do not newly exceed the memory cap;
   - `lake build` time stays within +15%;
   - the exp corpus run stays within +10% (on a quiet machine, under the gate lock).
6. `scripts/check_axioms.sh` and `scripts/check_lemma_map.py` pass.

## Definitions for sign-off (Lean text: Appendix A)

| id | name | file (after the build) | what |
|---|---|---|---|
| E1 | `levelDataK`, `LvlK` (+ instances) | `Risch/Tower/Level.lean` | levels over `K`; `Lvl := LvlK ℚ` |
| E2 | `StepK`, `TowerK` | `Risch/Tower/Level.lean` | tower descriptors over `K`; `Step`, `Tower` at `ℚ`, with `@[match_pattern]` constructor abbreviations |
| E3 | `TowerK.D` | `Risch/Tower/Level.lean` | `x′ = 1`, `c′ = 0` on `K`, the steps as in S11 |
| E4 | `QF d`, `QF.ω` | `Risch/Const/Quadratic.lean` | `ℚ(√d)` as `QuadraticAlgebra ℚ d 0`, a field under `Fact (¬ IsSquare d)` |
| E5 | `G0KInput`, `ofQ` | `Risch/G0K/Defs.lean` | the problem: `n`, **`a ∈ ℚ(x)`** (v2; read in `K(x)` by `ofQ`), `coord`, the source (no steps), the stored `f ∈ K(t)` |
| E6 | `G0KWitness` | same | witnesses: `X`, `Y`, an optional `IntegralCert K` |
| E7 | `checkParamK`, `checkSrcK`, `toTK` (with `substK`, `degXK`, `evalCoordK`) | same | ADR 0009's checkers over `K`; the source must have no steps |
| E8 | `gOfK`, `RefuseK`, `G0KResult`, `rischG0K` | same | the run; `g = f·X′(t)` computed by the run |
| E9 | `OrigRealizationK`, `srcVal`, `XYExpr.hasGen`, `ofRatFnK`, `ofPolyK`, `G0KResult.Holds` | same | ADR 0009's `OrigRealization` at `m = 0`, plus `agree`; **the meaning (v2): the source has no steps and no generator, and equals the certificate's `(ρv)′ + Σ ρ(cᵢ)·logDeriv(ρGᵢ)`** |

**Sanity tests for the new definitions** (CLAUDE.md, "When proposing a definition"; Appendix B):
- `x′ = 1` over `ℚ(i)`, and `x′ ≠ 0`;
- `i′ = 0`, and `(i·x)′ = i`;
- `θ′ = i·θ` for `θ = e^{ix}` (an exp step over `ℚ(i)`);
- `i² = −1`;
- `TowerK.D = Tower.D` at `ℚ` on a log step and an exp step;
- `d = 4` (a square) has no `Field` instance, since `IsSquare 4` holds (this tests the premise:
  the `Fact` cannot be built; review L-3);
- `ofQ` is not the zero map and does not send `x` to a constant: `ofQ(3x² + 2) = 3t² + 2` and
  `ofQ(x⁻¹) = t⁻¹` over `ℚ(√3)` (v2);
- `hasGen` is true on `gen 0` and false on `1/y` and on entry 2064's source (v2).

## Statements for sign-off (Appendix A)

| id | name | says | status |
|---|---|---|---|
| R1 | `levelDataK_rat` | `levelDataK ℚ n = levelData n` for every `n` (instances included); `LvlK ℚ n = Lvl n` by `rfl` for `n ≤ 3` | **proved** in the draft |
| K0 | `deriv_eq_zero_of_isAlgebraic` | in a characteristic-0 differential field, an element algebraic over `ℚ` is a constant | to prove (S2; plan revised, review L-2) |
| K1 | `rischG0K_sound` | for **every** producer and every realization, the answer holds. **v2:** `integral` ⇒ the source has no steps and no generator, and `srcVal f = (ρv)′ + Σ ρ(cᵢ)·logDeriv(ρGᵢ)` with the certificate's `v`, `cᵢ`, `Gᵢ`; refusals claim nothing | to prove (S3) |
| K1′ | `rischG0K_hasElementaryIntegral` | **v2:** `integral` ⇒ `HasElementaryIntegral L (srcVal f)` (v1's K1, now a corollary) | to prove (S3; K1, K0, `hasElementaryIntegral_of_liouville`) |
| K2 | `exists_origRealizationK` | **v2:** with `checkParamK` passed, for **every** embedding `σ : K →+* C` into an algebraically closed `C` of characteristic 0 there is a realization with `ρ(c) = σ(c)` on `K` (`K` algebraic over `ℚ`). v1 asserted one realization and also took `checkSrcK`, which the construction does not need | to prove (S3) |
| K3 | `rischG0K_refused_iff` | each of the five refusals, exactly (which check refused; not that the input is unanswerable) | to prove (S3) |

- **K1 and K2 take `[Algebra.IsAlgebraic ℚ K]`.** For `QF d` instance search finds it, through
  `Module.Finite ℚ (QF d)` (`QuadraticAlgebra.instFinite`) and the instance
  `Algebra.IsAlgebraic.of_finite`, both `#check`ed (with `Mathlib.RingTheory.Algebraic.Integral`
  imported). It also holds for `ℚ`.
- **K1's proof plan** (ADR 0009's G4/G3, transported; v2 stops before the last two steps of v1's
  plan, which now prove K1′):
  - `checkParamK` gives `ρ(X) = ev x`, `ρ(Y) = y` (ADR 0009's `checkParam_sound`, over `K`). The
    review's argument (answer 2): `ψ : K(t) = K(X, Y) → L` with `X ↦ ev x`, `Y ↦ y` and `K` via
    `ev` is well defined because `degXK X = n` makes `Tⁿ − a(X)` irreducible over `K(X)`; then
    `ψ(t) = ρ(t)` by `coord`, and `ψ = ρ` on `K` by `agree`, so `ψ = ρ`;
  - so `srcVal f = ρ(f)` (`checkSrcK`), and `x′ = 1` gives `ρ(t)′ = 1/ρ(X′)`;
  - **the chain rule** `(ρh)′ = ρ(dh/dt)·ρ(t)′` on `K(t)`, with `ρ(c)′ = 0` for `c ∈ K` (K0);
  - `checkIntegral_sound` gives `g = v_t + Σ cᵢ·Gᵢ_t/Gᵢ` in `K(t)`. Apply `ρ` and multiply by
    `ρ(t)′`: `ρ(g)·ρ(t)′ = ρ(f)`, which is the identity.
- **K1 has no `[CharZero L]`, and keeps its signature** (re-review L-3). Its proof uses K0,
  which takes `[CharZero L]`; the instance follows inside the proof from
  `charZero_of_injective_algebraMap` (`#check`ed: `Function.Injective (algebraMap R A) →
  [CharZero R] → CharZero A`), since `C` has characteristic 0 and `algebraMap C L` is injective
  (`C` a field). K1′ states `[CharZero L]` explicitly; it is redundant there and harmless.
- **K1′'s plan:** K1, then `hasElementaryIntegral_of_liouville` (`Risch/Monomial/Converse.lean`)
  with `c = ρ(cᵢ)`, constants by K0. No `Scaled` step is needed any more.
- **K2's proof plan** (ADR 0009's G5): for the given `σ`, take `C(s)` with `s′ = 1/(σX)′(s)` (`X`
  is nonconstant, from `degXK X = n ≥ 1`), `ρ` = `σ` on coefficients with `t ↦ s`, `ev` = `σ` on
  coefficients with `x ↦ (σX)(s)`, `y = (σY)(s)`. `agree` and `ρ(c) = σ(c)` hold by
  construction; `rad` uses that `a` is rational (`σ` fixes it).
- **K0's proof plan (v2, review L-2).** v1 named `Derivation.map_aeval`, which is for an
  `R`-derivation and `P : R[X]`; `L`'s derivation is a `Derivation ℤ`. Clear denominators so the
  minimal polynomial is `p ∈ ℤ[X]`; differentiate `p(a) = 0` (expand `aeval` as a finite sum and
  use `Derivation.leibniz_pow`, or `Differential.deriv_aeval_eq`, `#check`ed by the review, which
  needs a `DifferentialAlgebra`), giving `p′(a)·a′ = 0`, and `p′(a) ≠ 0` by separability in
  characteristic 0.

## Corpus impact

**Measured by the prototype** `notes/research/adr12-conic-proto.py` (untrusted; exact arithmetic
in `ℚ[w]/(w² − d)`).
- **Method:** for each refused conic, try `K = ℚ(√α)` (the point at infinity), `K = ℚ(√r(x₀))` for
  small rational `x₀`, and (v2, review M-1) `K = ℚ(√r(x₀))` for **the integrand's rational poles
  `x₀`**, tried after the others. Transport the integrand to `K(t)`, reduce it by Hermite
  reduction, and test whether every residue of the log part lies in `K`.
- **Why the poles:** a rational pole `x₀` gives a point `(x₀, √r(x₀))` over `ℚ(√r(x₀))`, and the
  integrand's residues at the places over `x₀` lie there. When the integrand decays fast enough at
  infinity, these are all its residues. v1 tried only `x₀ ∈ {0, ±1, ±2, ±½, ±3}` and so missed
  `x₀ = −3/2` (`r(−3/2) = 35/4`).

| outcome | entries | `K` |
|---|---|---|
| all residues in one quadratic `K`: expected `integral` | **122** (v1: 97) | `ℚ(√3)` 44, **`ℚ(√35)` 25 (new: a rational pole as the point)**, `ℚ(i)` 24, `ℚ(√5)` 12, `ℚ(√11)` 7, `ℚ(√−3)` 6, `ℚ(√−2)` 2, `ℚ(√7)` 1, `ℚ(√2)` 1 |
| no candidate quadratic `K`: stays refused (`noIntegral`) | **30** (v1: 55) | — |

- **The 97 of v1 are unchanged** (same per-field counts; the new candidates come after the old
  ones). **The 25 new ones are exactly the review's list** (Rubi lines 2015–2018, 2031–2033,
  2048–2051, 2064–2068, 2076–2080, 2090–2093), all in the family
  `(5 − x)·(3x² + 2)^{k/2}/(2x + 3)^j`; entry 2064 is checked by the draft's run (Appendix B, S35).
- **The 30 that stay refused** each have residues in two different quadratic fields:
  - **16** of the family `(5 − x)·(3x² + 2)^{k/2}/(2x + 3)^j`, presumably those with nonzero residues at
    infinity (`√3`) as well as at `x = −3/2` (`√35`): the review's explanation; the prototype reports
    only that no candidate field contains every residue;
  - **2** entries `(4x² + 3x + 1)/((2x + 1)^j·√(3x² + 2))` (Rubi lines 209–210): `√3` at infinity
    and `√11` at `x = −1/2`;
  - **12** entries `(x² + 5x + 2)·(5x² + 2x + 3)^{±1/2}/(−7x² + 4x + 1)^j`, with poles at
    quadratic irrationalities.

  **Correction to v1:** v1 described its 55 as "43 + 12". The `(5 − x)` family is 41 of them,
  and the other 2 are the `(2x + 1)` entries above.
- Covering the 30 needs `K` of degree 4 (`ℚ(√3, √35)`, `ℚ(√3, √11)`; for the 12, not measured)
  or root sums over `K`: question 2.

- **The choice of `K` is per integrand.** `∫ dx/(x·√(3x² + 2))` has residues `±1/√2`: its field is
  `ℚ(√2)`, with the point `(0, √2)`, not `ℚ(√3)` (Appendix B, sections S2 and S2b). Entry 2064
  needs `ℚ(√35)` (section S35).
- **Expected answers.** 122 `integral` (each to be compared with Rubi numerically, as for F2)
  and 30 refused with reason.
  - **Not a rule-14 flip:** today all 152 are refusals.
  - **The numbers are the prototype's.** S4 confirms them with the Lean checks (T3 if fewer than
    122 are answered or any answer differs from Rubi). One of the new ones (2064) is already
    checked by the draft's run.
- **No other corpus entry changes.** The existing runs do not call the new entry point.
  - Part R must leave every existing answer unchanged. S1 re-runs the exp corpus and compares,
    within T1's timing budget.

## What changes for users

- **A new entry point,** `rischG0K`, next to `rischG0With`, for one quadratic radical with no
  rational point.
  - Its answers state the antiderivative over `ℚ(√d)`: a log coefficient prints as `a + b√d`.
    **That printed antiderivative is what K1 states (v2)**: the identity holds in every
    realization, so for both signs of `√d` (K2 gives a realization for each embedding).
  - The front end pins the user's `√d > 0` (or `i`) by its numerical cross-check (ADR 0009 rule
    3, with complex evaluation). The theorems hold for every embedding (decision 4).
  - The radicand must be rational, as in ADR 0009 (the user's problem has rational constants).
- **Refusals:** today's three, plus `noIntegral` (no certificate over the chosen `K`) and
  `integralRejected`.
- **README:**
  - "Not covered: … constants beyond ℚ" becomes "beyond quadratic fields, and quadratic fields
    only at level 0";
  - S4 writes a stage section like ADR 0011's.

## Stages, timeboxes, stop triggers

**Calibration:**
- reuse-heavy work underran: ADR 0009 was about 1,500 lines at its merge in about two days
  (`Risch/G0/` without `Sub/` is 1,695 lines today, review L-3), ADR 0010 869 lines in a day,
  ADR 0011 3,441 lines against 5,600–15,900 estimated;
- foundational work overran: P10 was about 1,200 estimated and 7,200–12,250 built.

S1 is a refactor and S3 is a transport of ADR 0009's proofs (reuse-heavy). Nothing here is
foundational.

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this ADR: review, sign-off | — | — | — |
| **S1** | Part R: `Level.lean` generic (E1–E3), the abbreviations, fix-ups, `Test/LvlKBridge.lean` (Appendix C: levels and towers, `Old` copies, transport equations); the gate list above | 400–600 (the trial: `Level.lean` +90/−49, 20 lines of fix-ups, the bridge 228) | 2 days | **low–medium (T1; measured by the trial)** |
| **S2** | E4 (`Risch/Const/Quadratic.lean`): `QF`, `Fact` lemmas for the `d` the corpus needs, `Algebra.IsAlgebraic ℚ (QF d)`; K0 proved; Appendix B's Part R/Q guards in `Test/` | 150–400 | 1 day | low |
| **S3** | E5–E9 (`Risch/G0K/`); K1, K1′, K2, K3 proved (transport of ADR 0009's G3, G4, G5, `checkParam_sound`, `checkSrc_sound`; the chain rule on `K(t)` for K1's identity); Appendix B in `Test/G0KChecks.lean`; a statement check `Test/G0KSignedOff.lean` (restated verbatim, `rfl`) with a negative control | 500–1,500 | 4 days | low–medium (T2) |
| **S4** | front end and producer (untrusted Python): choose `K` **from the residues, trying the point at infinity, small rational `x₀` and the integrand's rational poles** (v2, review M-1), the point, `X`, `Y`, `coord`, the certificate over `K` (Hermite plus log part with residues in `K`); rule 3 with complex evaluation; self-test with negative controls; corpus runner and `Test/G0K*.lean`; Rubi comparison; README, lemma-map rows | Python 400–900; generated tests | 3 days | medium (T3, T4) |

- **Total hand-written Lean: 1,050–2,500 lines.** The timebox caps sum to 10 working days.
  Calendar guess: 1–2 weeks after sign-off (the conj merge has happened).

**Stop triggers:**
- **T0.** No library code before sign-off. (The conj merge, B1–B3 and the headline on `main`, is
  done: `4034c74`.)
- **T1 (Part R, the first risk).** Stop and report with options if any item of the S1 gate fails:
  - a statement-check file needs an edit or fails;
  - a signed-off definition body outside `Level.lean` changes its text without an `Old` copy and a
    proved transport equation (gate item 2), or `Test/LvlKBridge.lean` fails;
  - more than 60 lines of fix-ups (the trial: 20);
  - kernel examples above +25% time or newly above the memory cap;
  - build above +15%;
  - exp corpus above +10% or any answer changed.

  **Options then:**
  - (a) **`LvlK` as a separate type for `K`**, with `Lvl` untouched (it duplicates about 150 lines
    of `Level.lean`; nothing outside it changes; M2 then needs the generalization anyway, or an
    equivalence between the two);
  - (b) **level 0 only:** Part G uses `Frac K` and `TowerK.base.D` only, so **M1's corpus result
    does not depend on Part R**, and S2–S4 can proceed while Part R is redesigned.
- **T2 (S3).** Stop if any of these happens:
  - K1 or K2 needs a generalization of v1's `Realization` or of `Scaled` beyond level 0;
  - a signed-off G0 statement would have to change;
  - S3 passes 2,000 lines.
- **T3 (S4, answers).** Stop before committing if any of these happens:
  - an answer differs from Rubi;
  - fewer than 122 entries are answered (v1: 97; the prototype's count with the pole
    candidates);
  - any existing entry's answer changes (rule 14).
- **T4 (S4, cost).** Stop if a generated test file exceeds 6,144 MB or 300 s. Split it first (as
  `Test/G0RubiAlg1–10`).
- **T5 (scope).** Degree-4 fields, root sums over `K`, `K`-constants in the source, and steps
  over `K` are out. Any stage that seems to need them stops and comes back.

## Questions for the lead

The six questions of the scoping note's §7, with this draft's recommendation (v2 updates 1, 2
and 5):

1. **Parametric `LvlK` with `Lvl := LvlK ℚ`, or a separate type?** (v2: measured, review H-2)
   - **Recommend: the abbreviation design, with v2's gate** (S1 gate items 2–4: signed-off
     definition bodies textually unchanged or bridged; `Test/LvlKBridge.lean`; at most 60 lines of
     fix-ups). Option (a) stays T1's fallback.
   - **Why:** the trial on current `main` needed 20 lines, all in proofs, and no definition
     body outside `Level.lean`; no statement check needed an edit. The H-2 effect is real but
     confined to proofs (8 lines), because
     `@[match_pattern] abbrev Tower.snoc` keeps pattern-bound towers at type `Tower n`. The meaning
     bridge is proved for every tower, not only sampled. Option (a) would avoid the 20 lines, but
     it would duplicate `Level.lean` now and still leave the generalization for M2, where the
     same fix-ups (and more) would come back.
   - **Still to measure in S1:** the kernel examples, the build time and the exp corpus (gate
     item 5), on a quiet machine against a `main` baseline.
2. **Quadratic fields first?**
   - **Recommend: yes.** 122 of the 152 need nothing more (v1: 97; review M-1).
   - For the 30, choose later between three options:
     - a tower of two `QuadraticAlgebra`s (computable now, but its `Field` instance needs a
       norm-based irreducibility proof per pair);
     - a general `ℚ[z]/(m)` (CompPoly's `Ext` with Bézout inversion and an irreducibility
       certificate);
       - **Reach limit of that certificate (recorded 2026-11-14, from ADR 0029; lead).**
         - **The finding.** `m = z⁴ + 1` is irreducible over `ℚ` but reducible mod every
           prime. It turned up on the smooth quartic `x⁴ + y⁴ = 1`, whose place at infinity has
           residue field `ℚ(ζ₈)`. G2 cannot witness that place, so no `L(D)` on that curve can
           be certified.
         - **Single-prime certificates.** ADR 0025's `checkIrrQ` is one: one prime `q`, and
           Rabin's test that `m mod q` is irreducible. It can certify `m` exactly when the Galois
           group contains a `(deg m)`-cycle (Chebotarev), as in ADR 0025's `V₄` guard.
         - **Certificates combining degree patterns from several primes** reach further. They
           fail exactly when some `0 < d < deg m` is a sum of cycle lengths in every element of
           the Galois group.
           - A quartic with Galois group `A₄` has no 4-cycle, so no single prime certifies it.
             Its patterns `3 + 1` and `2 + 2` together do.
           - `z⁴ + 1` defeats both kinds. Its group is `(ℤ/2)²`, with cycle types `1+1+1+1` and
             `2 + 2`, so `d = 2` always fits.
         - **Routes.** Here the field is biquadratic, `ℚ(ζ₈) = ℚ(i, √2)`, so ADR 0021's
           `checkBQ` (a non-square criterion) would certify it without factoring. A general
           `ℚ[z]/(m)` needs a certificate that does not rely on factoring mod primes.
     - root sums over `K` in the level-0 certificate.
   - Which degree the 12 quadratic-pole entries need is not yet measured.
3. **M1 as its own milestone, before the refactor?**
   - **Recommend: as now drafted.** Part R is in M1 as you asked, but Part G does not depend on
     it (T1's option (b)), so a T1 stop does not block the conics.
4. **Route C for trigonometric functions (ℚ(i), complex exponentials), real form untrusted?**
   - **Recommend: yes, for M2.** The `log(sin x)`/`e^{ix}` model issue is recorded as an open M2
     risk in the scoping note (§6.2, N-T5).
   - M1 has no steps, so it is unaffected.
5. **`σ : K →+* C` as data of a realization?**
   - **Recommend: no** (revised from the scoping note). K0 makes the embedding a consequence of
     the realization, and the statements quantify over all of them.
   - Only `agree` is needed (decision 4). The same will hold in M2's `Realization`.
   - **v2, after the review:** the argument is now exact. K2 gives a realization for every
     embedding (L-1), the radicand is rational so every embedding realizes the same problem
     (M-2), and K1's identity makes `agree` load-bearing: without it K1 is false (H-1).
6. **`CC_9_3_1` scheduled independently?**
   - **Recommend: yes, as its own spike after the conj merge.**
   - It serves both B1's root-sum case over `ℚ` and the structure theorem over `K` (M2).
   - The conj session owns B1 until then.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2 (items 2–3 and the mutants re-run on v2.1)

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `K` (the type) | the call | problem data (the front end's choice of constant field) | — (any `K` with the instances; the theorems hold for every `K`) |
| `n`, `a` | `G0KInput` | problem data (the radical: part of the problem's statement, as in ADR 0009). **v2: `a ∈ ℚ(x)`**, read in `K(x)` by `ofQ` | `checkParamK`: `Yⁿ = ofQ(a)(X)` |
| `coord` | `G0KInput` | problem data (the coordinate `t`) | `checkParamK`: `Σ coord[i](X)·Yⁱ = t` |
| `src` | `G0KInput` | problem data (the user's integrand) | `toTK`, compared with `f` |
| `f` | `G0KInput` | problem data (the stored integrand; tied to `src` by `checkSrcK`) | `gOfK` |
| `X`, `Y` | `G0KWitness` | witness (the parametrization) | checked by `checkParamK`; `g = f·X′(t)` computed by the run |
| `integral` | `G0KWitness` | witness (`v` and `(cᵢ, Gᵢ)`, a solution) | checked by `checkIntegral` against the computed `g` |

- **No problem data comes from a witness, and no sub-problem is supplied:** `g` is `gOfK`,
  computed by the run.
- **Nothing cites a sub-problem.** Refusals claim nothing; `integral` cites only its own checked
  certificate, and (v2) its meaning is that certificate's identity.
- **The verdict cannot depend on the witnesses,** because every answer is `integral` or a refusal.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `K = ℚ` (the generic run at `ℚ`) | `integral` on `∫ dx/√(x² + 1)` | guard (SQ) |
| `d` a square (`QF 4`) | no `Field` instance: `IsSquare 4` holds, so its `Fact` cannot be given (the example tests this premise, review L-3) | example |
| characteristic `p` | out: `CharZero K` (E1), `CharZero C` (K1, K2) | — |
| the zero derivation | out: `x′ = 1` is a field of the realization; `TowerK.D x = 1` and `≠ 0` | guards |
| producer gives nothing | `noCertificate` | guard |
| `n = 0` | `certificateRejected` | guard |
| **forgery:** `n = 0`, `a = 1`, constant `X`, `Y = t`, `coord = [0, 1]` (every other clause holds, `g = 0`) | `certificateRejected` (by `1 ≤ n` alone; without it, `integral` for an arbitrary `y`) | guard; mutant Q8 |
| constant `X` | `certificateRejected` | guard |
| `Y` scaled by 2; `Y` negated | `certificateRejected` | two guards |
| the coordinate holds, `Y² ≠ a(X)` (the parametrization of another conic) | `certificateRejected` | guard; mutant Q1 |
| the conjugate embedding in the coordinate (`t = y + √3·x`) | `certificateRejected` | guard |
| a radicand that is a square over `K` (`3x² = (√3·x)²`) | `certificateRejected` (degree) | guard; mutant Q3 |
| **an irrational radicand** (v2, review M-2; v1's probe P1, `y² = x² + √3`) | unrepresentable: `a : Lvl 0`. A witness for `x² + √3` against the nearest rational radicand `x² + 3` is `certificateRejected` | guard; `ofQ` guards; mutants Q10, Q11 |
| a source with a step; a source naming a generator (twice, one with stored `0`) | `sourceMismatch`; and (v2) `Holds` requires no steps and no generator, so a run accepting them makes K1 false | three guards; mutants Q4, Q7; the `hasGen` guard |
| an inverse of zero in the source (`1/(y − y)`) | `sourceMismatch` | guard (mutant X1, dropping `toTK`'s zero test, survives and is inert: `srcVal` and `toTK` both read `0⁻¹ = 0` and `checkSrcK` compares with the stored value) |
| a stored integrand that is not the source | `sourceMismatch` | guard |
| zero integrand | `integral` with the empty certificate | guard |
| a certificate with `G = 0` | `integralRejected` | guard |
| the empty certificate for a nonzero integrand | `integralRejected` | guard |
| the conjugate log coefficient (`+√3/3`; over `ℚ(√35)`, `−41√35/1225`) | `integralRejected` | two guards |
| a certificate without its rational part (entry 2064) | `integralRejected` | guard (S35) |
| residues outside `K`: no certificate | `noIntegral` | guard (S2b) |
| residues outside `K`: a forged certificate (the `ℚ(√2)` answer's shape over `ℚ(√3)`) | `integralRejected` | guard (S2b) |
| **outside the call-site shape** | K1 is stated for every producer; `checkIntegral_sound` for every `f` and certificate (generic, proved). Generality holds | — |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `certificateRejected` | the five path tests' witnesses pass `checkParamK` |
| `sourceMismatch` | the five path tests' sources pass `checkSrcK` |
| `noIntegral`, `integralRejected` | the path tests' certificates pass `checkIntegral` |
| `noCertificate` | every test with a producer |

### 4. No unstated signatures

Every function of the run has a statement:
- `checkParamK`, `checkSrcK` and `gOfK` through K1 (with `checkParam_sound`/`checkSrc_sound`
  transported in S3);
- `checkIntegral` through Phase 1's `checkIntegral_sound`;
- `rischG0K` through K1, K1′ and K3;
- `OrigRealizationK` through K2;
- `ofQ` through K1 and K2 (its value is pinned by two guards);
- E1–E3 through R1 and, for towers, the bridge of Appendix C.

### 5. Path coverage

- **`rischG0K` has six exits** (`integral` and five refusals), each reached by a guard.
- **End-to-end path tests** (each runs `checkParamK`'s four clauses, `checkSrcK`, `gOfK`,
  `checkIntegral`, to `integral`):
  - `∫ dx/√(3x² + 2)` over `ℚ(√3)` (`g = −(√3/3)/t`, checked);
  - `∫ dx/(x√(3x² + 2))` over `ℚ(√2)` (point `(0, √2)`);
  - `∫ dx/√(−4x² − 9)` over `ℚ(i)` (no real points);
  - `∫ dx/√(x² + 1)` over `ℚ`;
  - **v2: Rubi line 2064**, `∫ (5 − x)/((2x + 3)²·√(3x² + 2)) dx` over `ℚ(√35)`, the point over
    the pole `x = −3/2` (review M-1): a corpus entry v1's prototype refused, with a rational part
    and a log part.
- **README claims:** none about constants beyond `ℚ` today. S4 writes M1's, checked against
  K1–K3.

### 6. Stand-ins

- **The witnesses in Appendix B are written by hand** (from the prototype's parametrization
  formulas): stand-ins for the producer. Entry 2064's witness and certificate come from the
  reviewer's untrusted generator (`~/scratch/review-adr12/scripts/cert2064.py`) and are checked by
  the draft's own run.
- S4 re-runs the five path tests with the producer's computed witnesses before claiming the corpus
  numbers.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| Part R changes the meaning of a `ℚ` statement | a signed-off theorem about other objects | `levelDataK_rat` for the levels; for towers, the transport equations of Appendix C (S1's gate items 2–3) |
| the stored integrand is not the source in `t` | an answer about another integrand | `rischG0K_sound` (v2: the identity is about the source) |
| the parametrization is wrong (`y` not a square root of `a`, `t` not the coordinate) | an answer about another curve | `rischG0K_sound` |
| `K` embedded differently in `t` and in `x` (a conjugate on one side) | the identity transported with the wrong `√d` | `rischG0K_sound` (through the realization field *agree*; without it v2's K1 is false), `exists_origRealizationK` (*agree* is satisfiable) |
| a log coefficient in `K` that is not a constant of `L` | the chain rule and the converse Liouville step fail silently | `deriv_eq_zero_of_isAlgebraic` |
| a wrong integral certificate (e.g. the conjugate coefficient) | a false `integral` | `rischG0K_sound` (v2: the certificate's identity), `checkIntegral_sound` |
| the transformed integrand chosen instead of computed (rule 9c) | a certificate for another `g` | `rischG0K_sound` |
| the `n = 0` forgery | `integral` for an arbitrary `y` | `rischG0K_sound` |
| the answer depends on the embedding (the user's sign of `√d`) | true for `√3`, false for `−√3` | `rischG0K_sound` (every realization), `exists_origRealizationK` (every embedding has one), `deriv_eq_zero_of_isAlgebraic` |
| an irrational radicand (a problem that is not the user's, different under each embedding) | an answer about `y² = x² ± √3` | the type of the radicand (*Lvl 0*, i.e. `ℚ(x)`) in `G0KInput`; `exists_origRealizationK` (each embedding realizes the same rational problem) |
| a source with generators or steps, read as `0` | an answer about another integrand | `rischG0K_sound` (v2: `Holds` requires none) |
| `integral` read as "has an elementary integral" only | a meaning no run can violate (v1) | `rischG0K_sound` states the identity; `rischG0K_hasElementaryIntegral` is the corollary |
| realizations do not exist (vacuous answers) | every statement vacuously true | `exists_origRealizationK` |
| a refusal read as "not answerable" | a coverage claim nobody proved | `rischG0K_refused_iff` (a refusal says which check refused, nothing more; review L-3) |

`check_failure_sites.py` passes on these 14 rows, and its negative control fails (output under
"Commands run").

### Statement-level controls (v2, review H-1)

With v1's meaning, the mutants below were caught only by `#guard`s on the run's tag: every one of
them still satisfied v1's K1. Under v2's meaning each makes K1 **false**, so no proof of K1 can
survive it. The `K(t)` side is machine-checked (Appendix B, `StmtControls`). Carrying it into `L`
is K1's proof: `ρ` is injective and commutes with the derivations up to the factor `ρ(t)′`, so a
false identity in `K(t)` stays false in every realization.

| mutant | the run then answers | why v2's K1 is false | `K(t)` guard |
|---|---|---|---|
| Q5 skip `checkIntegral` | `integral` with the conjugate coefficient `+√3/3` on `∫ dx/√(3x² + 2)` | the identity `1/y = (√3/3)·logDeriv(ρt)` is false | `checkIntegral g (+√3/3) = false` |
| Q6 `g := f` (no `X′`) | `integral` with a certificate of `f`: source `y`, stored `f = t/2 + 1/t`, `v = t²/4`, `log t` (v2.1: the re-review's case, L-2) | the identity needs `g = f·X′`; `holds_L.py` (re-review, SymPy) finds `Holds` false under both embeddings | `checkIntegral f certQ6 ∧ ¬checkIntegral g certQ6`; honest control: `g`'s certificate gives `integral`, `certQ6` gives `integralRejected` |
| Q9 skip `checkSrcK` | `integral` for stored `f = y` with the source `1/y` | the identity is about the source `1/y` | `toTK (1/y) ≠ some Y` |
| X2 delete `agree` | (realizations change) with `√3 ↦ −√3` on `ev` only, `ρ(X) = −x` | `ρ(t)′` changes sign, so the identity reads `ρ(g)·ρ(t)′ = −ρ(f)` | `checkIntegral (−g) cert1 = false` |
| Q7 `gen ↦ 0` | `integral` for `∫ log x` with source `gen 0`, answering `0 = 0` | **a real catch** (re-review L-1): `srcVal` reads generators as `0`, so without the `hasGen = false` conjunct K1 would hold | `hasGen` guard |
| Q4 no `steps = []` | `integral` for a source with a step but no generator | **a scope clause, by construction** (re-review L-1): the identity in `L` is still the correct antiderivative, since the integrand never mentions the generator; `steps = []` restates `checkSrcK`'s check, so Q4 makes K1 false only because the meaning says "M1 answers height-0 problems". Not a wrong answer caught | (the `steps` conjunct) |

Mutants not in this table either falsify a guard of the run's checks directly (Q1–Q3, Q8, Q10,
Q11) or are inert (X1, above).

### Mutation controls (Appendix B's guards against mutants of Appendix A)

`flock ~/scratch/ci-local/lock timeout 1800 python3 ~/scratch/adr12/v2/mutate.py
~/scratch/wt-adr12` (v2.1: `timeout 1200 python3 -I ~/scratch/adr12/v3/mutate.py ~/scratch/wt-adr12`): each mutant of `Draft.lean`, compiled with `Tests.lean`, must fail (except
X1 and X2, which no guard can see: above).

| mutant | guards failing (v2.1; v2 in brackets where different) |
|---|---|
| Q1 `checkParamK` without the radical equation | 2 |
| Q2 `checkParamK` without the coordinate | 2 |
| Q3 `checkParamK` without the degree | 1 |
| Q4 `checkSrcK` without `steps = []` | 1 (and v2's K1 false: statement-level controls) |
| Q5 the run skips `checkIntegral` | 7 [6] (and v2's K1 false) |
| Q6 `gOfK` without the factor `X′` | 10 [6] (and v2's K1 false) |
| Q7 `toTK` reads a generator as `0` | 1 (and v2's K1 false) |
| Q8 `checkParamK` without `1 ≤ n` | 1 (the forgery) |
| Q9 the run skips `checkSrcK` | 5 (and v2's K1 false) |
| Q10 `ofQ` evaluates at `x = 0` (v2) | 25 [23] |
| Q11 `ofQ` drops the denominator (v2) | 1 (the `ofQ(x⁻¹)` guard) |
| R1 `levelDataK` with level 0 = `Frac (Frac K)` | does not compile: 141 errors [131] |
| R2 `TowerK.D` with `x′ = 2` | 15 [13] |
| R3 `TowerK.D`'s log step without the division by `u` | 4 |
| X1 `toTK` without the zero-inverse check | 0: **inert** (`srcVal` and `toTK` both read `0⁻¹ = 0`; `checkSrcK` compares with the stored value) |
| X2 `OrigRealizationK` without `agree` | 0: **no guard can see a realization field**; v2's K1 is false without it (statement-level controls) |

- **14 of 16 caught by guards**; X1 is inert and X2 is caught at the statement level only.
- v1's 12 mutants keep their names; Q10, Q11 (v2) and X1, X2 (the review's) are new.

## Notes for the radicals track (stage 2b; review answer 5)

Recorded at the lead's request (2026-11-10) for the stage-2b session; **not part of M1** and not
checked here beyond the review's reading. The review read `Risch/Hyp/` on `main` and found that
`LvlK K 0` with `TowerK.base.D` is what stage 2b's 50 quadratic-residue entries need over `K`, but
that `Risch/Hyp/` is `ℚ`-bound today:
- `D0 := Tower.base.D`; `pcoeff : ℚ`; `toR0`/`RatFunc ℚ` (21 and 12 uses in `Checks.lean`); 25
  `algebraMap ℚ` uses in `Checks.lean`;
- its E1–E7 (`HElt`, `toH`, `HypInput`, the realization) are signed-off ADR 0011 definitions.

What a `K` version would need (the review's list):
- **(a)** `K`-generic copies, or generalizations, of E1–E7 and the checks, with `P` and the source
  kept rational (as this ADR's decision 6 does for the radicand);
- **(b)** a 2b-1 certificate whose `cⱼ ∈ K` (K0 gives constancy);
- **(c)** for the meaning, either a realization with one map `ev : K(x) →+* L` (no `agree`, since
  there is only one map), or, better, a lemma that every `ℚ`-realization of the rational problem
  extends to a `K`-realization (true for `C` algebraically closed, since `ev x` is transcendental
  over `C`);
- **(d)** `Frac`/`RatFunc` transport, which is already generic (`Risch/Tower/Frac.lean`,
  `Risch/Rational/Transport.lean`).

Unlike this ADR's `integral`, stage 2b's is not vacuous (genus ≥ 1), so its statement can stay
`HasElementaryIntegral`. None of this needs Part G's `agree`. M1's Part R (the generic `LvlK`) is
the shared prerequisite.

## Follow-ups

- **F1 (ADR 0009/0010; recorded 2026-11-10, lead).** `integral` at height 0 has v1's vacuity.
  ADR 0009's `G0Result.Holds` and ADR 0010's `SubResult.Holds` both define
  `.integral ⇒ HasElementaryIntegral L (R.srcVal inp.src.f)`. When the realization field is
  `C(s)` with `s′ ∈ C(s)` (ADR 0009 at `m = 0`: `gen` gives `L = C(ρ t)`), every element has an
  elementary integral, so the statement holds whatever the run checked. **Proposed:** strengthen
  the meaning to the certificate's identity read through the realization, as v2 does here (E9),
  with `HasElementaryIntegral` as a corollary and statement-level controls. Not checked here:
  which ADR 0010 inputs reach a realization field of that form. Its stored tower always has the
  substitution step (`m ≥ 1`), but an exp-kind substitution can still give a field where every
  element is integrable. Changing a signed-off meaning needs the lead's sign-off; this ADR does not
  change it.
- **F2 (lemma-map rows; recorded 2026-11-10, lead).** Add `notes/lemma-map.md` rows for every
  signed-off statement of ADRs 0009, 0010, 0011, 0012 and 0013, for consistency with ADRs
  0006/0007, whose statements have rows (`check_lemma_map.py` check 3b covers
  `Test/*Statements.lean`). Today these ADRs' statement checks are `Test/G0Param.lean`,
  `Test/G0Source.lean`, `Test/G0Answer.lean`, `Test/G0Scaled.lean`, `Test/G0SubSource.lean`,
  `Test/G0SubAnswer.lean`, `Test/HypSignedOff.lean` (ADR 0011) and ADR 0013's statement
  checks, and `Test/G0KSignedOff.lean`,
  and none of their lemmas has a row. Not done here.
  **Done (lemma-map sweep, 2026-11-11; lead's request):** RISCH-136 (ADR 0009), RISCH-137 (0010),
  RISCH-138 (0012), RISCH-139 (0013) and RISCH-140 (0015), 51 lemmas in all, each the closing
  theorem of a statement in those files. ADRs 0011, 0014 and 0016 already had rows for all of
  theirs; G3/G3′, J3s/J3s′ (RISCH-124) and ADR 0013's G3 (RISCH-130) too. `G0KSignedOff.lean`'s
  four `rfl` examples pin definition bodies and have no lemma. Check 3b still reads only
  `Test/*Statements.lean`, so nothing yet enforces rows for these files.

## Changes from draft v1 (the review's findings; `notes/reviews/2026-11-10-adr12.md`)

| finding | change in v2 |
|---|---|
| **H-1** `integral`'s meaning vacuous | E9's `Holds (.integral …)` is the certificate's identity in `L`, read through the realization, plus "no steps, no generator". K1 states it; K1′ (new) is v1's `HasElementaryIntegral` as a corollary. Statement-level controls for Q4–Q7, Q9, X2 are recorded (checklist), with `K(t)`-side guards in Appendix B. Failure-site rows that overclaimed now cite a statement that gives them. |
| **H-2** T1 trips on field notation | Trial refactor on current `main` (Part R): 20 lines of fix-ups, all in proofs, 0 definition bodies, build and test suite green; `@[match_pattern] abbrev Tower.snoc`/`Step.log` added to the design; gate item 2 is "text unchanged, or an `Old` copy and a transport equation", fix-up cap 60. Recommendation: the abbreviation design (question 1). |
| **M-1** 25 of the 55 answerable over `ℚ(√35)` | The prototype also tries the integrand's rational poles: 122 / 30 (Corpus impact). Entry 2064 is a path test over `ℚ(√35)`. S4's producer tries the poles; T3's threshold and the README text use the new count. |
| **M-2** radicand may be irrational | `G0KInput.a : Lvl 0` (`ℚ(x)`), read by `ofQ`; degenerate row and guards; mutants Q10, Q11. |
| **M-3** bridge covers levels only | `Test/LvlKBridge.lean` (Appendix C): `Old` copies of `levelData`, `Step`, `Tower`, `Tower.D`, D1's `theta`/`rad`/`w`, `IsLogTower`, `IsLogBelowExp`, `prefix`; transport equations for every tower; proved on the trial branch; 8 mutants each break it. Part R's heading no longer says "definitionally". |
| **L-1** K2 for every embedding | K2: `∀ σ : K →+* C, ∃ … R, ∀ c, R.ρ (const c) = algebraMap C L (σ c)`; `checkSrcK` dropped from its hypotheses (not needed). |
| **L-2** K0's plan | Revised: clear denominators to `ℤ[X]`, `Derivation.leibniz_pow` or `Differential.deriv_aeval_eq` (both `#check`ed). |
| **L-3** small points | The `d = 4` row says it tests the premise; the refusal row reworded ("a refusal read as 'not answerable'"); the calibration line gives today's 1,695 lines. |
| answer 5 (stage 2b) | "Notes for the radicals track". |
| the lead's follow-up | "Follow-ups" F1 (ADR 0009/0010). |

**What did not change:** E1–E4, E6, E8 (the run and its refusals), E7 except `ofQ` in
`checkParamK`'s radical equation, R1, K3, decisions 1–2, the stage split, T2, T4, T5.

## Changes in draft v2.1 (the targeted re-review; `notes/reviews/2026-11-10-adr12v2.md`)

No statement and no definition of Appendix A changed (Appendix A is byte-identical to v2's).

| finding | change in v2.1 |
|---|---|
| **M-1** the bridge covers fewer definitions than Part R said | Part R lists exactly what is bridged and states the **structural argument** (text unchanged, elaborated against constructors the bridge shows to be a bijection, `D` and the levels equal) as the assumption covering the other `Tower`-recursive definitions; gate item 2 says it rests on it. The bridge gains `MD` (the re-review's `probe/BridgeMD.lean`, adopted with attribution) and `Lvl.up`/`x`/`t`/`gens`; seven new bridge mutants (B9, B10 the re-review's; B11–B15). The run (`runUW`, `drvs`, `logDeriv3`) stays under the structural argument. Part R says the `Old` copies are over the new `Lvl`, and that their composition with `levelDataK_eq` is argued. |
| **L-1** Q4's control is by construction | The statement-level controls table marks Q4 as a scope clause and Q7 as a real catch. |
| **L-2** Q6's guard is a proxy | Appendix B: the re-review's concrete case (source `y`, stored `f = t/2 + 1/t`, `v = t²/4`, `log t`) replaces the proxy guard: `checkIntegral f certQ6 ∧ ¬checkIntegral g certQ6`, plus the run's answers on it (`g`'s certificate: `integral`; `certQ6`: `integralRejected`) and `g`'s certificate checked directly. 53 → 56 guards. |
| **L-3** K1 omits `[CharZero L]` | K1's signature kept; its plan notes that `CharZero L` follows from `charZero_of_injective_algebraMap` (`#check`ed). |
| **L-4** gate item 1 does not name the G0 files | Gate item 1 names every statement-check file. |

## Commands run (2026-11-10)

### Draft v2.1

Scratch: `~/scratch/adr12/v3/` (copied from `v2/`; Appendix A unchanged).
- `git commit` on the trial branch: `e4e2893` (`Test/LvlKBridge.lean` +95/−1).
- `lake env lean Test/LvlKBridge.lean` (trial worktree): no errors; 6.22 s, 4,128,996 KB
  (`/usr/bin/time`). The `#print axioms` of `MD_toNew`, `Lvl.gens_eq`, `Lvl.x_eq`, `D_toNew`
  (appended in a scratch copy): `propext`, `Classical.choice`, `Quot.sound`.
- The new `Old` copies against `git show 4b48ce3:…` (script): `Lvl.up`, `Lvl.x`, `Lvl.t`,
  `Lvl.gens` identical; `MD` differs only in the name (`Tower.MD`, three lines).
- `python3 -I ~/scratch/adr12/v3/bridge_mut.py` (from the trial worktree; mutants written to
  `~/scratch/adr12/v3/bmut/`): B1–B15 each exit 1 (`v3/bridge_mut.txt`), 1 min 52 s.
- `lake env lean ~/scratch/adr12/v3/All.lean` (worktree `~/scratch/wt-adr12`): no errors; 5
  warnings `declaration uses 'sorry'` (K0, K1, K1′, K2, K3); 11.64 s, 3,364,664 KB.
- `timeout 1200 python3 -I ~/scratch/adr12/v3/mutate.py ~/scratch/wt-adr12` → `v3/mut.txt`
  (the table above), 3 min 0 s.
- `#check @charZero_of_injective_algebraMap` (`v3/Names.lean`): exists, as quoted in L-3.
- `grep -l "as signed off\|signed-off text\|against their signed-off" Test/*.lean`: the 15 files
  read for gate item 1.

### Draft v2

Scratch: `~/scratch/adr12/v2/`.

**The trial refactor (H-2, M-3)**, worktree `~/scratch/wt-adr12r`, branch `adr12-trial-refactor`
from `origin/main` `4b48ce3` (`.lake/packages` symlinked, `.lake/build` copied from
`~/scratch/wt-k1b`):
- `lake build Risch.Tower.Level` after the rewrite: "Build completed successfully" (no edit
  needed).
- `systemd-run --user --scope -p MemoryMax=48G nice timeout 5400 lake build Risch`, nine rounds
  (`~/scratch/adr12/v2/trial/round.sh`, outputs `build1.out`–`build9.out`). Failing modules per
  round: `Tower/Realization`; `Tower/Uniqueness`; `Run/Run`; `Run/RunTotal`; `Run/Headline`;
  `Run/UnknownLocal`; `Build/Model` and `G0/Param`; `Build/Model`, `G0/Realize`, `Hyp/Field`;
  round 9: "Build completed successfully (3097 jobs)". `Structure/Check` (ADR 0006 D1) built
  unedited in round 7.
- `timeout 1800 lake build corpus slowtests expcorpus`: "Build completed successfully (6185
  jobs)".
- `timeout 5400 python3 scripts/run_tests.py --jobs 10` (`trial/tests1.out`; waited 801 s for the
  gate lock): `tests fail=1` (`Test/G0SubChecks.lean:114`, unsolved goal
  `TowerK.IsLogTower …`); after the one-line fix, `run_tests.py --only Test/G0SubChecks.lean
  Test/LvlKBridge.lean`: `tests fail=0` (13.8 s / 4.3 GB; 6.0 s / 4.7 GB).
- `git diff --stat` (trial branch, excluding the new test): 12 files, `Level.lean` +90/−49, the
  rest 20 lines changed.
- `lake env lean Test/LvlKBridge.lean`: no errors; 6.6 s, 4.1 GB (`/usr/bin/time`).
- `python3 ~/scratch/adr12/v2/trial/bridge_mut.py`: B1–B8 each exit 1 (B1, B2: heartbeat
  timeout in the `D` cases; B3–B5, B7: unsolved goals; B6, B8: type mismatch).
- `lake env lean ~/scratch/adr12/v2/probe/AbbrevSnoc.lean` (the review's mock plus
  `@[match_pattern] abbrev Tower.snoc` and an `induction` example): the only field-notation
  error is in the `induction` example (line 33). The review's original mock, re-run: its two
  pattern errors and "Unknown constant `Tower.snoc`".

**The draft** (worktree `~/scratch/wt-adr12`, build as for v1):
- `lake env lean ~/scratch/adr12/v2/All.lean` (Appendix A then B): no errors; 5 warnings
  `declaration uses 'sorry'` (K0, K1, K1′, K2, K3); all 53 `#guard`s pass; 15.5 s, 3.36 GB.
- `lake env lean ~/scratch/adr12/v2/Names.lean`: `Differential.deriv_aeval_eq`,
  `Derivation.leibniz_pow`, `Risch.Frac.mk`, `Risch.Frac.ofP`,
  `Risch.hasElementaryIntegral_of_liouville`, `Risch.checkIntegral_sound`,
  `Risch.checkIntegral_complete` all resolve.
- `flock ~/scratch/ci-local/lock timeout 1800 python3 ~/scratch/adr12/v2/mutate.py
  ~/scratch/wt-adr12`: the mutation table (`mut.txt`).
- `python3 scripts/check_failure_sites.py notes/decisions/0012-number-field-constants-m1.md
  --section "Pre-sign-off checklist" --draft ~/scratch/adr12/v2/Draft.lean`: 14 `ok` rows,
  "failure-site check passed (14 rows, …)", exit 0 (`fs.txt`). Negative control
  (`AdrMut.md`, `rischG0K_hasElementaryIntegral` renamed `…_bogus`): "FAIL row `integral` read as
  "has an elementary integral" only: undeclared: rischG0K_hasElementaryIntegral_bogus", exit 1
  (`fs-control.txt`).

**The corpus** (M-1):
- `flock ~/scratch/ci-local/lock timeout 900 ~/venvs/risch/bin/python -I
  notes/research/adr12-conic-proto.py corpus/g0q_rubialg_results.json` (`proto_v2.txt`; 0 lines
  containing "error"):

  ```
    44  split over Q(sqrt(3)) via inf
    30  no candidate K splits
    25  split over Q(sqrt(35)) via pt
    24  split over Q(sqrt(-1)) via inf
    12  split over Q(sqrt(5)) via inf
     7  split over Q(sqrt(11)) via pt
     6  split over Q(sqrt(-3)) via inf
     2  split over Q(sqrt(-2)) via pt
     1  split over Q(sqrt(7)) via inf
     1  split over Q(sqrt(2)) via pt
  ```
- The 25 entries refused by v1 and split by v2 (`comm` of the two runs' `NO SPLIT` lines): Rubi
  lines 2015–2018, 2031–2033, 2048–2051, 2064–2068, 2076–2080, 2090–2093, the review's list.

**Provenance** of the review report: `python3 ~/scratch/adr12/v2/prov.py <transcript>
~/scratch/review-adr12/REPORT.md` (`notes/reviews/2026-11-10-adr12.md`).

### Draft v1

All in the worktree `~/scratch/wt-adr12` (branch `adr12-nf-level0` from `origin/main` `5b0226a`;
`.lake/packages` symlinked and `.lake/build` copied from the shared checkout, rule 13). Scratch:
`~/scratch/adr12/`.

- `timeout 3000 lake build Risch.G0.Exists Risch.Monomial.Converse Risch.Certificate.Checker
  Risch.Rational.Transport`: exit 0 (3 min 19 s).
- `lake env lean ~/scratch/adr12/All.lean` (Appendix A followed by Appendix B): no errors; 4
  warnings `declaration uses 'sorry'` (K0–K3); every `#guard` passes. 8.8 s, 3.36 GB peak
  (`/usr/bin/time`).
- `python3 -I ~/scratch/adr12/mutate.py ~/scratch/wt-adr12`: the mutation table above (final run:
  all 12 caught).
- `lake env lean ~/scratch/adr12/lean/QF.lean` (from `/home/claude/risch`): `QuadraticAlgebra`
  checks. `#synth Field (QF 3)` and `#synth Field (QF (-1))` succeed under
  `Fact (¬ IsSquare d)`; `#eval` of `((1 + 2√3)⁻¹ · (1 + 2√3)).re` prints `1`; `decide +kernel`
  proves `(1 + 2√3)⁻¹ = −1/11 + 2/11·√3`; `#print axioms QuadraticAlgebra.instField`: `propext`,
  `Classical.choice`, `Quot.sound`. `#check`ed: `QuadraticAlgebra.instField`, `Rat.isSquare_iff`,
  `Int.isSquare_natCast_iff`, `irrational_sqrt_natCast_iff`, `Nat.Prime.irrational_sqrt`,
  `Algebra.IsAlgebraic.of_finite`; `#synth Module.Finite ℚ (QF 3)` gives
  `QuadraticAlgebra.instFinite`, and `inferInstance : Algebra.IsAlgebraic ℚ (QF 3)` succeeds.
- `~/venvs/risch/bin/python -I notes/research/adr12-conic-proto.py
  corpus/g0q_rubialg_results.json`: the corpus table (97 / 55; per-field counts as listed).
  Re-run after the final edits of the script's docstring, output identical to the first run
  (`diff`):

  ```
     55  no candidate K splits
     44  split over Q(sqrt(3)) via inf
     24  split over Q(sqrt(-1)) via inf
     12  split over Q(sqrt(5)) via inf
      7  split over Q(sqrt(11)) via pt
      6  split over Q(sqrt(-3)) via inf
      2  split over Q(sqrt(-2)) via pt
      1  split over Q(sqrt(7)) via inf
      1  split over Q(sqrt(2)) via pt
  ```

  followed by the 55 entries, one line each (`NO SPLIT: file line integrand [candidates tried]`).
- `grep` counts (approximate, regex-based): call sites unfolding `Lvl.up` 28, `Lvl.t` 9,
  `Lvl.gens` 9, `Lvl.x` 2, `Tower.IsLogTower` 5, `levelData` 0 outside `Level.lean`;
  `Tower.base` 1,428 uses (1 in a pattern), `Step.exp` 2, `Tower.snoc` and `Step.log` 0 (by name).
- `python3 scripts/check_failure_sites.py notes/decisions/0012-number-field-constants-m1.md
  --section "Pre-sign-off checklist" --draft ~/scratch/adr12/Draft.lean`:

  ```
  ok   row Part R changes the meaning of a `ℚ` statement: levelDataK_rat
  ok   row the stored integrand is not the source in `t`: rischG0K_sound
  ok   row the parametrization is wrong (`y` not a square root of `a`, `t` not the coordinate): rischG0K_sound
  ok   row `K` embedded differently in `t` and in `x` (a conjugate on one side): rischG0K_sound, exists_origRealizationK
  ok   row a log coefficient in `K` that is not a constant of `L`: deriv_eq_zero_of_isAlgebraic
  ok   row a wrong integral certificate (e.g. the conjugate coefficient): rischG0K_sound, checkIntegral_sound
  ok   row the transformed integrand chosen instead of computed (rule 9c): rischG0K_sound
  ok   row the `n = 0` forgery: rischG0K_sound
  ok   row the answer depends on the embedding (the user's sign of `√d`): rischG0K_sound, deriv_eq_zero_of_isAlgebraic
  ok   row realizations do not exist (vacuous answers): exists_origRealizationK
  ok   row a refusal hides an answerable input without saying why: rischG0K_refused_iff
  failure-site check passed (11 rows, draft /home/claude/scratch/adr12/Draft.lean)
  exit=0
  ```
- Negative control (rule 9): the same with `deriv_eq_zero_of_isAlgebraic` renamed in a copy of the
  ADR (`~/scratch/adr12/AdrMut.md`) to `deriv_eq_zero_bogus` (its `ok` rows omitted):

  ```
  FAIL row a log coefficient in `K` that is not a constant of `L`: names no theorem/lemma of the draft; undeclared: deriv_eq_zero_bogus
  FAIL row the answer depends on the embedding (the user's sign of `√d`): undeclared: deriv_eq_zero_bogus
  exit=1
  ```

## Appendix A: the Lean draft (`~/scratch/adr12/v3/Draft.lean`, verbatim)

```lean
import Risch.G0.Exists
import Risch.Monomial.Converse
import Risch.Certificate.Checker
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# ADR 0012 draft: the parametric tower type and level 0 over a constant field `K`

Part R: the parametric core (S10/S11 of ADR 0005, generalized). In the library these replace the
definitions of `Risch/Tower/Level.lean`, with `Lvl := LvlK ℚ`, `Step := StepK ℚ`,
`Tower := TowerK ℚ`; here they live in `Risch.Draft12` next to the current ones, so that the
bridge `levelDataK_rat` can be stated and checked against them.

Part Q: quadratic constant fields `QF d = QuadraticAlgebra ℚ d 0`.

Part G: G0 at level 0 over `K` (no tower steps): the input, the witnesses, the checkers, the run,
the realizations and the meaning (definitions E1–E9), and the statements K0–K3.
`sorry` marks the statements to prove (stages S2–S3).
-/

universe u

namespace Risch.Draft12

open Risch Risch.G0
open scoped Differential

/-! ## Part R: the parametric core -/

/-- **E1 (generalizes S11's `levelData`).** Level `0` is `K(x)`; level `n+1` is reduced fractions
over level `n`. At `K = ℚ` the body is the current `levelData`'s, verbatim. -/
def levelDataK (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → LevelData
  | 0 => ⟨Frac K⟩
  | n + 1 =>
    letI := (levelDataK K n).field
    letI := (levelDataK K n).deq
    letI := (levelDataK K n).charZero
    ⟨Frac (levelDataK K n).carrier⟩

/-- **E1.** The executable field at level `n` over the constants `K`. -/
abbrev LvlK (K : Type) [Field K] [DecidableEq K] [CharZero K] (n : ℕ) : Type :=
  (levelDataK K n).carrier

section
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
instance (n : ℕ) : Field (LvlK K n) := (levelDataK K n).field
instance (n : ℕ) : DecidableEq (LvlK K n) := (levelDataK K n).deq
instance (n : ℕ) : CharZero (LvlK K n) := (levelDataK K n).charZero
end

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The inclusion of level `n` into level `n+1`. -/
def LvlK.up {n : ℕ} : LvlK K n →+* LvlK K (n + 1) := Frac.C

/-- `x` at every level. -/
def LvlK.x : (n : ℕ) → LvlK K n
  | 0 => Frac.X
  | n + 1 => LvlK.up (LvlK.x n)

/-- The newest generator at level `n+1`. -/
def LvlK.t (n : ℕ) : LvlK K (n + 1) := Frac.X

/-- The constants `K` inside level `0`. -/
def LvlK.const : K →+* LvlK K 0 := Frac.C

/-- **E2 (generalizes S10's `Step`).** -/
inductive StepK (K : Type) [Field K] [DecidableEq K] [CharZero K] (n : ℕ) where
  | log (u : LvlK K n) (hu : u ≠ 0)
  | exp (b : LvlK K n)

/-- **E2 (generalizes S10's `Tower`).** -/
inductive TowerK (K : Type) [Field K] [DecidableEq K] [CharZero K] : ℕ → Type where
  | base : TowerK K 0
  | snoc {n : ℕ} (T : TowerK K n) (s : StepK K n) : TowerK K (n + 1)

/-- **E3 (generalizes S11's `Tower.D`).** `x′ = 1` and `c′ = 0` for `c ∈ K`; the steps as in S11.
At `K = ℚ` the body is the current `Tower.D`'s, with `Differential ℚ` replaced by
`Differential K`. -/
def TowerK.D : {n : ℕ} → TowerK K n → Derivation ℤ (LvlK K n) (LvlK K n)
  | 0, .base =>
    letI : Differential K := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C 1)
  | _, .snoc T (.log u _) =>
    letI : Differential (LvlK K _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))
  | _, .snoc T (.exp b) =>
    letI : Differential (LvlK K _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)

/-- One level up: reduced fractions over a level (the successor case of both recursions). -/
def levelSucc (A : LevelData) : LevelData :=
  letI := A.field
  letI := A.deq
  letI := A.charZero
  ⟨Frac A.carrier⟩

/-- **R1 (the bridge).** At `K = ℚ` the levels are the current ones: the same `LevelData`,
instances included, at every `n`. -/
theorem levelDataK_rat : ∀ n, levelDataK ℚ n = Risch.levelData n
  | 0 => rfl
  | n + 1 => by
    show levelSucc (levelDataK ℚ n) = levelSucc (Risch.levelData n)
    rw [levelDataK_rat n]

/-- **R1′.** For each fixed `n` the types agree definitionally (checked for `n ≤ 3`). -/
example : LvlK ℚ 0 = Lvl 0 := rfl
example : LvlK ℚ 1 = Lvl 1 := rfl
example : LvlK ℚ 2 = Lvl 2 := rfl
example : LvlK ℚ 3 = Lvl 3 := rfl

/-! ## Part Q: quadratic constant fields -/

/-- **E4.** `ℚ(√d)` as `ℚ[ω]/(ω² − d)`: Mathlib's computable `QuadraticAlgebra`, a field under
`Fact (¬ IsSquare d)` (`QuadraticAlgebra.instField`). -/
abbrev QF (d : ℚ) : Type := QuadraticAlgebra ℚ d 0

/-- `√d` itself. -/
def QF.ω (d : ℚ) : QF d := ⟨0, 1⟩

/-- **K0 (constants).** In a differential field of characteristic `0`, an element algebraic over
`ℚ` is a constant. So every realization sends `K` into its constants: no embedding `σ` needs to be
stated (ADR 0012, question 5). *To prove (S2): clear denominators so the minimal polynomial is
`p ∈ ℤ[X]`, irreducible over `ℚ`; differentiating `p(a) = 0` with the `ℤ`-derivation gives
`p′(a)·a′ = 0` (`Differential.deriv_aeval_eq` needs a `DifferentialAlgebra`, so either supply the
trivial one over `ℤ` or expand `aeval` as a finite sum and use `Derivation.leibniz_pow`), and
`p′(a) ≠ 0` (separability in characteristic 0). Review L-2: `Derivation.map_aeval` is for an
`R`-derivation and `P : R[X]`, so it does not apply directly.* -/
theorem deriv_eq_zero_of_isAlgebraic {L : Type u} [Field L] [CharZero L] [Differential L]
    {a : L} (ha : IsAlgebraic ℚ a) : a′ = 0 := by
  sorry

/-! ## Part G: G0 at level 0 over `K` -/

/-- `K(x) → K(t)`, `x ↦ z` (as `G0.subst`, with `K` in place of `ℚ`). -/
def substK (z g : LvlK K 0) : LvlK K 0 :=
  (show Frac K from g).1.num.eval₂ (Frac.C : K →+* Frac K) z /
    (show Frac K from g).1.den.eval₂ (Frac.C : K →+* Frac K) z

/-- `max(deg num, deg den)` (= `[K(t) : K(X)]`). -/
def degXK (X : LvlK K 0) : ℕ :=
  max (show Frac K from X).1.num.natDegree (show Frac K from X).1.den.natDegree

/-- `Σ cᵢ(X)·Yⁱ`. -/
def evalCoordK (coord : List (LvlK K 0)) (X Y : LvlK K 0) : LvlK K 0 :=
  (coord.zipIdx.map fun p => substK X p.1 * Y ^ p.2).sum

/-- `ℚ(x) → K(x)`: a rational function of `x` with its coefficients read in `K`. -/
def ofQ (g : Lvl 0) : LvlK K 0 :=
  (show Frac ℚ from g).1.num.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K)) (LvlK.x 0) /
    (show Frac ℚ from g).1.den.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K)) (LvlK.x 0)

/-- **E5.** The problem at level 0 over `K`: the radical `yⁿ = a` with a **rational** radicand
`a ∈ ℚ(x)` (review M-2: the user's problem, the same under every embedding of `K`), the source
(ADR 0009's `Source`, rational constants; it must have no steps), the coordinate
`t = Σ coord[i]·yⁱ` over `K`, and the stored integrand `f ∈ K(t)`. Problem data, written by the
untrusted front end. -/
structure G0KInput (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  a : Lvl 0
  coord : List (LvlK K 0)
  src : Source
  f : LvlK K 0

/-- **E6.** The witnesses: the inverse parametrization `x = X(t)`, `y = Y(t)` over `K`, and,
optionally, an integral certificate for the transformed integrand (Phase 1's `IntegralCert`,
over `K`). -/
structure G0KWitness (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  X : LvlK K 0
  Y : LvlK K 0
  integral : Option (IntegralCert K)

/-- **E7.** The parametrization checker (ADR 0009's `checkParam`, over `K`). -/
def checkParamK (inp : G0KInput K) (w : G0KWitness K) : Bool :=
  decide (1 ≤ inp.n) &&
  decide (w.Y ^ inp.n = substK w.X (ofQ inp.a)) &&
  decide (evalCoordK inp.coord w.X w.Y = LvlK.x 0) &&
  decide (degXK w.X = inp.n)

/-- A source expression written in `t` (no generators at level 0: `gen` is `none`). -/
def toTK (w : G0KWitness K) : XYExpr → Option (LvlK K 0)
  | .x => some w.X
  | .y => some w.Y
  | .gen _ => none
  | .rat q => some (q : LvlK K 0)
  | .add a b => do pure ((← toTK w a) + (← toTK w b))
  | .neg a => do pure (-(← toTK w a))
  | .mul a b => do pure ((← toTK w a) * (← toTK w b))
  | .inv a => do
      let v ← toTK w a
      if v = 0 then none else pure v⁻¹
  | .pow a k => do pure ((← toTK w a) ^ k)

/-- **E7.** The source checker: no steps, and the source integrand written in `t` is the stored
`f`. -/
def checkSrcK (inp : G0KInput K) (w : G0KWitness K) : Bool :=
  inp.src.steps.isEmpty && decide (toTK w inp.src.f = some inp.f)

/-- The transformed integrand `g = f · X′(t)`, **computed by the run** from the problem and the
witness `X` (rule 9c). -/
def gOfK (inp : G0KInput K) (w : G0KWitness K) : LvlK K 0 :=
  inp.f * (TowerK.base : TowerK K 0).D w.X

/-- **E8.** Why the run refused. Refusals claim nothing. -/
inductive RefuseK where
  | noCertificate
  | certificateRejected
  | sourceMismatch
  /-- The producer found no integral certificate over `K` (e.g. a residue outside `K`). -/
  | noIntegral
  /-- The producer's integral certificate failed `checkIntegral` (a producer bug). -/
  | integralRejected
  deriving DecidableEq, Repr

/-- **E8.** The answer. At level 0 every rational function has an elementary integral over an
algebraically closed `C`, so there is no `notElementary`. -/
inductive G0KResult (inp : G0KInput K) where
  | integral (w : G0KWitness K) (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true)
      (ic : IntegralCert K) (hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true)
  | refused (why : RefuseK)

/-- **E8.** The run, for any untrusted producer. -/
def rischG0K (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) : G0KResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some w =>
    if hc : checkParamK inp w = true then
      if hs : checkSrcK inp w = true then
        match w.integral with
        | none => .refused .noIntegral
        | some ic =>
          if hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true then
            .integral w hc hs ic hi
          else .refused .integralRejected
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **E9.** A realization of the problem in `L` over the constants `C`, stated in `x` and `y`
(ADR 0009's `OrigRealization` at `m = 0`, plus `agree`: the problem's `K` is embedded the same way
in `t` and in `x`). -/
structure OrigRealizationK (inp : G0KInput K) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : LvlK K 0 →+* L
  ev : LvlK K 0 →+* L
  y : L
  x_deriv : (ev (LvlK.x 0))′ = 1
  rad : y ^ inp.n = ev (ofQ inp.a)
  coord : ρ (LvlK.x 0) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  agree : ∀ c : K, ρ (LvlK.const c) = ev (LvlK.const c)
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- A source expression's value: `x`, `y`; no generators. -/
def OrigRealizationK.srcVal {inp : G0KInput K} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (R : OrigRealizationK inp C L) (e : XYExpr) : L :=
  e.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)

/-- Does a source expression name a generator? (At height 0 there are none.) -/
def _root_.Risch.G0.XYExpr.hasGen : XYExpr → Bool
  | .gen _ => true
  | .x | .y | .rat _ => false
  | .add a b | .mul a b => a.hasGen || b.hasGen
  | .neg a | .inv a | .pow a _ => a.hasGen

/-- A certificate's rational function of `t`, as an element of `K(t)`. -/
def ofRatFnK (v : RatFn K) : LvlK K 0 := Frac.mk v

/-- A certificate's polynomial of `t`, as an element of `K(t)`. -/
def ofPolyK (p : Poly K) : LvlK K 0 := Frac.ofP p

/-- **E9 (v2, review H-1).** What an answer means: **the certificate's identity**, read through the
realization: the source integrand, in `x` and `y`, equals `(ρ v)′ + Σ ρ(cᵢ)·(ρ Gᵢ)′/(ρ Gᵢ)`,
where `v`, `cᵢ`, `Gᵢ` are the certificate's (functions of `t`, mapped by `ρ`) and `′` is `L`'s
derivation (so `d/dx`). Not merely "has an elementary integral", which at height 0 holds for
every element (v1's vacuity). The first two conjuncts say the source is a height-0 problem (no
steps, no generator), so that a run accepting a source with generators (read as `0` by `srcVal`)
makes K1 false rather than vacuously true. -/
def G0KResult.Holds {inp : G0KInput K} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : OrigRealizationK inp C L) : G0KResult inp → Prop
  | .integral _ _ _ ic _ =>
      inp.src.steps = [] ∧ inp.src.f.hasGen = false ∧
      R.srcVal inp.src.f = (R.ρ (ofRatFnK ic.v))′ +
        (ic.logs.map fun cG =>
          R.ρ (LvlK.const cG.1) * Differential.logDeriv (R.ρ (ofPolyK cG.2))).sum
  | .refused _ => True

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **K1 (soundness), for every producer** (v2: the certificate's identity in `L`). *Plan (S3):
`checkParamK` and the realization give `ρ(X) = ev x`, `ρ(Y) = y` (the transport `ψ` of review
answer 2, using `agree`), hence `srcVal f = ρ(f)` (`checkSrcK`) and `ρ(t)′ = 1/ρ(X′)`; the chain
rule `(ρ h)′ = ρ(dh/dt)·ρ(t)′` on `K(t)` (K0 for the constants); `checkIntegral_sound` gives
`g = v_t + Σ cᵢ Gᵢ_t/Gᵢ` in `K(t)`; apply `ρ` and multiply by `ρ(t)′`.* -/
theorem rischG0K_sound [Algebra.IsAlgebraic ℚ K] (prod : G0KInput K → Option (G0KWitness K))
    (inp : G0KInput K) (R : OrigRealizationK inp C L) : (rischG0K prod inp).Holds R := by
  sorry

/-- **K1′ (corollary).** An `integral` answer gives an elementary integral of the source
integrand (K1, K0 for `ρ(cᵢ)′ = 0`, and `hasElementaryIntegral_of_liouville`). -/
theorem rischG0K_hasElementaryIntegral [Algebra.IsAlgebraic ℚ K] [CharZero L]
    (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) (R : OrigRealizationK inp C L)
    {w : G0KWitness K} {hc : checkParamK inp w = true} {hs : checkSrcK inp w = true}
    {ic : IntegralCert K} {hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true}
    (h : rischG0K prod inp = .integral w hc hs ic hi) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  sorry

/-- **K2 (non-vacuity), for every embedding** (v2, review L-1). With the parametrization
checked, every embedding `σ : K →+* C` into an algebraically closed `C` of characteristic `0` is
the embedding of some realization: so K1 holds for both signs of `√d`, each a realization of the
same (rational) problem. *Plan (S3): `L = C(s)` with `s′ = 1/σ(X)′(s)`, `ρ` = `σ` on
coefficients with `t ↦ s`, `ev` = `σ` with `x ↦ σX(s)`, `y = σY(s)`.* -/
theorem exists_origRealizationK [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (σ : K →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (R : OrigRealizationK inp C L), ∀ c : K, R.ρ (LvlK.const c) = algebraMap C L (σ c) := by
  sorry

/-- **K3 (refusals, exactly).** -/
theorem rischG0K_refused_iff (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) :
    (rischG0K prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0K prod inp = .refused .certificateRejected ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = false) ∧
    (rischG0K prod inp = .refused .sourceMismatch ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = false) ∧
    (rischG0K prod inp = .refused .noIntegral ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = none) ∧
    (rischG0K prod inp = .refused .integralRejected ↔
      ∃ w ic, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = some ic ∧ checkIntegral (show Frac K from gOfK inp w).1 ic = false) := by
  sorry

end Risch.Draft12
```

## Appendix B: the tests (`~/scratch/adr12/v3/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! ## Appendix B: tests (appended to the draft for compilation; `Tests.lean`) -/

namespace Risch.Draft12.Tests
open Risch Risch.G0 Risch.Draft12 CompPoly

instance : Fact (¬ IsSquare (3 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (2 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (35 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩

/-- `x` in `ℚ(x)`: radicands are rational (v2, review M-2). -/
def xq : Lvl 0 := Lvl.x 0

/-- `d = 4` is a square: no `Field (QF 4)` instance can be built (its `Fact` is false). -/
example : IsSquare (4 : ℚ) := ⟨2, by norm_num⟩

def tag {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : G0KInput K} :
    G0KResult i → String
  | .integral .. => "integral"
  | .refused .noCertificate => "refused noCertificate"
  | .refused .certificateRejected => "refused certificateRejected"
  | .refused .sourceMismatch => "refused sourceMismatch"
  | .refused .noIntegral => "refused noIntegral"
  | .refused .integralRejected => "refused integralRejected"

/-! ### Part R: the parametric core -/

-- At `K = ℚ`, `TowerK.D` agrees with v1's `Tower.D` on generators and sample elements.
def x0 : LvlK ℚ 0 := LvlK.x 0
def Tq1 : TowerK ℚ 1 := TowerK.base.snoc (.log x0 (by decide))
def T1 : Tower 1 := Tower.base.snoc (.log (Lvl.x 0) (by decide))
#guard ((Tq1.D (LvlK.t 0) : LvlK ℚ 1) : Lvl 1) == T1.D (Lvl.t 0)
#guard ((Tq1.D (LvlK.t 0 * LvlK.x 1 + 3) : LvlK ℚ 1) : Lvl 1) == T1.D (Lvl.t 0 * Lvl.x 1 + 3)
def Tq2 : TowerK ℚ 2 := Tq1.snoc (.exp (LvlK.t 0 * LvlK.x 1))
def T2 : Tower 2 := T1.snoc (.exp (Lvl.t 0 * Lvl.x 1))
#guard ((Tq2.D (LvlK.t 1) : LvlK ℚ 2) : Lvl 2) == T2.D (Lvl.t 1)
#guard ((Tq2.D (LvlK.t 1 / (LvlK.x 2 + 1)) : LvlK ℚ 2) : Lvl 2) == T2.D (Lvl.t 1 / (Lvl.x 2 + 1))

-- Sanity over `K = ℚ(i)` (not the zero derivation; constants of `K` are constants).
abbrev Ki := QF (-1)
def ii : Ki := QF.ω (-1)
#guard ii * ii == -1
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0) == 1
#guard (TowerK.base : TowerK Ki 0).D (LvlK.const ii) == 0
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0 * LvlK.const ii) == LvlK.const ii
#guard (TowerK.base : TowerK Ki 0).D (LvlK.x 0) != 0
-- `θ = e^{ix}`: `θ′ = i·θ` (the shape M2 needs).
def Tθ : TowerK Ki 1 := TowerK.base.snoc (.exp (LvlK.const ii * LvlK.x 0))
#guard Tθ.D (LvlK.t 0) == LvlK.up (LvlK.const ii) * LvlK.t 0

/-! ### Part G: path tests (hand-written witnesses: stand-ins for the producer) -/

/-- A producer that always returns `w`. -/
def P {K : Type} [Field K] [DecidableEq K] [CharZero K] (w : G0KWitness K) :
    G0KInput K → Option (G0KWitness K) := fun _ => some w

-- (1) `∫ dx/√(3x² + 2)` over `ℚ(√3)`: the point at infinity, `t = y − √3·x`.
section S3
abbrev K3 := QF 3
def r3 : K3 := QF.ω 3
def t : LvlK K3 0 := LvlK.x 0
def c3 (q : K3) : LvlK K3 0 := LvlK.const q
def X1 : LvlK K3 0 := (2 - t ^ 2) / (2 * c3 r3 * t)
def Y1 : LvlK K3 0 := (t ^ 2 + 2) / (2 * t)
def inp1 : G0KInput K3 :=
  { n := 2, a := 3 * xq ^ 2 + 2, coord := [-(c3 r3) * t, 1],
    src := { steps := [], f := .inv .y }, f := Y1⁻¹ }
def cert1 : IntegralCert K3 := { v := 0, logs := [(⟨0, -1/3⟩, CPolynomial.X)] }
def w1 : G0KWitness K3 := { X := X1, Y := Y1, integral := some cert1 }
#guard checkParamK inp1 w1
#guard checkSrcK inp1 w1
#guard gOfK inp1 w1 == c3 ⟨0, -1/3⟩ / t
#guard tag (rischG0K (P w1) inp1) == "integral"
end S3

-- (2) `∫ dx/(x·√(3x² + 2))`: its residues are `±1/√2`, outside `ℚ(√3)`.
section S2
abbrev K2 := QF 2
def r2 : K2 := QF.ω 2
def t2 : LvlK K2 0 := LvlK.x 0
def c2 (q : K2) : LvlK K2 0 := LvlK.const q
-- Over `ℚ(√2)`, the point `(0, √2)`: `t = (y − √2)/x`.
def X2 : LvlK K2 0 := -(2 * c2 r2 * t2) / (t2 ^ 2 - 3)
def Y2 : LvlK K2 0 := -(c2 r2 * (t2 ^ 2 + 3)) / (t2 ^ 2 - 3)
def inp2 : G0KInput K2 :=
  { n := 2, a := 3 * xq ^ 2 + 2, coord := [-(c2 r2) / t2, 1 / t2],
    src := { steps := [], f := .inv (.mul .x .y) }, f := (X2 * Y2)⁻¹ }
def cert2 : IntegralCert K2 := { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] }
def w2 : G0KWitness K2 := { X := X2, Y := Y2, integral := some cert2 }
#guard checkParamK inp2 w2
#guard checkSrcK inp2 w2
#guard tag (rischG0K (P w2) inp2) == "integral"
end S2

section S2b
-- The same integrand over `ℚ(√3)` (point at infinity): the producer finds no certificate…
def inp2b : G0KInput K3 := { inp1 with src := { steps := [], f := .inv (.mul .x .y) },
                                       f := (X1 * Y1)⁻¹ }
#guard tag (rischG0K (P { w1 with integral := none }) inp2b) == "refused noIntegral"
-- …and a forged one (`√3/2 · log t`, the `ℚ(√2)` answer's shape) is rejected.
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] } })
  inp2b) == "refused integralRejected"
end S2b

-- (3) `∫ dx/√(−4x² − 9)` over `ℚ(i)` (no real points): `t = y − 2i·x`.
section Si
def ti : LvlK Ki 0 := LvlK.x 0
def ci (q : Ki) : LvlK Ki 0 := LvlK.const q
def X3 : LvlK Ki 0 := (-9 - ti ^ 2) / (4 * ci ii * ti)
def Y3 : LvlK Ki 0 := (ti ^ 2 - 9) / (2 * ti)
def inp3 : G0KInput Ki :=
  { n := 2, a := -4 * xq ^ 2 - 9, coord := [-(2 * ci ii) * ti, 1],
    src := { steps := [], f := .inv .y }, f := Y3⁻¹ }
def w3 : G0KWitness Ki :=
  { X := X3, Y := Y3, integral := some { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] } }
#guard checkParamK inp3 w3
#guard tag (rischG0K (P w3) inp3) == "integral"
end Si

-- (4) `K = ℚ` (honest control: the generic run over `ℚ`): `∫ dx/√(x² + 1)`.
section SQ
def tq : LvlK ℚ 0 := LvlK.x 0
def inp4 : G0KInput ℚ :=
  { n := 2, a := xq ^ 2 + 1, coord := [-tq, 1], src := { steps := [], f := .inv .y },
    f := ((tq ^ 2 + 1) / (2 * tq))⁻¹ }
def w4 : G0KWitness ℚ :=
  { X := (1 - tq ^ 2) / (2 * tq), Y := (tq ^ 2 + 1) / (2 * tq),
    integral := some { v := 0, logs := [(-1, CPolynomial.X)] } }
#guard tag (rischG0K (P w4) inp4) == "integral"
end SQ

-- (5) A rational pole as the point (v2, review M-1): Rubi line 2064,
-- `∫ (5 − x)/((2x + 3)²·√(3x² + 2)) dx` over `ℚ(√35)`, the point `(−3/2, √35/2)` over the pole
-- (`r(−3/2) = 35/4`), `t = (y − √35/2)/(x + 3/2)`. v1's prototype refused it ("no candidate K").
-- Witness data from the reviewer's untrusted generator (`~/scratch/review-adr12/scripts/
-- cert2064.py`); checked here by the draft's own run.
section S35
abbrev K35 := QF 35
def r35 : K35 := QF.ω 35
def t35 : LvlK K35 0 := LvlK.x 0
def c35 (q : K35) : LvlK K35 0 := LvlK.const q
def X35 : LvlK K35 0 := (-3 * t35 ^ 2 - 2 * c35 r35 * t35 - 9) / (2 * t35 ^ 2 - 6)
def Y35 : LvlK K35 0 := (-(c35 r35) * t35 ^ 2 - 18 * t35 - 3 * c35 r35) / (2 * t35 ^ 2 - 6)
def src35 : XYExpr := .mul (.add (.rat 5) (.neg .x)) (.inv (.mul (.pow (.add (.mul (.rat 2) .x) (.rat 3)) 2) .y))
def inp35 : G0KInput K35 :=
  { n := 2, a := 3 * xq ^ 2 + 2,
    coord := [-(c35 ⟨0, 1/2⟩) / (t35 + 3/2), 1 / (t35 + 3/2)],
    src := { steps := [], f := src35 }, f := (5 - X35) / ((2 * X35 + 3) ^ 2 * Y35) }
/-- `v = (−455t² − 117√35·t − 312)/(4900t + 1260√35)`, `41√35/1225 · log(35√35·t + 315)`. -/
def v35 : LvlK K35 0 :=
  (-455 * t35 ^ 2 - 117 * c35 r35 * t35 - 312) / (4900 * t35 + 1260 * c35 r35)
def cert35 : IntegralCert K35 :=
  { v := (show Frac K35 from v35).1,
    logs := [(⟨0, 41/1225⟩, CPolynomial.C (⟨315, 0⟩ : K35) +
                             CPolynomial.C (⟨0, 35⟩ : K35) * CPolynomial.X)] }
def w35 : G0KWitness K35 := { X := X35, Y := Y35, integral := some cert35 }
#guard checkParamK inp35 w35
#guard checkSrcK inp35 w35
#guard tag (rischG0K (P w35) inp35) == "integral"
-- the conjugate log coefficient, and the certificate without its rational part: rejected
#guard tag (rischG0K (P { w35 with integral := some { cert35 with
  logs := [(⟨0, -41/1225⟩, CPolynomial.C (⟨315, 0⟩ : K35) +
                           CPolynomial.C (⟨0, 35⟩ : K35) * CPolynomial.X)] } }) inp35) ==
  "refused integralRejected"
#guard tag (rischG0K (P { w35 with integral := some { cert35 with v := 0 } }) inp35) ==
  "refused integralRejected"
end S35

/-! ### Degenerate rows (checklist item 2) -/
section Deg
#guard tag (rischG0K (fun _ => none) inp1) == "refused noCertificate"
-- `n = 0`
#guard tag (rischG0K (P w1) { inp1 with n := 0 }) == "refused certificateRejected"
-- **forgery (rule 9b):** `n = 0`, `a = 1`, a constant `X = 5`, `Y = t`, `coord = [0, 1]`, source
-- `y`, stored `t`. Every other clause holds (`Y⁰ = 1 = a(X)`, `0·1 + 1·Y = t`, `degX 5 = 0 = n`)
-- and `g = t·X′ = 0` has the empty certificate, so without `1 ≤ n` the run would answer
-- `integral` for an arbitrary `y` (kills mutant Q8).
#guard tag (rischG0K (P { X := 5, Y := t, integral := some { v := 0, logs := [] } })
  { n := 0, a := 1, coord := [0, 1], src := { steps := [], f := .y }, f := t }) ==
  "refused certificateRejected"
-- a constant `X`
#guard tag (rischG0K (P { w1 with X := 1 }) inp1) == "refused certificateRejected"
-- `Y` off by a factor 2 (`Y² ≠ a(X)`)
#guard tag (rischG0K (P { w1 with Y := 2 * Y1 }) inp1) == "refused certificateRejected"
-- `Y` with the wrong sign: `Y² = a(X)` holds, the coordinate does not
#guard tag (rischG0K (P { w1 with Y := -Y1 }) inp1) == "refused certificateRejected"
-- the conjugate embedding in the coordinate (`t = y + √3·x`)
#guard tag (rischG0K (P w1) { inp1 with coord := [c3 r3 * t, 1] }) ==
  "refused certificateRejected"
-- the coordinate holds but `Y² ≠ a(X)`: the parametrization of `3x² + 5`, not of `3x² + 2`
-- (kills mutant Q1)
#guard tag (rischG0K (P { w1 with X := (5 - t ^ 2) / (2 * c3 r3 * t), Y := (t ^ 2 + 5) / (2 * t) })
  inp1) == "refused certificateRejected"
-- a source with a step (M1 has none)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [⟨.log, .x⟩], f := .inv .y } }) ==
  "refused sourceMismatch"
-- a source naming a generator
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .gen 0 } }) ==
  "refused sourceMismatch"
-- a generator with the stored integrand `0` (kills mutant Q7: `gen` read as `0`)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .gen 0 }, f := 0 }) ==
  "refused sourceMismatch"
-- an inverse of zero in the source (`1/(y − y)`)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .inv (.add .y (.neg .y)) } }) ==
  "refused sourceMismatch"
-- a stored integrand that is not the source in `t`
#guard tag (rischG0K (P w1) { inp1 with f := Y1 }) == "refused sourceMismatch"
-- the zero integrand: `integral`, with the empty certificate
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [] } })
  { inp1 with src := { steps := [], f := .rat 0 }, f := 0 }) == "integral"
-- a certificate with `G = 0`
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, -1/3⟩, 0)] } }) inp1) ==
  "refused integralRejected"
-- the empty certificate for a nonzero integrand
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [] } }) inp1) ==
  "refused integralRejected"
-- the conjugate coefficient (`+√3/3`): wrong
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, 1/3⟩, CPolynomial.X)] } })
  inp1) == "refused integralRejected"
-- a radicand that is a square over `K` (`3x² = (√3·x)²`): the attempted witness `X = t` has
-- degree 1, and a degree-2 one cannot satisfy the coordinate
#guard tag (rischG0K (P { w1 with X := t, Y := c3 r3 * t })
  { inp1 with a := 3 * xq ^ 2, coord := [0, c3 ⟨0, 1/3⟩] }) == "refused certificateRejected"
-- **an irrational radicand (v2, review M-2):** unrepresentable, since `a : Lvl 0 = ℚ(x)`. Its v1
-- forgery (P1: `y² = x² + √3` with the source `1/y`) now needs `Y² = X² + 3` or a different `a`;
-- a witness for `x² + √3` is rejected against the nearest rational radicand `x² + 3`:
def wP1 : G0KWitness K3 :=
  { X := (c3 r3 - t ^ 2) / (2 * t), Y := (t ^ 2 + c3 r3) / (2 * t),
    integral := some { v := 0, logs := [(-1, CPolynomial.X)] } }
def inpP1 : G0KInput K3 :=
  { n := 2, a := xq ^ 2 + 3, coord := [-t, 1], src := { steps := [], f := .inv .y },
    f := ((t ^ 2 + c3 r3) / (2 * t))⁻¹ }
#guard tag (rischG0K (P wP1) inpP1) == "refused certificateRejected"
-- `ofQ` reads the coefficients in `K` (not the zero map, not `x ↦ 0`)
#guard (ofQ (3 * xq ^ 2 + 2) : LvlK K3 0) == 3 * t ^ 2 + 2
#guard (ofQ (xq⁻¹) : LvlK K3 0) == t⁻¹
end Deg

/-! ### Statement-level controls (v2, review H-1)

Each mutant of the run that v1's K1 could not see makes v2's K1 false: the run would answer
`integral` with a certificate whose identity fails in `K(t)`, hence (by `checkIntegral_complete`
and the injective, derivation-compatible `ρ`) in every realization. The guards check the `K(t)`
side; `ρ`'s part is K1's proof (S3). -/
section StmtControls
-- Q5 (skip `checkIntegral`): the conjugate coefficient's identity is false in `K(t)`.
#guard !checkIntegral (show Frac K3 from gOfK inp1 w1).1
  { v := 0, logs := [(⟨0, 1/3⟩, CPolynomial.X)] }
-- Q6 (no `X′` factor, `g := f`), the run Q6 accepts (re-review L-2): source `y`, stored
-- `f = Y1 = t/2 + 1/t`. `v = t²/4`, `log t` certifies `f`, so Q6 answers `integral` with it, but it
-- does not certify `g = Y1·X1′`, so v2's `Holds` is false.
def inpQ6 : G0KInput K3 := { inp1 with src := { steps := [], f := .y }, f := Y1 }
def vQ6 : LvlK K3 0 := t ^ 2 / 4
def certQ6 : IntegralCert K3 := { v := (show Frac K3 from vQ6).1, logs := [(1, CPolynomial.X)] }
#guard checkIntegral (show Frac K3 from inpQ6.f).1 certQ6 &&
  !checkIntegral (show Frac K3 from gOfK inpQ6 w1).1 certQ6
-- Its honest control: the certificate of `g = −(t² + 2)²/(4√3·t³)`,
-- `v = −√3(t⁴ − 4)/(24t²)`, `−(1/√3)·log t`, is accepted by the run; `certQ6` is rejected by it.
def vQ6g : LvlK K3 0 := c3 ⟨0, -1/24⟩ * (t ^ 4 - 4) / t ^ 2
def certQ6g : IntegralCert K3 :=
  { v := (show Frac K3 from vQ6g).1,
    logs := [(⟨0, -1/3⟩, CPolynomial.X)] }
#guard checkIntegral (show Frac K3 from gOfK inpQ6 w1).1 certQ6g
#guard tag (rischG0K (P { w1 with integral := some certQ6g }) inpQ6) == "integral"
#guard tag (rischG0K (P { w1 with integral := some certQ6 }) inpQ6) == "refused integralRejected"
-- Q9 (skip `checkSrcK`): stored `f = y` (not the source `1/y`); its certificate certifies `y·X′`,
-- and K1's identity would equate `1/y` with `∫ y`; the source in `t` is not the stored `f`:
#guard toTK w1 (.inv .y) != some Y1
-- X2 (`agree` deleted): with `√3 ↦ −√3` on the `ev` side only, `ρ(X) = −x`, so `ρ(t)′` changes
-- sign and the transported identity reads `g = −(v′ + Σ…)`: false in `K(t)` for `g ≠ 0`.
#guard !checkIntegral (show Frac K3 from -gOfK inp1 w1).1 cert1
-- Q4 / Q7 (no `steps = []`, `gen ↦ 0`): v2's `Holds` requires `steps = []` and no generator.
#guard (XYExpr.gen 0).hasGen && !(XYExpr.inv .y).hasGen && !src35.hasGen
end StmtControls

end Risch.Draft12.Tests
```

## Appendix C: S1's bridge test (`Test/LvlKBridge.lean` on branch `adr12-trial-refactor`, verbatim; compiles against the trial refactor's `Level.lean`, not against `main`)

```lean
import Risch.Structure.Check
import Risch.Run.Question
import Risch.Tower.ModelOver

/-!
# ADR 0012 Part R: the meaning bridge (trial, M-3)

Verbatim copies of the pre-S1 definitions under `Risch.Old`, and proofs that the generic
definitions at `K = ℚ` agree with them:

* levels: `Old.levelData` (today's body) and `levelDataK ℚ n = Old.levelData n` for every `n`;
* towers: `Old.Step`, `Old.Tower`, `Old.Tower.D` (today's bodies, over `Lvl`), a transport
  `Old.Tower.toNew : Old.Tower n → Tower n`, and for **every** tower
  `(toNew T).D = Old.Tower.D T`;
* ADR 0006's D1 bodies (`theta`, `rad`, `w`), `IsLogTower`, `IsLogBelowExp` and `prefix`: the
  same, through the transport;
* P11b's model derivation `MD` (adopted from the re-review), through the transport;
* `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens`: equal for every `n`.

The copies are over today's `Lvl` (the new one, `LvlK ℚ`), not over `Old.levelData`'s carrier:
"today's object" is the composition of `levelDataK_eq` (the levels) with the transport (the
towers), which is argued in ADR 0012 Part R, not proved. Every other `Tower`-recursive definition
(the run: `runUW`, `drvs`, `logDeriv3`, `checkTower`, …) is covered by Part R's structural
argument, not by this file.
-/

namespace Risch.Old

open Risch
open scoped Differential

/-- Today's `levelData`, verbatim. -/
def levelData : ℕ → LevelData
  | 0 => ⟨Frac ℚ⟩
  | n + 1 =>
    letI := (levelData n).field
    letI := (levelData n).deq
    letI := (levelData n).charZero
    ⟨Frac (levelData n).carrier⟩

theorem levelDataK_eq : ∀ n, levelDataK ℚ n = Old.levelData n
  | 0 => rfl
  | n + 1 => by
    have h := levelDataK_eq n
    show (letI := (levelDataK ℚ n).field; letI := (levelDataK ℚ n).deq
          letI := (levelDataK ℚ n).charZero; (⟨Frac (levelDataK ℚ n).carrier⟩ : LevelData)) = _
    rw [h]; rfl

example : levelDataK ℚ 3 = Old.levelData 3 := rfl

/-- Today's `Step`, verbatim (over today's `Lvl`, which R1 relates to `Old.levelData`). -/
inductive Step (n : ℕ) where
  | log (u : Lvl n) (hu : u ≠ 0)
  | exp (b : Lvl n)

/-- Today's `Tower`, verbatim. -/
inductive Tower : ℕ → Type where
  | base : Tower 0
  | snoc {n : ℕ} (T : Tower n) (s : Step n) : Tower (n + 1)

/-- Today's `Tower.D`, verbatim. -/
def Tower.D : {n : ℕ} → Tower n → Derivation ℤ (Lvl n) (Lvl n)
  | 0, .base =>
    letI : Differential ℚ := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C 1)
  | _, .snoc T (.log u _) =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))
  | _, .snoc T (.exp b) =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)

/-- Today's `Tower.IsLogTower`, verbatim. -/
def Tower.IsLogTower : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc _ (.exp _) => False

/-- ADR 0006 D1, verbatim. -/
def Tower.theta : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up b) fun i => Lvl.up (T.theta i)

/-- ADR 0006 D1, verbatim. -/
def Tower.rad : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up u) fun i => Lvl.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.rad i)

/-- ADR 0006 D1, verbatim. -/
def Tower.w : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up (T.D u / u)) fun i => Lvl.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up (T.D b)) fun i => Lvl.up (T.w i)

/-- `Run/Question.lean`'s `IsLogBelowExp`, verbatim. -/
def Tower.IsLogBelowExp : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc T (.exp _) => T.IsLogBelowExp

/-- `Run/Question.lean`'s `prefix`, verbatim. -/
def Tower.prefix : {n : ℕ} → Tower n → (j : ℕ) → j ≤ n → Tower j
  | 0, .base, j, h => (Nat.le_zero.mp h) ▸ .base
  | n + 1, .snoc T s, j, h => if hj : j = n + 1 then hj ▸ .snoc T s else T.prefix j (by omega)

/-! ## The transport -/

def Step.toNew {n : ℕ} : Step n → Risch.Step n
  | .log u hu => .log u hu
  | .exp b => .exp b

def Tower.toNew : {n : ℕ} → Tower n → Risch.Tower n
  | 0, .base => .base
  | _, .snoc T s => .snoc T.toNew s.toNew

theorem Tower.toNew_injective {n : ℕ} : Function.Injective (Tower.toNew (n := n)) := by
  intro T₁ T₂ h
  induction T₁ with
  | base => cases T₂; rfl
  | snoc T₁ s₁ ih =>
    cases T₂ with
    | snoc T₂ s₂ =>
      simp only [Tower.toNew, Risch.Tower.snoc] at h
      injection h with _ hT hs
      have := ih hT; subst this
      cases s₁ <;> cases s₂ <;> simp_all [Step.toNew, Risch.Step.log, Risch.Step.exp]

def Tower.ofNew : {n : ℕ} → Risch.Tower n → Tower n
  | 0, .base => .base
  | _, .snoc T (.log u hu) => .snoc (Tower.ofNew T) (.log u hu)
  | _, .snoc T (.exp b) => .snoc (Tower.ofNew T) (.exp b)

theorem Tower.toNew_ofNew : ∀ {n : ℕ} (T : Risch.Tower n), (Tower.ofNew T).toNew = T
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    simp only [Tower.ofNew, Tower.toNew, Step.toNew, Tower.toNew_ofNew T]
  | _, .snoc T (.exp b) => by
    simp only [Tower.ofNew, Tower.toNew, Step.toNew, Tower.toNew_ofNew T]

/-- **Every new tower is a transported old one** (so the statements below cover every tower). -/
theorem Tower.toNew_surjective {n : ℕ} : Function.Surjective (Tower.toNew (n := n)) :=
  fun T => ⟨Tower.ofNew T, Tower.toNew_ofNew T⟩

/-! ## The bridge, for every tower -/

theorem Tower.D_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.D = T.D
  | 0, .base => rfl
  | n + 1, .snoc T (.log u hu) => by
    have ih : T.toNew.D = T.D := Tower.D_toNew T
    have key : ∀ D₁ D₂ : Derivation ℤ (Lvl n) (Lvl n), D₁ = D₂ →
        (letI : Differential (Lvl n) := ⟨D₁⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₁ u / u))) =
        (letI : Differential (Lvl n) := ⟨D₂⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₂ u / u))) := by
      rintro _ _ rfl; rfl
    exact key _ _ ih
  | n + 1, .snoc T (.exp b) => by
    have ih : T.toNew.D = T.D := Tower.D_toNew T
    have key : ∀ D₁ D₂ : Derivation ℤ (Lvl n) (Lvl n), D₁ = D₂ →
        (letI : Differential (Lvl n) := ⟨D₁⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₁ b) * CompPoly.CPolynomial.X)) =
        (letI : Differential (Lvl n) := ⟨D₂⟩
         Frac.derivation (CompPoly.CPolynomial.C (D₂ b) * CompPoly.CPolynomial.X)) := by
      rintro _ _ rfl; rfl
    exact key _ _ ih

theorem Tower.theta_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.theta = T.theta
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.theta_toNew T
    show Risch.Tower.theta (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.theta, Tower.theta, ih]
  | _, .snoc T (.exp b) => by
    have ih := Tower.theta_toNew T
    show Risch.Tower.theta (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.theta, Tower.theta, ih]

theorem Tower.rad_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.rad = T.rad
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.rad_toNew T
    show Risch.Tower.rad (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.rad, Tower.rad, ih]
  | _, .snoc T (.exp b) => by
    have ih := Tower.rad_toNew T
    show Risch.Tower.rad (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.rad, Tower.rad, ih]

theorem Tower.w_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.w = T.w
  | 0, .base => rfl
  | _, .snoc T (.log u hu) => by
    have ih := Tower.w_toNew T
    have hD := Tower.D_toNew T
    show Risch.Tower.w (Risch.Tower.snoc T.toNew (.log u hu)) = _
    simp only [Risch.Tower.w, Tower.w, ih, hD]
  | _, .snoc T (.exp b) => by
    have ih := Tower.w_toNew T
    have hD := Tower.D_toNew T
    show Risch.Tower.w (Risch.Tower.snoc T.toNew (.exp b)) = _
    simp only [Risch.Tower.w, Tower.w, ih, hD]

theorem Tower.isLogTower_toNew : ∀ {n : ℕ} (T : Tower n), T.toNew.IsLogTower ↔ T.IsLogTower
  | 0, .base => Iff.rfl
  | _, .snoc T (.log u hu) => Tower.isLogTower_toNew T
  | _, .snoc T (.exp b) => Iff.rfl

theorem Tower.isLogBelowExp_toNew : ∀ {n : ℕ} (T : Tower n),
    T.toNew.IsLogBelowExp ↔ T.IsLogBelowExp
  | 0, .base => Iff.rfl
  | _, .snoc T (.log u hu) => Tower.isLogTower_toNew T
  | _, .snoc T (.exp b) => Tower.isLogBelowExp_toNew T

theorem Tower.prefix_toNew : ∀ {n : ℕ} (T : Tower n) (j : ℕ) (h : j ≤ n),
    T.toNew.prefix j h = (T.prefix j h).toNew
  | 0, .base, j, h => by
    obtain rfl := Nat.le_zero.mp h; rfl
  | n + 1, .snoc T s, j, h => by
    by_cases hj : j = n + 1
    · subst hj; simp [Risch.Tower.prefix, Tower.prefix, Tower.toNew]
    · simp only [Tower.toNew, Risch.Tower.prefix, Tower.prefix, hj, dite_false]
      exact Tower.prefix_toNew T j _

/-! ## Negative controls: the bridge distinguishes towers -/

private def u1 : Lvl 0 := Lvl.x 0
private theorem u1_ne : u1 ≠ 0 := Lvl.x_ne_zero 0

/-- The log tower's `D` is not the exp tower's on `t` (so `D_toNew` is not about a constant). -/
example : (Tower.snoc .base (.log u1 u1_ne)).toNew.D (Lvl.t 0) ≠
    (Tower.snoc .base (.exp u1)).toNew.D (Lvl.t 0) := by
  rw [Tower.D_toNew, Tower.D_toNew]
  simp only [Tower.D]
  decide +kernel

/-! ## `MD`, P11b's model derivation (re-review M-1)

Adopted from the re-review's `probe/BridgeMD.lean` (independent reviewer, 2026-11-10), unchanged
except for this heading. -/

section MDbridge
variable (F : Type) [Field F] [CharZero F]

/-- `ModelOver.lean`'s `MD`, verbatim (over today's `MO`, `emb`). -/
noncomputable def Tower.MD : {n : ℕ} → Tower n → Derivation ℤ (MO F n) (MO F n)
  | 0, .base =>
    letI : Differential F := ⟨0⟩
    monomialDerivation (1 : RatFunc F)
  | n + 1, .snoc T (.log u _) =>
    letI : Differential (MO F n) := ⟨Tower.MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D u / u)))
  | n + 1, .snoc T (.exp b) =>
    letI : Differential (MO F n) := ⟨Tower.MD T⟩
    monomialDerivation (RatFunc.C (emb F n (T.D b)) * RatFunc.X)

theorem Tower.MD_toNew : ∀ {n : ℕ} (T : Tower n), Risch.MD F T.toNew = Tower.MD F T
  | 0, .base => rfl
  | n + 1, .snoc T (.log u hu) => by
    have ih := Tower.MD_toNew T
    have hD := Tower.D_toNew T
    have key : ∀ (D₁ D₂ : Derivation ℤ (MO F n) (MO F n)) (E₁ E₂ : Derivation ℤ (Lvl n) (Lvl n)),
        D₁ = D₂ → E₁ = E₂ →
        (letI : Differential (MO F n) := ⟨D₁⟩
         monomialDerivation (RatFunc.C (emb F n (E₁ u / u)))) =
        (letI : Differential (MO F n) := ⟨D₂⟩
         monomialDerivation (RatFunc.C (emb F n (E₂ u / u)))) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact key _ _ _ _ ih hD
  | n + 1, .snoc T (.exp b) => by
    have ih := Tower.MD_toNew T
    have hD := Tower.D_toNew T
    have key : ∀ (D₁ D₂ : Derivation ℤ (MO F n) (MO F n)) (E₁ E₂ : Derivation ℤ (Lvl n) (Lvl n)),
        D₁ = D₂ → E₁ = E₂ →
        (letI : Differential (MO F n) := ⟨D₁⟩
         monomialDerivation (RatFunc.C (emb F n (E₁ b)) * RatFunc.X)) =
        (letI : Differential (MO F n) := ⟨D₂⟩
         monomialDerivation (RatFunc.C (emb F n (E₂ b)) * RatFunc.X)) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact key _ _ _ _ ih hD
end MDbridge

/-! ## `Lvl`'s helpers (re-review M-1)

Today's bodies, verbatim, after the negative controls above so that the earlier copies keep
referring to `Risch.Lvl.*` exactly as before. -/

/-- Today's `Lvl.up`, verbatim. -/
def Lvl.up {n : ℕ} : Lvl n →+* Lvl (n + 1) := Frac.C

/-- Today's `Lvl.x`, verbatim. -/
def Lvl.x : (n : ℕ) → Lvl n
  | 0 => Frac.X
  | n + 1 => Lvl.up (Lvl.x n)

/-- Today's `Lvl.t`, verbatim. -/
def Lvl.t (n : ℕ) : Lvl (n + 1) := Frac.X

/-- Today's `Lvl.gens`, verbatim. -/
def Lvl.gens : (n : ℕ) → Fin (n + 1) → Lvl n
  | 0 => fun _ => Lvl.x 0
  | n + 1 => Fin.lastCases (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))

theorem Lvl.up_eq {n : ℕ} : (Risch.Lvl.up : Risch.Lvl n →+* Risch.Lvl (n + 1)) = Lvl.up := rfl

theorem Lvl.t_eq (n : ℕ) : Risch.Lvl.t n = Lvl.t n := rfl

theorem Lvl.x_eq : ∀ n, Risch.Lvl.x n = Lvl.x n
  | 0 => rfl
  | n + 1 => by
    show Risch.Lvl.up (Risch.Lvl.x n) = Lvl.up (Lvl.x n)
    rw [Lvl.x_eq n]; rfl

theorem Lvl.gens_eq : ∀ n, Risch.Lvl.gens n = Lvl.gens n
  | 0 => funext fun _ => Lvl.x_eq 0
  | n + 1 => by
    show Fin.lastCases (motive := fun _ => Risch.Lvl (n + 1)) (Risch.Lvl.t n)
        (fun i => Risch.Lvl.up (Risch.Lvl.gens n i)) =
      Fin.lastCases (motive := fun _ => Risch.Lvl (n + 1)) (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))
    rw [Lvl.gens_eq n]; rfl

end Risch.Old
```
