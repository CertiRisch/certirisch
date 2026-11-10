# ADR 0012: number-field constants, M1 (the parametric tower type; level 0 over quadratic fields)

Status: **draft v1, for the lead's review (2026-11-10). Not signed off; no library code.** The
build waits until the conjecture's B1–B3 and headline are merged (the conj session), because
stage S1 touches `Lvl` (lead, 2026-11-10).

Inputs:
- the scoping note `notes/research/number-field-constants-scope.md` (branch `const-scope`;
  unreviewed), its §1.2 (the parametric type), §2 (arithmetic) and §6 (M1);
- ADR 0009 (G0-Q, whose run, checkers and meaning this ADR transports to a constant field `K`);
- ADR 0010's follow-up F2 (`corpus/g0q_rubialg_results.json`: the 152 refused conics).

## Summary

**Two independent parts.**
- **Part R, the parametric tower type.** The executable levels, steps, towers and derivation of
  ADR 0005 (S10, S11) become generic in the constant field `K`: `LvlK K n`, `StepK K n`,
  `TowerK K n`, `TowerK.D`. Today's names are abbreviations at `K = ℚ` (`Lvl := LvlK ℚ`,
  `Tower := TowerK ℚ`, …).
  - **No signed-off statement changes its text.** Each one elaborates to the generic definitions
    at `ℚ`, whose bodies are today's bodies.
  - The bridge `levelDataK_rat : levelDataK ℚ n = levelData n` (instances included, every `n`)
    is **proved** in the draft against the current library.
  - `IsRegularTower`, `TowerRelation`, `Realization` and everything above them stay `ℚ`-only in
    M1 (M2 generalizes them).
  - Part R is M2's first risk, taken early, with its own stop trigger (T1).
- **Part G, level 0 over a quadratic field.** G0-Q (ADR 0009) at tower height 0, over a computable
  constant field `K = ℚ(√d)` (Mathlib's `QuadraticAlgebra ℚ d 0`).
  - The untrusted front end chooses `K`, a point on the conic over `K`, the parametrization, and
    an integral certificate for the transformed integrand over `K`.
  - Lean checks the parametrization (ADR 0009's `checkParam`, over `K`), the source, and the
    certificate (Phase 1's generic `checkIntegral`).
  - **No root finder over `K` is needed in Lean:** the producer's certificate is checked by
    multiplication and comparison. This is a simplification of the scoping note's M1, which had
    a `K` root finder (N2) and `integrateRational` over `K`.
- **Corpus impact (prototype, untrusted):**
  - **97 of the 152** conics have every residue in one quadratic field and are expected to become
    `integral`.
  - **55 stay refused:** their residues need a field of degree > 2 (a rational pole and the point
    at infinity bring two different square roots).
  - Refused-to-`integral` changes are not rule-14 flips. They will be recorded.
- **Statements for sign-off:**
  - R1 (the bridge), K0 (`K` lands in the constants), K1 (soundness for every producer), K2
    (realizations exist) and K3 (refusals, exactly);
  - definitions E1–E9.

  Lean text: Appendix A (compiles; `sorry` = to prove). Tests: Appendix B (40 guards and 1
  example, all pass; 12 mutants of the draft, each caught).
- **Plan:** S1 (Part R, T1) → S2 (quadratic fields, K0) → S3 (Part G's proofs) → S4 (front end,
  producer, corpus). About 800–2,300 hand-written Lean lines, 1–2 weeks of calendar after the
  conj merge.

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
- `K`-valued constants in the user's source (the source keeps ADR 0009's rational constants);
- degrees above 2 (the 55);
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
4. **No embedding `σ : K →+* C` in the realization** (the scoping note's question 5, revised).
   - `K` is algebraic over `ℚ`, so every element of `K` is a constant in any differential field
     of characteristic 0 (K0). A realization's `ρ` therefore sends `K` into the constants, i.e.
     into `C`, and determines the embedding.
   - Quantifying over realizations quantifies over embeddings, so the answers hold for both signs
     of `√3`.
   - What is needed is `agree`: the problem's `K` is embedded the same way on the `t` side (`ρ`)
     and the `x` side (`ev`). Without it the coordinate `t = y − √3·x` could be read with
     `√3 ↦ −√3` on one side only.
5. **Refusals claim nothing**, as in ADRs 0009–0011. Two are new: `noIntegral` (the producer has
   no certificate over `K`: the 55) and `integralRejected` (a producer bug).
6. **The source keeps rational constants** (ADR 0009's `XYExpr`). `K` enters only through the
   witnesses and the stored problem.

## Part R: how the ℚ statements stay definitionally unchanged

**The change** (stage S1), in `Risch/Tower/Level.lean` only:

| today | after S1 |
|---|---|
| `def levelData : ℕ → LevelData`, `0 ↦ Frac ℚ` | `def levelDataK (K) … : ℕ → LevelData`, `0 ↦ Frac K` (E1); `abbrev levelData := levelDataK ℚ` |
| `abbrev Lvl n := (levelData n).carrier`, instances | `abbrev LvlK K n := (levelDataK K n).carrier`, generic instances; `abbrev Lvl n := LvlK ℚ n` |
| `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens` | generic `LvlK.*`; the `Lvl.*` names are abbreviations at `ℚ` |
| `inductive Step n`, `inductive Tower : ℕ → Type` | `StepK K n`, `TowerK K` (E2); `abbrev Step := StepK ℚ`, `abbrev Tower := TowerK ℚ`, `@[match_pattern] abbrev Tower.base := TowerK.base` (1,428 uses, 1 in a pattern), `Step.exp` (2 uses) likewise |
| `def Tower.D` (`Differential ℚ := ⟨0⟩` at the base) | `TowerK.D` (E3: `Differential K := ⟨0⟩`, a `letI` inside the definition as today, not an instance); `Tower.D` an abbreviation |
| `Tower.IsLogTower`, the `@[simp]` lemmas | generic, plus `ℚ`-named copies (one line each) so `rw`/`simp` call sites keep their names |
| `IsRegularTower`, `TowerRelation` | **unchanged** (`ℚ`-only; M2) |

**Why the meaning is the same.**
- The abbreviations are reducible: elaborating a `ℚ` statement unfolds `Lvl n` to `LvlK ℚ n`,
  etc.
- The generic bodies at `K = ℚ` are today's bodies, with one exception: the `Differential ℚ`
  inside `Tower.D` becomes `Differential K`, which at `ℚ` is the same `⟨0⟩`.
- **R1 checks this for the levels**, as an equality of `LevelData` (type and instances) at every
  `n`, against the current library (Appendix A, proved).
- The guards check `TowerK.D` against `Tower.D` on log and exp steps (Appendix B, Part R).
- **After S1, R1 stays as a test** (`Test/LvlKBridge.lean`). It keeps a verbatim copy of today's
  `levelData` under `Risch.Old` and proves `levelDataK ℚ n = Old.levelData n`.

**What S1 must show (the gate for T1):**
1. `lake build` green. No file under `Test/` that restates signed-off statements is edited:
   `Test/ExitStatements.lean`, `Test/P11bStatements.lean`, `Test/Adr6Statements.lean`,
   `Test/Adr7Statements.lean`, `Test/HypSignedOff.lean`, and the G0 statement checks. Each still
   passes (`rfl`, `#same_binders`), and their negative-control scripts still fail where
   intended.
2. `git diff` touches no signed-off statement and no signed-off definition body other than E1–E3
   (in particular, not P11b's provenance bodies or ADR 0008's builder).
3. Proof fix-ups outside `Level.lean` (call sites that unfold `Lvl.up`, `Lvl.t`, `Lvl.gens`, about
   50 by grep) stay under 150 changed lines.
4. **Cost:**
   - the kernel examples (`Test/Kernel/ExitExamples.lean`, 85 s and 13 GB at the switch) stay
     within +25% time and do not newly exceed the memory cap;
   - `lake build` time stays within +15%;
   - the exp corpus run stays within +10% (on a quiet machine, under the gate lock).
5. `scripts/check_axioms.sh` and `scripts/check_lemma_map.py` pass.

## Definitions for sign-off (Lean text: Appendix A)

| id | name | file (after the build) | what |
|---|---|---|---|
| E1 | `levelDataK`, `LvlK` (+ instances) | `Risch/Tower/Level.lean` | levels over `K`; `Lvl := LvlK ℚ` |
| E2 | `StepK`, `TowerK` | `Risch/Tower/Level.lean` | tower descriptors over `K`; `Step`, `Tower` at `ℚ` |
| E3 | `TowerK.D` | `Risch/Tower/Level.lean` | `x′ = 1`, `c′ = 0` on `K`, the steps as in S11 |
| E4 | `QF d`, `QF.ω` | `Risch/Const/Quadratic.lean` | `ℚ(√d)` as `QuadraticAlgebra ℚ d 0`, a field under `Fact (¬ IsSquare d)` |
| E5 | `G0KInput` | `Risch/G0K/Defs.lean` | the problem: `n`, `a ∈ K(x)`, `coord`, the source (no steps), the stored `f ∈ K(t)` |
| E6 | `G0KWitness` | same | witnesses: `X`, `Y`, an optional `IntegralCert K` |
| E7 | `checkParamK`, `checkSrcK`, `toTK` (with `substK`, `degXK`, `evalCoordK`) | same | ADR 0009's checkers over `K`; the source must have no steps |
| E8 | `gOfK`, `RefuseK`, `G0KResult`, `rischG0K` | same | the run; `g = f·X′(t)` computed by the run |
| E9 | `OrigRealizationK`, `srcVal`, `G0KResult.Holds` | same | ADR 0009's `OrigRealization` at `m = 0`, plus `agree`; the meaning |

**Sanity tests for the new definitions** (CLAUDE.md, "When proposing a definition"; Appendix B):
- `x′ = 1` over `ℚ(i)`, and `x′ ≠ 0`;
- `i′ = 0`, and `(i·x)′ = i`;
- `θ′ = i·θ` for `θ = e^{ix}` (an exp step over `ℚ(i)`);
- `i² = −1`;
- `TowerK.D = Tower.D` at `ℚ` on a log step and an exp step;
- `d = 4` (a square) has no `Field` instance, since `IsSquare 4` holds.

## Statements for sign-off (Appendix A)

| id | name | says | status |
|---|---|---|---|
| R1 | `levelDataK_rat` | `levelDataK ℚ n = levelData n` for every `n` (instances included); `LvlK ℚ n = Lvl n` by `rfl` for `n ≤ 3` | **proved** in the draft |
| K0 | `deriv_eq_zero_of_isAlgebraic` | in a characteristic-0 differential field, an element algebraic over `ℚ` is a constant | to prove (S2; minimal polynomial and `Derivation.map_aeval`; separability) |
| K1 | `rischG0K_sound` | for **every** producer and every realization, the answer holds: `integral` ⇒ `HasElementaryIntegral L (srcVal f)` (refusals claim nothing) | to prove (S3) |
| K2 | `exists_origRealizationK` | with both checks passed, realizations exist over every algebraically closed `C` of characteristic 0 (`K` algebraic over `ℚ`) | to prove (S3) |
| K3 | `rischG0K_refused_iff` | each of the five refusals, exactly | to prove (S3) |

- **K1 and K2 take `[Algebra.IsAlgebraic ℚ K]`.** For `QF d` instance search finds it, through
  `Module.Finite ℚ (QF d)` (`QuadraticAlgebra.instFinite`) and the instance
  `Algebra.IsAlgebraic.of_finite`, both `#check`ed (with `Mathlib.RingTheory.Algebraic.Integral`
  imported). It also holds for `ℚ`.
- **K1's proof plan** (ADR 0009's G4/G3, transported):
  - `checkParamK` gives `ρ(X) = x`, `ρ(Y) = y` and `x′ = 1` in `Scaled L w` with `w = ρ(X′)`
    (ADR 0009's `checkParam_sound`, over `K`, using `agree`);
  - `checkIntegral_sound` gives `g = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `K(t)`. `ρ` carries it into
    `Scaled L w`, since `ρ` commutes with the derivations: `t ↦` an element of derivative 1, and
    `K ↦` constants by K0;
  - `hasElementaryIntegral_of_liouville` (`Risch/Monomial/Converse.lean`) gives an elementary
    integral in `Scaled L w`;
  - `hasElementaryIntegral_scale_iff` (ADR 0009 G2) moves it to `L`.
- **K2's proof plan** (ADR 0009's G5): embed `K` into `C` (`K` algebraic, `C` algebraically
  closed), take `C(t)` with `d/dt`, scale by `W⁻¹`, `W = X′(t)`, and put `ev := ρ ∘ (x ↦ X)`.
  `agree` holds because substitution fixes constants.

## Corpus impact

**Measured by the prototype** `notes/research/adr12-conic-proto.py` (untrusted; exact arithmetic
in `ℚ[w]/(w² − d)`).
- **Method:** for each refused conic, try `K = ℚ(√α)` (the point at infinity) and
  `K = ℚ(√r(x₀))` for small rational `x₀`. Transport the integrand to `K(t)`, reduce it by Hermite
  reduction, and test whether every residue of the log part lies in `K`.

| outcome | entries | `K` |
|---|---|---|
| all residues in one quadratic `K`: expected `integral` | **97** | `ℚ(√3)` 44, `ℚ(i)` 24, `ℚ(√5)` 12, `ℚ(√11)` 7, `ℚ(√−3)` 6, `ℚ(√−2)` 2, `ℚ(√7)` 1, `ℚ(√2)` 1 |
| no candidate quadratic `K`: stays refused (`noIntegral`) | **55** | — |

**The 55 are two families.** Each has a pole whose residues need a second square root besides the
point's field:
- **43 entries:** `(5 − x)·(3x² + 2)^{k/2}/(2x + 3)^j`, with the rational pole `x = −3/2` (where
  `y = ±√35/2`) and `√3` at infinity;
- **12 entries:** `(x² + 5x + 2)·(5x² + 2x + 3)^{±1/2}/(−7x² + 4x + 1)^j`, with poles at
  quadratic irrationalities.

Covering them needs `K` of degree 4 or more (unverified which degree) or root sums over `K`:
question 2 below.

- **The choice of `K` is per integrand.** `∫ dx/(x·√(3x² + 2))` has residues `±1/√2`: its field is
  `ℚ(√2)`, with the point `(0, √2)`, not `ℚ(√3)` (Appendix B, sections S2 and S2b).
- **Expected answers.** 97 `integral` (each to be compared with Rubi numerically, as for F2) and
  55 refused with reason.
  - **Not a rule-14 flip:** today all 152 are refusals.
  - **The numbers are the prototype's.** S4 confirms them with the Lean checks (T3 if fewer than
    97 are answered or any answer differs from Rubi).
- **No other corpus entry changes.** The existing runs do not call the new entry point.
  - Part R must leave every existing answer unchanged. S1 re-runs the exp corpus and compares,
    within T1's timing budget.

## What changes for users

- **A new entry point,** `rischG0K`, next to `rischG0With`, for one quadratic radical with no
  rational point.
  - Its answers state the antiderivative over `ℚ(√d)`: a log coefficient prints as `a + b√d`.
  - The front end pins the user's `√d > 0` (or `i`) by its numerical cross-check (ADR 0009 rule
    3, with complex evaluation). The theorems hold for every embedding (decision 4).
- **Refusals:** today's three, plus `noIntegral` (no certificate over the chosen `K`) and
  `integralRejected`.
- **README:**
  - "Not covered: … constants beyond ℚ" becomes "beyond quadratic fields, and quadratic fields
    only at level 0";
  - S4 writes a stage section like ADR 0011's.

## Stages, timeboxes, stop triggers

**Calibration:**
- reuse-heavy work underran: ADR 0009 was 1,495 lines in about two days, ADR 0010 869 lines in a
  day, ADR 0011 3,441 lines against 5,600–15,900 estimated;
- foundational work overran: P10 was about 1,200 estimated and 7,200–12,250 built.

S1 is a refactor and S3 is a transport of ADR 0009's proofs (reuse-heavy). Nothing here is
foundational.

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this ADR: review, sign-off | — | — | — |
| **S1** | Part R: `Level.lean` generic (E1–E3), the abbreviations, fix-ups, `Test/LvlKBridge.lean` (R1 with `Risch.Old`, the `D` guards); the gate list above | 200–600 (incl. ≤ 150 of fix-ups) | 2 days | **medium (T1)** |
| **S2** | E4 (`Risch/Const/Quadratic.lean`): `QF`, `Fact` lemmas for the `d` the corpus needs, `Algebra.IsAlgebraic ℚ (QF d)`; K0 proved; Appendix B's Part R/Q guards in `Test/` | 150–400 | 1 day | low |
| **S3** | E5–E9 (`Risch/G0K/`); K1–K3 proved (transport of ADR 0009's G3, G4, G5, `checkParam_sound`, `checkSrc_sound`); Appendix B in `Test/G0KChecks.lean`; a statement check `Test/G0KSignedOff.lean` (restated verbatim, `rfl`) with a negative control | 500–1,500 | 4 days | low–medium (T2) |
| **S4** | front end and producer (untrusted Python): choose `K` and the point, `X`, `Y`, `coord`, the certificate over `K` (Hermite plus log part with residues in `K`); rule 3 with complex evaluation; self-test with negative controls; corpus runner and `Test/G0K*.lean`; Rubi comparison; README, lemma-map rows | Python 400–900; generated tests | 3 days | medium (T3, T4) |

- **Total hand-written Lean: 850–2,500 lines.** The timebox caps sum to 10 working days. Calendar
  guess: 1–2 weeks after the conj merge.

**Stop triggers:**
- **T0.** No library code before sign-off and before the conj merge (B1–B3 and the headline on
  `main`).
- **T1 (Part R, the first risk).** Stop and report with options if any item of the S1 gate fails:
  - a statement-check file needs an edit or fails;
  - a signed-off body other than E1–E3 changes;
  - more than 150 lines of fix-ups;
  - kernel examples above +25% time or newly above the memory cap;
  - build above +15%;
  - exp corpus above +10% or any answer changed.

  **Options then:**
  - (a) **`LvlK` as a separate type for `K`**, with `Lvl` untouched (it duplicates about 150 lines
    of `Level.lean`; the bridge becomes an equivalence);
  - (b) **level 0 only:** Part G uses `Frac K` and `TowerK.base.D` only, so **M1's corpus result
    does not depend on Part R**, and S2–S4 can proceed while Part R is redesigned.
- **T2 (S3).** Stop if any of these happens:
  - K1 or K2 needs a generalization of v1's `Realization` or of `Scaled` beyond level 0;
  - a signed-off G0 statement would have to change;
  - S3 passes 2,000 lines.
- **T3 (S4, answers).** Stop before committing if any of these happens:
  - an answer differs from Rubi;
  - fewer than 97 entries are answered;
  - any existing entry's answer changes (rule 14).
- **T4 (S4, cost).** Stop if a generated test file exceeds 6,144 MB or 300 s. Split it first (as
  `Test/G0RubiAlg1–10`).
- **T5 (scope).** Degree-4 fields, root sums over `K`, `K`-constants in the source, and steps
  over `K` are out. Any stage that seems to need them stops and comes back.

## Questions for the lead

The six questions of the scoping note's §7, with this draft's recommendation:

1. **Parametric `LvlK` with `Lvl := LvlK ℚ`, or a separate type?**
   - **Recommend: parametric** (your choice in the scoping review), with T1 and fallback (a).
   - The draft proves the bridge R1 at every `n`.
   - About 50 call sites by grep unfold `Lvl.up`/`Lvl.t`/`Lvl.gens`, and only one pattern uses
     `Tower.base` qualified, so the fix-up cost looks small.
2. **Quadratic fields first?**
   - **Recommend: yes.** 97 of the 152 need nothing more.
   - For the 55, choose later between three options:
     - a tower of two `QuadraticAlgebra`s (computable now, but its `Field` instance needs a
       norm-based irreducibility proof per pair);
     - a general `ℚ[z]/(m)` (CompPoly's `Ext` with Bézout inversion and an irreducibility
       certificate);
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
6. **`CC_9_3_1` scheduled independently?**
   - **Recommend: yes, as its own spike after the conj merge.**
   - It serves both B1's root-sum case over `ℚ` and the structure theorem over `K` (M2).
   - The conj session owns B1 until then.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `K` (the type) | the call | problem data (the front end's choice of constant field) | — (any `K` with the instances; the theorems hold for every `K`) |
| `n`, `a` | `G0KInput` | problem data (the radical: part of the problem's statement, as in ADR 0009) | `checkParamK`: `Yⁿ = a(X)` |
| `coord` | `G0KInput` | problem data (the coordinate `t`) | `checkParamK`: `Σ coord[i](X)·Yⁱ = t` |
| `src` | `G0KInput` | problem data (the user's integrand) | `toTK`, compared with `f` |
| `f` | `G0KInput` | problem data (the stored integrand; tied to `src` by `checkSrcK`) | `gOfK` |
| `X`, `Y` | `G0KWitness` | witness (the parametrization) | checked by `checkParamK`; `g = f·X′(t)` computed by the run |
| `integral` | `G0KWitness` | witness (`v` and `(cᵢ, Gᵢ)`, a solution) | checked by `checkIntegral` against the computed `g` |

- **No problem data comes from a witness, and no sub-problem is supplied:** `g` is `gOfK`,
  computed by the run.
- **Nothing cites a sub-problem.** Refusals claim nothing; `integral` cites only its own checked
  certificate.
- **The verdict cannot depend on the witnesses,** because every answer is `integral` or a refusal.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `K = ℚ` (the generic run at `ℚ`) | `integral` on `∫ dx/√(x² + 1)` | guard (SQ) |
| `d` a square (`QF 4`) | no `Field` instance (`IsSquare 4` holds, so its `Fact` cannot be given) | example |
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
| a source with a step; a source naming a generator (twice, one with stored `0`) | `sourceMismatch` | three guards; mutants Q4, Q7 |
| an inverse of zero in the source (`1/(y − y)`) | `sourceMismatch` | guard |
| a stored integrand that is not the source | `sourceMismatch` | guard |
| zero integrand | `integral` with the empty certificate | guard |
| a certificate with `G = 0` | `integralRejected` | guard |
| the empty certificate for a nonzero integrand | `integralRejected` | guard |
| the conjugate log coefficient (`+√3/3`) | `integralRejected` | guard |
| residues outside `K`: no certificate | `noIntegral` | guard (S2b) |
| residues outside `K`: a forged certificate (the `ℚ(√2)` answer's shape over `ℚ(√3)`) | `integralRejected` | guard (S2b) |
| **outside the call-site shape** | K1 is stated for every producer; `checkIntegral_sound` for every `f` and certificate (generic, proved). Generality holds | — |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `certificateRejected` | the four path tests' witnesses pass `checkParamK` |
| `sourceMismatch` | the four path tests' sources pass `checkSrcK` |
| `noIntegral`, `integralRejected` | the path tests' certificates pass `checkIntegral` |
| `noCertificate` | every test with a producer |

### 4. No unstated signatures

Every function of the run has a statement:
- `checkParamK`, `checkSrcK` and `gOfK` through K1 (with `checkParam_sound`/`checkSrc_sound`
  transported in S3);
- `checkIntegral` through Phase 1's `checkIntegral_sound`;
- `rischG0K` through K1 and K3;
- `OrigRealizationK` through K2;
- E1–E3 through R1 and the `D` guards.

### 5. Path coverage

- **`rischG0K` has six exits** (`integral` and five refusals), each reached by a guard.
- **End-to-end path tests:**
  - `∫ dx/√(3x² + 2)` over `ℚ(√3)` runs through `checkParamK` (all four clauses), `checkSrcK`,
    `gOfK` (`g = −(√3/3)/t`, checked), `checkIntegral`, to `integral`;
  - `∫ dx/(x√(3x² + 2))` over `ℚ(√2)` (point `(0, √2)`) and `∫ dx/√(−4x² − 9)` over `ℚ(i)` (no
    real points) take the same path.
- **README claims:** none about constants beyond `ℚ` today. S4 writes M1's, checked against K1–K3.

### 6. Stand-ins

- **The witnesses in Appendix B are written by hand** (from the prototype's parametrization
  formulas): stand-ins for the producer.
- S4 re-runs the four path tests with the producer's computed witnesses before claiming the corpus
  numbers.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| Part R changes the meaning of a `ℚ` statement | a signed-off theorem about other objects | `levelDataK_rat` (with the S1 gate: statement checks unchanged) |
| the stored integrand is not the source in `t` | an answer about another integrand | `rischG0K_sound` |
| the parametrization is wrong (`y` not a square root of `a`, `t` not the coordinate) | an answer about another curve | `rischG0K_sound` |
| `K` embedded differently in `t` and in `x` (a conjugate on one side) | the identity transported with the wrong `√d` | `rischG0K_sound` (through the realization field *agree*), `exists_origRealizationK` (*agree* is satisfiable) |
| a log coefficient in `K` that is not a constant of `L` | the converse Liouville step fails silently | `deriv_eq_zero_of_isAlgebraic` |
| a wrong integral certificate (e.g. the conjugate coefficient) | a false `integral` | `rischG0K_sound`, `checkIntegral_sound` |
| the transformed integrand chosen instead of computed (rule 9c) | a certificate for another `g` | `rischG0K_sound` |
| the `n = 0` forgery | `integral` for an arbitrary `y` | `rischG0K_sound` |
| the answer depends on the embedding (the user's sign of `√d`) | true for `√3`, false for `−√3` | `rischG0K_sound` (every realization), `deriv_eq_zero_of_isAlgebraic` |
| realizations do not exist (vacuous answers) | every statement vacuously true | `exists_origRealizationK` |
| a refusal hides an answerable input without saying why | silent loss of coverage | `rischG0K_refused_iff` |

`check_failure_sites.py` passes on these 11 rows, and its negative control fails (output under
"Commands run").

### Mutation controls (Appendix B's guards against mutants of Appendix A)

`python3 -I ~/scratch/adr12/mutate.py ~/scratch/wt-adr12`: each mutant of `Draft.lean`, compiled
with `Tests.lean`, must fail.

| mutant | guards failing |
|---|---|
| Q1 `checkParamK` without the radical equation | 1 (the "coordinate holds, `Y² ≠ a(X)`" guard, added for it) |
| Q2 `checkParamK` without the coordinate | 2 |
| Q3 `checkParamK` without the degree | 1 |
| Q4 `checkSrcK` without `steps = []` | 1 |
| Q5 the run skips `checkIntegral` | 4 |
| Q6 `gOfK` without the factor `X′` | 5 |
| Q7 `toTK` reads a generator as `0` | 1 (guard added for it) |
| Q8 `checkParamK` without `1 ≤ n` | 1 (**the forgery**, added for it: first believed inert) |
| Q9 the run skips `checkSrcK` | 5 |
| R1 `levelDataK` with level 0 = `Frac (Frac K)` | does not compile: 98 errors (the bridge and everything after) |
| R2 `TowerK.D` with `x′ = 2` | 12 |
| R3 `TowerK.D`'s log step without the division by `u` | 4 |

- **All 12 are caught.**
- **The first run missed three:**
  - Q1 and Q7: guards missing;
  - Q8: **not inert, as first assumed.** With `n = 0`, the clauses `Yⁿ = a(X)`, the coordinate
    and `degX X = n` can all hold for a constant `X` and `Y = t`.
- **Each is now a permanent guard (rule 9b)** and will go to `Test/G0KChecks.lean` in S3.
  ADR 0009's `checkParam` has the same clause.

## Commands run (2026-11-10, draft v1)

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

## Appendix A: the Lean draft (`~/scratch/adr12/Draft.lean`, verbatim)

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
stated (ADR 0012, question 5). *To prove (S2): differentiate the minimal polynomial
(`Derivation.map_aeval`); its derivative does not vanish at the element (separability in
characteristic 0).* -/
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

/-- **E5.** The problem at level 0 over `K`: the radical `yⁿ = a`, the source (ADR 0009's
`Source`, rational constants; it must have no steps), the coordinate `t = Σ coord[i]·yⁱ`, and the
stored integrand `f ∈ K(t)`. Problem data, written by the untrusted front end. -/
structure G0KInput (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  a : LvlK K 0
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
  decide (w.Y ^ inp.n = substK w.X inp.a) &&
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
  rad : y ^ inp.n = ev inp.a
  coord : ρ (LvlK.x 0) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  agree : ∀ c : K, ρ (LvlK.const c) = ev (LvlK.const c)
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- A source expression's value: `x`, `y`; no generators. -/
def OrigRealizationK.srcVal {inp : G0KInput K} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (R : OrigRealizationK inp C L) (e : XYExpr) : L :=
  e.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)

/-- **E9.** What an answer means: about the source integrand, in `x` and `y`. -/
def G0KResult.Holds {inp : G0KInput K} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : OrigRealizationK inp C L) : G0KResult inp → Prop
  | .integral .. => HasElementaryIntegral L (R.srcVal inp.src.f)
  | .refused _ => True

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **K1 (soundness), for every producer.** -/
theorem rischG0K_sound [Algebra.IsAlgebraic ℚ K] (prod : G0KInput K → Option (G0KWitness K))
    (inp : G0KInput K) (R : OrigRealizationK inp C L) : (rischG0K prod inp).Holds R := by
  sorry

/-- **K2 (non-vacuity).** With both checks passed, realizations exist over every algebraically
closed `C` of characteristic `0`. -/
theorem exists_origRealizationK [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (OrigRealizationK inp C L) := by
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

## Appendix B: the tests (`~/scratch/adr12/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! ## Appendix B: tests (appended to the draft for compilation; `Tests.lean`) -/

namespace Risch.Draft12.Tests
open Risch Risch.G0 Risch.Draft12 CompPoly

instance : Fact (¬ IsSquare (3 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (2 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩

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
  { n := 2, a := 3 * t ^ 2 + 2, coord := [-(c3 r3) * t, 1],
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
  { n := 2, a := 3 * t2 ^ 2 + 2, coord := [-(c2 r2) / t2, 1 / t2],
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
  { n := 2, a := -4 * ti ^ 2 - 9, coord := [-(2 * ci ii) * ti, 1],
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
  { n := 2, a := tq ^ 2 + 1, coord := [-tq, 1], src := { steps := [], f := .inv .y },
    f := ((tq ^ 2 + 1) / (2 * tq))⁻¹ }
def w4 : G0KWitness ℚ :=
  { X := (1 - tq ^ 2) / (2 * tq), Y := (tq ^ 2 + 1) / (2 * tq),
    integral := some { v := 0, logs := [(-1, CPolynomial.X)] } }
#guard tag (rischG0K (P w4) inp4) == "integral"
end SQ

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
  { inp1 with a := 3 * t ^ 2, coord := [0, c3 ⟨0, 1/3⟩] }) == "refused certificateRejected"
end Deg

end Risch.Draft12.Tests
```
