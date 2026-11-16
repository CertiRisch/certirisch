# ADR 0036: S1 of the integrator architecture — the transcendental core over an abstract level

**Status:** **draft v1, under review** (2026-11-16). §4.2's route is decided provisionally, as
proposed ADR 0034 amendment A. Not signed off. Branch `adr36-s1`
(`~/scratch/wt-adr36`).
- **Number:** 0036.
  - The reservation (rule 14b) is a documentation-only commit **queued under the gate lock** (2026-11-16), behind another session's 4-hour measurement run. It will be recorded here when it lands.
  - 0035 is another session's (GI5a), also queued.
- **Draft files** (Lean, outside the repo): `~/scratch/adr36/Draft.lean` (Appendix A; Part 1 is ADR
  0034's signed-off specification layer, verbatim; Part 2 is S1) and `Tests.lean` (Appendix B).
  Compiled with `lake env lean` against a full build of this branch's base (`lake build`: 4,556
  jobs, exit 0).
- **The mutation spec:** `notes/decisions/0036-mutants.json`, run with `main`'s
  `scripts/mutate_common.py` (both modes).

**Sources:**
- ADR 0034 (S0, signed off 2026-11-16) and its two review notes;
- ARCHITECTURE v2.1 (spike branch);
- the pilots (`s0probes/PilotNaive.lean`, `PilotExp.lean` v2.2);
- the library's P11b specs (`Risch/P11b/Spec/*`).

*Our reading* marks this ADR's interpretation.

## 1. The lead's instruction (2026-11-16)

> Go-ahead for S1: draft its ADR first (reserve the next free number, rule 14b). Scope as in
> ARCHITECTURE.md and ADR 0034 §6: the transcendental core over an abstract level, with v1's risch
> as an instance proved equal on verdicts (P10/P11a behind equality lemmas), concrete runs refining
> the S0 specification through recorded traces. Carry forward S0's obligations and debts: D11
> (levels, realizations, steps) with sanity tests and statement-level controls; the two D11
> mutation survivors (P21, P22); the Pess descent lemma or its stated alternative; positive
> meanings stated before any completeness claim; ImplSound for explicit nos and ImplDecides per
> implementation; the linter cleanup when moving into Risch/Spec/; raw-metric estimates.
> Conservativity guards (item 11) and non-vacuous controls (items 12, 13). Full checklist; stop
> for my review brief.

## 2. Decision

**S1 re-expresses v1's transcendental core** (exp/log towers over ℚ(x), constants ℚ) **as an
instance of ADR 0034's specification layer:**
1. **D11 is signed off here** (E1), made universe-polymorphic so that v1's `Realization` *is* a
   `Real` (S21, proved). Sanity tests and statement-level controls are included, and P21/P22 are
   caught (§7.8).
2. **Towers are levels** (E2: `towerLev T := ⟨Lvl n, T.D⟩`). A tower step is a monomial step, regular
   iff the tower is (S22, goal).
3. **The level's question classes** (E3: `levelClass T`):
   - `li` (limited integration, O3), `rde` (the Risch DE, O4's `m = 1` form), `int` (integration,
     O2): implemented classes, with **positive answers only**, meanings stated in the tower's own
     data (E3b), and checkers that verify by differentiation;
   - `pld` (O5): the **leaf** class, answered by the library oracle `combFam`, re-checked (a
     `yes` by its identity, a `no` by recomputation).
4. **Pess: the stated alternative to the descent lemma** (E3c). The implemented classes' `Pess`
   are closed statements over **every** model `MO C n`, so no realization appears; `pld`'s `Pess`
   is in the tower's own data. The descent lemma ("no solution in `Lvl n` ⟹ none in `MO C n`") is
   **not** needed for soundness, but it returns for one completeness route (§4.2, a decision for
   the lead).
5. **The per-level implementation contract** (E4: `LevelImpl`). For every regular tower step, an
   implementation of the step's level questions by programs over the level below, with:
   - **`ImplSound`** (explicit `no`s true), **`ImplExact`**, and **`ImplDecides`** as fields:
     ADR 0034 §6.3 and CLAUDE.md item 13, per implementation;
   - `pld` questions always `open` (the leaves).

   The bodies are the P11b provenance trees: `stepLogW`, `stepExpR` and their stages, of which the
   two pilots are already written.
6. **The composed class, the specification program, the library oracle and `integrateS1`** (E5).
   The specification program is the tower check, then the question `int f`, flattened through every
   level below. `integrateS1 := report libOracle (spec T f)`.
7. **The headline goals** (E6):
   - S23: `risch` as an instance, **equal on verdicts**; P10 and P11a sit behind this equality;
   - S24: soundness in every realization;
   - S25: ADR 0034's S14, instantiated;
   - S26: never `unknown`, v1's `risch_ne_unknown` carried over;
   - S27 (E7): non-vacuity from the leaves.

**"Concrete runs refining the specification through recorded traces"** (*our reading*, made
precise):
- The recorded trace of a run is the path of its tree under the strategy the run's oracle and
  callbacks induce (ADR 0034 D2's `Prog.path`).
- Each P11b provenance body gets **`Refines` (ADR 0034 D7)**: under every checked strategy
  admissible on the path, the tree evaluates to the library body applied to callbacks built from
  the strategy (the pilots' `eval_eq`).
- The cited questions of the library run are then `cited libOracle (spec T f)` (S26 makes it
  `[]`).
- **No provenance body changes.** The trees are new code, proved equal to the signed-off bodies,
  under the case-split-first convention (ADR 0034 §5).

## 3. Definitions for sign-off (Appendix A, Part 2)

| # | names | content |
|---|---|---|
| E1 | `Lev`, `Real`, `DiffHom`, `MonoKind` (with `general`), `MonoStep`, `MonoStep.Regular`, `Real.map` | **D11, final:** `Real`/`DiffHom` in any universe `u` (was `Type`); `Real.map` transports a realization along a `DiffHom` (uses `DiffHom.deriv`: P22). `AlgStep` is S3's and is not repeated here |
| E2 | `towerLev`, `realOfRealization`, `realizationOfReal` | towers as levels; the realization equivalence |
| E3 | `LQ`, `LA`, `LOk`, `LChk`, `LPess`, `levelClass` | the level's question classes (§2.3–2.4) |
| E4 | `emptyClass`, `LevelImpl` | the per-level implementation contract (§2.5) |
| E5 | `CompBelow`, `implComp`, `Comp`, `spec`, `levelOracle`, `oracleBelow`, `libOracle`, `integrateS1` | the composed class, the specification program, the library oracle, the S1 integrator |
| E6 | `verdictA`, `verdictR` | verdicts, for equality up to certificates |
| E7 | `ImplDecidesC` | decisiveness over correct strategies (§4.2) |

**Notes:**
- **`LOk (.pld η α) .no` is conditional:** `IsRegularTower T → ¬ IsLogDerivRadical η → ¬
  IsExpLogDerivElt η α`. That is exactly what `combFam_correct` gives, so a recomputed `no` is
  sound. The pld questions the run asks have `η = D b` of an exp step of a regular tower, where
  both conditions hold. `Pess` (`¬ IsExpLogDerivElt`) is unconditional and in the tower's own data,
  as v1's `PLDQ.Holds` is.
- **`LA` is an `abbrev`,** so answers have their concrete types in meanings and checkers.

## 4. Statements

| # | name | status |
|---|---|---|
| S13 | `MonoStep.extends` (with `hreg : s.Regular`) | goal (from ADR 0005's `MO`; `exists_realization`) |
| S21 | `realization_real_inverse` | **proved** (`rfl`) |
| S22 | `exists_towerMono` | goal |
| — | `MonoStep.not_regular`, `Real.map`, `pld_okComplete` | **proved** |
| S23 | `integrateS1_verdict_eq` | goal |
| S24 | `integrateS1_sound` | goal (from ADR 0034 S7 `report_sound` + `LevelImpl`'s `ImplSound` fields via S3/S4 + `transfer_negative`) |
| S25 | `integrateS1_unknown_iff` | goal (ADR 0034 S8 + §4.2) |
| S26 | `integrateS1_ne_unknown` | goal (`ImplDecides` + S20 `no_passthrough` + `combFam` deciding; v1's K1-H) |
| S27 | `exists_decisive_correct_leaves` | goal (§4.2) |

Axioms of the proved items: `realization_real_inverse`, `MonoStep.not_regular`, `pld_okComplete`: `[propext, Classical.choice, Quot.sound]` (`#print axioms`, 2026-11-16).

### 4.1 How S23 puts P10/P11a behind verdict equalities

`runUW` dispatches log towers to P10 (`runX`) and log-below-exp towers to P11a (`runUcoreWith`).
`integrateS1`'s trees use the P11b steps everywhere.
- **On a regular tower both are decision procedures:**
  - `runUW`'s through `risch_ne_unknown` and `runUW_int_iff_of_correct`;
  - `integrateS1`'s through S24 and S26.
- So their verdicts are both "is `f` elementary?", and they agree. **No certificate equality is
  claimed:** the two paths may emit different valid certificates.
- **The inventory-A finding** (ARCHITECTURE v2 §2.1) is what makes the P11b-only route total on log
  towers: `stepLogW_total` is unconditional, and `PLDQ` is empty there.

### 4.2 A gap in ADR 0034's obligations, and the proposed route (for the lead)

**The gap.** ADR 0034 §4.1 obligation 2 (re-review H1) asks for `OkComplete` (every question has a
*true* answer) for **every class in `Comp T`**.
- S1's implemented classes have positive-only answers (solutions in `Lvl n`), and their `Pess` is
  over every model.
- So `OkComplete` for them means "a solution in `Lvl n`, or none in any model". **That is the
  descent lemma again.**
- The model-wide `Pess` (the stated alternative) avoids the descent lemma for **soundness**, not
  for this obligation.

**The proposed route (S27):**
- **Require `OkComplete` only for the leaves.** `pld_okComplete` is proved: excluded middle with the
  conditional `no` meaning.
- **Require decisiveness over correct strategies,** `ImplDecidesC` (E7). ADR 0034's `ImplDecides`
  quantifies over *checked* strategies, but S14's strategies are only *correct*; a correct leaf
  `no` may fail the recomputing checker.
- **Then implemented questions never appear on the path** (S20's argument, over correct
  strategies), and S27 gives the strategy S8 needs.

**Decided provisionally (lead, 2026-11-16): S27's route, pending the review.**
- It amends a signed-off obligation of ADR 0034, so it is recorded as **proposed ADR 0034
  amendment A**: `notes/decisions/0034-amendment-A-leaf-completeness.md`, with the reason.
- **The rejected alternative,** kept optional: the descent lemma, with a positive-and-negative
  answer type for implemented classes and `OkComplete` from descent.

## 5. S0's obligations and debts, carried forward

| ADR 0034 obligation / debt | where in S1 |
|---|---|
| D11 sign-off with sanity tests and statement-level controls | E1/E2 + Appendix B: `x′ = 1`, constants `0`, `(log x)′ = 1/x`, `(eˣ)′ = eˣ`, `x` not constant (`#guard`s on real tower arithmetic); `real_x_not_const` (no realization sends `x` to a constant); `irregular_real` (an irregular level has a `Real`); S21 |
| P21 (`MonoStep.Regular := True` survived) | **caught:** `MonoStep.not_regular` (proved) breaks (§7.8 P5) |
| P22 (`DiffHom.deriv` dropped survived) | **caught:** `Real.map` breaks (§7.8 P6) |
| P20 (`Real.constants` caught only by arity) | now caught by meaning too: `realOfRealization`'s `constants` field (§7.8 P8) |
| The Pess descent lemma or its stated alternative | the stated alternative (E3c, §2.4); the descent lemma optional, needed only for §4.2's other route |
| Positive meanings before any completeness claim | E3b, in the tower's own data, checked by differentiation; `checkTowerIntegral_sound_gen` carries `int`'s to realizations |
| `ImplSound` for explicit `no`s; `ImplDecides` per implementation | `LevelImpl`'s fields (E4); `ImplDecidesC` for completeness (E7) |
| `ImplExact` | `LevelImpl`'s fields |
| Realization-independent, faithful `Pess` for every citable class | E3c. "Fails" cases proved (`rde_pess_fails`, `pld_pess_fails`). "Holds" cases are build tests (§7.6: they need a bridge from `MO C 0`'s derivation to `ratDerivation`, for `not_exists_deriv_eq_inv_X`) |
| Refinement per provenance body, case-split-first convention | M2 (§8); the pilots are the first two |
| Linter cleanup when moving S0 into `Risch/Spec/` | M0 (§8) |
| Raw-metric estimates | §8 |

## 6. Conservativity (item 11) and the corpus

- **S1 changes no routing and no existing definition:** `risch`, `runUW` and every provenance body
  are untouched. `integrateS1` is a new entry point beside `risch`.
- **Item 11's guard** (an existing producer-routed answer is unchanged):
  - the existing `Test/RouteCorpus*` guards answer through producers into `risch`;
  - they must still pass at every S1 merge (they test `risch`, which S1 does not change);
  - plus a new guard file `Test/S1Verdicts.lean`: on corpus entries answered through a producer
    (ADR 0014's `g0` route), `verdictA (integrateS1 …)` equals the routed verdict.
- **Corpus reach** (checklist item 9): S23 is measured at M5 **through the Lean entry point**: all
  173 exp/log corpus entries, `verdictA (integrateS1 L T f) = verdictR (risch T f)`, with `--no-lock`
  (correctness mode).

## 7. Pre-sign-off checklist

### 7.1 Rule 9c table (as amended, v3.1)

| stage / checker | input | witness or problem data |
|---|---|---|
| `spec T f` | `T`, `f` | problem data; all questions computed by the trees from `f` and checked answers |
| `LChk` | answers | witnesses: `(b, c)`, `y`, a `TowerIntegralCert`, PLD answers |
| `LChk (.pld _ _) .no` | — | recomputation of `combFam` (canonical) |
| `libOracle` | — | the library's deterministic `combFam`: "computed from `f`" by `spec T f` with this fixed oracle |
| `LevelImpl.step` | lower answers | checked; outputs re-checked by `flatten` |
| S25's `τ` | correct strategies | any (the ∀-choice form, (a′)) |

### 7.2 Degenerate settings (machine-checked where feasible)

| setting | result | test |
|---|---|---|
| zero derivation on a level | an irregular level has a `Real` | `irregular_real` |
| a realization sending `x` to a constant | impossible | `real_x_not_const` |
| a PLD `yes` with `z = 0` | rejected (the identity alone holds) | `#guard` |
| limited integration with a non-constant `c` | rejected (the identity alone holds) | `#guard` (`li x 1` with `(0, x)`) |
| a `no` the oracle did not give | rejected | `#guard` (`pld 1 1`) |
| a log certificate with a zero argument | rejected | `#guard` |
| `int 0` | the zero certificate accepted | `#guard` |
| `rde` with `g ≠ 0` | `g` matters | `#guard`s (`rde 1 (x+1)` vs `rde 1 1`) |
| an `undecided` PLD answer | rejected | `#guard` |
| characteristic `p` | not applicable: constants ℚ; `Lev` has `CharZero` | by type |

### 7.3 Honest-input controls

Every checker has an accepted honest answer in Appendix B:
- `rde 0 1` with `x`;
- `rde 1 (x+1)` with `x`;
- `li 1 0` with `(x, 0)`;
- `int 1` with `v = x`;
- `int 0`;
- `pld 1 1` with `yes 1 1`.

### 7.4 No unstated signatures

Every definition has its statements; the goals S13, S22–S27 are stated.

### 7.5 Path coverage

- **The exit's target class is exp/log towers.** The two pilots show the two step kinds flowing
  through D1–D3, D7 and D12.
- **The end-to-end path test** (an exp tower, e.g. `∫ eˣ(1+x)` on `ℚ(x)(eˣ)` through `integrateS1`)
  needs a `LevelImpl` instance: M3's first test. Recorded as a stand-in (§7.6).

### 7.6 Stand-ins

- **The end-to-end path test** (above), at M3.
- **The "Pess holds" sanity cases** for `rde`, `li` and `int` (e.g. `rde 0 (1/x)`: no solution in
  any `MO C 0`). They need `MO C 0`'s derivation identified with `ratDerivation`, then
  `not_exists_deriv_eq_inv_X`. Due at M1.

### 7.7 Failure-site table

| failure site | what would go wrong | excluded by |
|---|---|---|
| a realization of the tower's level not a v1 realization (or back) | two semantics drift | `realization_real_inverse` |
| a level sends `x` to a constant | a degenerate model | `real_x_not_const` |
| an irregular tower answered as if regular | a wrong verdict | `MonoStep.not_regular`, `integrateS1_sound` (invalidTower is data-level; the irregular_real control) |
| a transported realization loses the derivation | a wrong meaning | `Real.map`, `Real.map_ρ` |
| a wrong positive answer accepted | a false `integral` | `LChk_sound`, `levelClass` (checkers verify by differentiation; the `#guard` controls) |
| a `no` the oracle did not give accepted | a wrong `notElementary` | `LChk_sound`, `levelClass` (recomputation) |
| an implemented class's `Pess` depends on the realization | an `unknown` whose meaning depends on R | `levelClass` (LPess over every model), `rde_pess_fails` |
| the iff vacuous because implemented classes are not answer-complete | a vacuous headline | `exists_decisive_correct_leaves`, `pld_okComplete` |
| `integrateS1` disagrees with `risch` | a changed answer | `integrateS1_verdict_eq` |
| an implementation never decides | `unknown` everywhere | `integrateS1_ne_unknown` (with `ImplDecides`, a `LevelImpl` field) |
| an implementation claims `no` falsely | a wrong `notElementary` | `integrateS1_sound` (`ImplSound`, a `LevelImpl` field) |

#### 7.7.1 Script output

```
ok   row a realization of the tower's level not a v1 realization (or back): realization_real_inverse
ok   row a level sends `x` to a constant: real_x_not_const
ok   row an irregular tower answered as if regular: MonoStep.not_regular, integrateS1_sound
ok   row a transported realization loses the derivation: Real.map, Real.map_ρ
ok   row a wrong positive answer accepted: LChk_sound, levelClass
ok   row a `no` the oracle did not give accepted: LChk_sound, levelClass
ok   row an implemented class's `Pess` depends on the realization: levelClass, rde_pess_fails
ok   row the iff vacuous because implemented classes are not answer-complete: exists_decisive_correct_leaves, pld_okComplete
ok   row `integrateS1` disagrees with `risch`: integrateS1_verdict_eq
ok   row an implementation never decides: integrateS1_ne_unknown, ImplDecides, LevelImpl
ok   row an implementation claims `no` falsely: integrateS1_sound, ImplSound, LevelImpl
failure-site check passed (11 rows, draft /home/claude/scratch/adr36/Draft.lean)
exit 0
```

### 7.8 Mutation table (both modes; `main`'s harness)

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 rde checker ignores g: 2 #guard failures, 1 other errors -> caught
M2 li checker drops constancy: 1 #guard failures, 1 other errors -> caught
M3 int checker accepts all: 2 #guard failures, 1 other errors -> caught
M4 pld yes drops z ≠ 0: 1 #guard failures, 1 other errors -> caught
M5 pld no accepted always: 1 #guard failures, 2 other errors -> caught
M6 towerLev with zero derivation: 4 #guard failures, 2 other errors -> caught
M7 pld undecided accepted: 1 #guard failures, 1 other errors -> caught
summary: 7 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 LOk rde wrong meaning: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 LPess rde := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 LPess pld := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 LOk pld no unconditional True: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 MonoStep.Regular := True (P21's debt): 0 #guard failures, 2 other errors -> caught (proofs on)
P6 DiffHom.deriv dropped (P22's debt): 0 #guard failures, 4 other errors -> caught (proofs on)
P7 Real.deriv dropped: 0 #guard failures, 7 other errors -> caught (proofs on)
P8 Real.constants dropped: 0 #guard failures, 5 other errors -> caught (proofs on)
P9 Real.const dropped: 0 #guard failures, 5 other errors -> caught (proofs on)
P10 pld Ok yes drops z ≠ 0: 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 10 caught, 0 listed survivors, 0 unexplained survivors []
exit 0
```

**P21 and P22, ADR 0034's survivors, are caught** (P5, P6) by S1's proved `MonoStep.not_regular`
and `Real.map`.

### 7.9 Corpus reach

See §6: measured through `integrateS1` at M5. Not claimed in this draft.

### 7.10 Non-vacuity

- **Realizations:** S13 (regular monomial steps extend realizations), with `exists_realization`
  (v1).
- **The iff:** S27 under the leaf hypothesis, which is proved (`pld_okComplete`), plus
  `ImplDecidesC`.

### 7.11 Routing conservativity

§6: no routing change; the `Test/RouteCorpus*` guards plus `Test/S1Verdicts.lean`.

### 7.12 Items 12 and 13 (non-vacuous controls; ImplSound/ImplDecides)

**Item 12** (non-vacuous controls). Each control fails for a reason connected to what it tests. A
vacuous one (`(0, 0)` for limited integration, failing for an unrelated reason) was removed while
drafting.

**Item 13** (`ImplSound`/`ImplDecides`). These are `LevelImpl`'s fields, discharged per
implementation at M3:
- **checkable negatives:** none exist for the transcendental core's implemented classes (no
  certificate of "no solution"), so explicit `.no`s with `ImplSound` are used, as item 13 allows;
- **producers:** none inside implementations. The library oracle is deterministic code, not a
  producer.

## 8. Milestones, estimates (raw metric) and stop triggers

| milestone | content | estimate (Lean lines) |
|---|---|---|
| **M0** | ADR 0034's build: D1–D10, D12, D13, S1–S10, S15–S20 into `Risch/Spec/`, **linter warnings cleaned** (about 59 in the draft), `Test/Spec*.lean` | 900–1,400 |
| **M1** | E1–E3 into `Risch/Spec/Tower/`: D11, towers as levels, the classes; S21, S22, S13; sanity tests, including the "Pess holds" cases (§7.6) | 800–1,500 |
| **M2** | the trees and `Refines` for the P11b bodies (`stepLogW`, `stepExpR`, `paramPrimX0`, `coreG`, `expRounds`, `primRounds`, `intLimFrom`, `liFromParam`, `rdeFromParam`, `ippLoop3`): **raw per-body figure 210–255 × 10** | 2,100–2,550 |
| **M3** | a `LevelImpl` instance: `ImplSound`/`ImplExact`/`ImplDecides`(`C`) per implementation from the existing step lemmas; the end-to-end path test | 1,000–2,000 |
| **M4** | S23–S27 | 1,000–2,000 |
| **M5** | the corpus verdict run (§6), `Test/S1Verdicts.lean` | 200–400 |
| **total** | | **6,000–9,850** (ARCHITECTURE's S1 row: 5,000–10,000) |

**Stop triggers:**
1. any M2 body over 2× its existing spec, raw (the lead's metric);
2. S23 false on any corpus entry (a verdict difference);
3. §4.2 unresolved at M4 (amendment A not signed off, and the descent lemma not chosen instead);
4. a provenance body needing a change to be refined (a signed-off definition);
5. any M0 proof failing when moved into the library.

## Appendix A: `Draft.lean`

```lean
/-
ADR 0036 (S1) draft v1: the transcendental core over an abstract level. DRAFT, not for `main`.
Part 1 (verbatim from ADR 0034 v2.2, signed off): the S0 specification layer, namespace `Risch.S0`.
Part 2 (for sign-off here): D11 final (universe-polymorphic), towers as levels, the level's question
classes, the per-level implementation contract, the composed class and the specification program,
and the S1 statements. Proofs of the obligations (`LevelImpl`'s fields for the P11b bodies) are the
build's (sorry-free there); statements here marked `sorry` are goals.
-/
import Risch

open scoped Differential

namespace Risch.S0

/-- A question class with Spec-typed, checked answers. -/
structure Problems where
  Q : Type
  /-- The answer type: may carry a yes-certificate, a no-certificate, a basis, … -/
  A : Q → Type
  /-- What a (checked) answer claims, e.g. "the basis spans all solutions", "f is not elementary". -/
  Ok : (q : Q) → A q → Prop
  chk : (q : Q) → A q → Bool
  chk_sound : ∀ q a, chk q a = true → Ok q a
  /-- The assumption a program continues under when no checked answer is available. -/
  Pess : Q → Prop
  /-- Decidable equality of questions (review M2: executable reports and leaf sums need it). -/
  [decQ : DecidableEq Q]

attribute [instance] Problems.decQ

inductive Prog (P : Problems) (R : Type) where
  | ret : R → Prog P R
  | ask : (q : P.Q) → (Option (P.A q) → Prog P R) → Prog P R

variable {P P₀ P₁ P₂ : Problems} {R S : Type}

abbrev Strategy (P : Problems) := (q : P.Q) → Option (P.A q)

namespace Prog
def eval (σ : Strategy P) : Prog P R → R
  | ret r => r
  | ask q k => eval σ (k (σ q))
def path (σ : Strategy P) : Prog P R → List P.Q
  | ret _ => []
  | ask q k => q :: path σ (k (σ q))
def bind : Prog P R → (R → Prog P S) → Prog P S
  | ret r, f => f r
  | ask q k, f => ask q (fun o => bind (k o) f)
theorem eval_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).eval σ = (f (p.eval σ)).eval σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ q)
theorem path_bind (σ : Strategy P) (p : Prog P R) (f : R → Prog P S) :
    (p.bind f).path σ = p.path σ ++ (f (p.eval σ)).path σ := by
  induction p with
  | ret r => rfl
  | ask q k ih => simp [bind, path, eval, ih]
/-- Two strategies that agree on the path give the same path and result. -/
theorem eval_path_congr (σ τ : Strategy P) (p : Prog P R) (h : ∀ q ∈ p.path σ, σ q = τ q) :
    p.eval σ = p.eval τ ∧ p.path σ = p.path τ := by
  induction p with
  | ret r => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    have hq : σ q = τ q := h q (List.mem_cons_self ..)
    have := ih (σ q) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [eval, path, hq] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩
end Prog

def Checked (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.chk q a = true
def AdmissibleOn (σ : Strategy P) (qs : List P.Q) : Prop := ∀ q ∈ qs, σ q = none → P.Pess q

structure Spec (R : Type) where
  isNeg : R → Prop
  Ok : R → Prop

/-- Positive results rest on checked answers only; negative results also on the pessimistic
assumptions taken on the path. -/
def SoundProg (sp : Spec R) (p : Prog P R) : Prop :=
  (∀ σ : Strategy P, Checked σ → ¬ sp.isNeg (p.eval σ) → sp.Ok (p.eval σ)) ∧
  (∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → sp.Ok (p.eval σ))

/-! ### The driver: an untrusted oracle, re-checked -/

/-- An oracle proposes an answer or nothing; nothing it says is trusted. -/
abbrev Oracle (P : Problems) := (q : P.Q) → Option (P.A q)

def stratOf (O : Oracle P) : Strategy P := fun q =>
  match O q with
  | some a => if P.chk q a then some a else none
  | none => none

theorem stratOf_checked (O : Oracle P) : Checked (stratOf O) := by
  intro q a h
  unfold stratOf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Cited questions: on the path, with no checked answer. Computable (review L2). -/
def cited (O : Oracle P) (p : Prog P R) : List P.Q :=
  (p.path (stratOf O)).filter (fun q => (stratOf O q).isNone)

theorem mem_cited {O : Oracle P} {p : Prog P R} {q : P.Q} :
    q ∈ cited O p ↔ q ∈ p.path (stratOf O) ∧ stratOf O q = none := by
  simp [cited, Option.isNone_iff_eq_none]

/-- Positive answers hold, whatever the oracle. -/
theorem run_pos {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hneg : ¬ sp.isNeg (p.eval (stratOf O))) : sp.Ok (p.eval (stratOf O)) :=
  hp.1 _ (stratOf_checked O) hneg

/-- **The `unknown` meaning, with no trusted oracle** (review H2): if the pessimistic assumption
holds for every cited question, the run's result holds. With no cited question, this is plain
soundness: every negative answer then rests on checked no-certificates. -/
theorem run_sound_of_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (hc : ∀ q ∈ cited O p, P.Pess q) : sp.Ok (p.eval (stratOf O)) :=
  hp.2 _ (stratOf_checked O) (fun q hq hn => hc q (mem_cited.2 ⟨hq, hn⟩))

theorem run_sound_of_no_cited {sp : Spec R} {p : Prog P R} (hp : SoundProg sp p) (O : Oracle P)
    (h : cited O p = []) : sp.Ok (p.eval (stratOf O)) :=
  run_sound_of_cited hp O (by simp [h])

/-! ### H3: what `cited` depends on -/

/-- `cited` is a function of the program (computed from `f`) and of the *checked* answers on its
path: two oracles whose checked answers agree there cite the same questions. This is all rule 9c
gets without canonical witnesses: the cited questions may depend on which checked witness an
oracle chose (option (b), for sign-off). -/
theorem cited_congr (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q ∈ p.path (stratOf O), stratOf O q = stratOf O' q) : cited O p = cited O' p := by
  have := Prog.eval_path_congr _ _ p h
  unfold cited
  rw [← this.2]
  exact List.filter_congr (fun q hq => by rw [h q hq])

/-- Checked answers are canonical when the checker accepts at most one answer per question
(e.g. a reduced row-echelon basis, a normalized log part). -/
def Canonical (P : Problems) : Prop := ∀ q (a b : P.A q), P.chk q a = true → P.chk q b = true → a = b

/-- **Invariance (option (a))**: with canonical answers, `cited` depends only on the program and on
*which* questions each oracle answers, not on how. Rule 9c's "computed from `f`" then holds up to
the oracle's power, which is inherent (a stronger oracle answers more). -/
theorem cited_invariant (hcan : Canonical P) (O O' : Oracle P) (p : Prog P R)
    (h : ∀ q, (stratOf O q).isSome = (stratOf O' q).isSome) : cited O p = cited O' p := by
  apply cited_congr
  intro q _
  have h1 := stratOf_checked O q
  have h2 := stratOf_checked O' q
  cases hs : stratOf O q with
  | none =>
    cases hs' : stratOf O' q with
    | none => rfl
    | some b => have := h q; rw [hs, hs'] at this; cases this
  | some a =>
    cases hs' : stratOf O' q with
    | none => have := h q; rw [hs, hs'] at this; cases this
    | some b => rw [hcan q a b (h1 a hs) (h2 b hs')]

/-! ### Composition, with pass-through citation (lead, 2026-11-16; review M3's option) -/

/-- **D5a.** What an implementation of a level-1 question returns: a candidate answer (re-checked
by level 1's checker), an explicit `no` (justified only by `ImplSound`), or `open` (it cannot
decide). -/
inductive IOut (A : Type) where
  | ans (a : A)
  | no
  | open_

/-- An implementation of level 1's questions by programs over level 0. -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (IOut (P₁.A q))

/-- **D5b.** The composed class: level-0 questions (`inl`) and level-1 **pass-through** questions
(`inr`). A level-1 question is asked here when its implementation gives `open` or an answer that
fails level 1's checker; unanswered, it is cited. -/
abbrev Problems.plus (P₀ P₁ : Problems) : Problems where
  Q := P₀.Q ⊕ P₁.Q
  A := fun q => match q with | .inl q => P₀.A q | .inr q => P₁.A q
  Ok := fun q a => match q, a with | .inl q, a => P₀.Ok q a | .inr q, a => P₁.Ok q a
  chk := fun q a => match q, a with | .inl q, a => P₀.chk q a | .inr q, a => P₁.chk q a
  chk_sound := by
    intro q a h
    cases q with
    | inl q => exact P₀.chk_sound q a h
    | inr q => exact P₁.chk_sound q a h
  Pess := fun q => match q with | .inl q => P₀.Pess q | .inr q => P₁.Pess q

/-- A level-0 program, read over the composed class. -/
def Prog.mapL : Prog P₀ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => .ask (.inl q) (fun o => Prog.mapL (k o))

/-- The level-0 part of a composed strategy. -/
def Strategy.left (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₀ := fun q => σ (.inl q)

theorem eval_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).eval σ = p.eval σ.left := by
  induction p with
  | ret r => rfl
  | ask q k ih => exact ih (σ (.inl q))

theorem path_mapL (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₀ R) :
    (Prog.mapL (P₁ := P₁) p).path σ = (p.path σ.left).map Sum.inl := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    exact congrArg (List.cons (Sum.inl q)) (ih _)

/-- **D5c.** Flatten a level-1 program: run each question's implementation over level 0; on
`open`, or on an answer level 1's checker rejects, ask the question itself (pass-through). -/
def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog (Problems.plus P₀ P₁) R
  | .ret r => .ret r
  | .ask q k => (Prog.mapL (impl q)).bind fun o => match o with
    | .ans a => if P₁.chk q a then flatten impl (k (some a))
        else .ask (.inr q) (fun o' => flatten impl (k o'))
    | .no => flatten impl (k none)
    | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The level-1 strategy a composed strategy induces. -/
def lift (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) : Strategy P₁ := fun q =>
  match (impl q).eval σ.left with
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

/-- The continuation `flatten` runs after an implementation's output. -/
def cont (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    IOut (P₁.A q) → Prog (Problems.plus P₀ P₁) R
  | .ans a => if P₁.chk q a then flatten impl (k (some a))
      else .ask (.inr q) (fun o' => flatten impl (k o'))
  | .no => flatten impl (k none)
  | .open_ => .ask (.inr q) (fun o' => flatten impl (k o'))

/-- The lift's value from an implementation output. -/
def liftOut (q : P₁.Q) (σ : Strategy (Problems.plus P₀ P₁)) : IOut (P₁.A q) → Option (P₁.A q)
  | .ans a => if P₁.chk q a then some a else σ (.inr q)
  | .no => none
  | .open_ => σ (.inr q)

theorem flatten_ask (impl : Impl P₀ P₁) (q : P₁.Q) (k : Option (P₁.A q) → Prog P₁ R) :
    flatten impl (.ask q k) = (Prog.mapL (impl q)).bind (cont impl q k) := by
  simp only [flatten]
  first | rfl | (congr 1; funext o; cases o <;> rfl)

theorem lift_eq (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q) :
    lift impl σ q = liftOut q σ ((impl q).eval σ.left) := by
  unfold lift liftOut; cases (impl q).eval σ.left <;> rfl

/-- The key step: the continuation's run is the run of `k` at the lifted answer, and its path
contains `k`'s flattened path (plus `inr q` when the output is passed through). -/
theorem cont_eval_path (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (q : P₁.Q)
    (k : Option (P₁.A q) → Prog P₁ R) (o : IOut (P₁.A q)) :
    (cont impl q k o).eval σ = (flatten impl (k (liftOut q σ o))).eval σ ∧
    (flatten impl (k (liftOut q σ o))).path σ ⊆ (cont impl q k o).path σ ∧
    ((∀ a, o = .ans a → P₁.chk q a = false) → o ≠ .no → Sum.inr q ∈ (cont impl q k o).path σ) := by
  cases o with
  | ans a =>
    by_cases h : P₁.chk q a = true
    · simp only [cont, liftOut, h, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | trivial
      · first | exact List.Subset.refl _ | trivial
      · intro hr _; exact absurd (hr a rfl) (by simp [h])
    · simp only [cont, liftOut, h, Bool.false_eq_true, ↓reduceIte, Prog.path]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | trivial
      · first | exact List.subset_cons_self _ _ | trivial | simp
      · intro _ _; first | exact List.mem_cons_self .. | simp
  | no =>
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | trivial
    · first | exact List.Subset.refl _ | trivial | simp [cont, liftOut]
    · intro _ h; exact absurd rfl h
  | open_ =>
    simp only [cont, liftOut, Prog.path]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | trivial
    · first | exact List.subset_cons_self _ _ | trivial | simp
    · intro _ _; first | exact List.mem_cons_self .. | simp

theorem eval_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    (flatten impl p).eval σ = p.eval (lift impl σ) := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    rw [flatten_ask, Prog.eval_bind, eval_mapL, (cont_eval_path impl σ q k _).1]
    show _ = (k (lift impl σ q)).eval (lift impl σ)
    rw [lift_eq]
    exact ih _

/-- Every level-1 question on the lifted path had its implementation run (as `inl` questions) and,
when the lift is not a checked implementation answer, was itself asked (`inr q`). -/
theorem path_flatten (impl : Impl P₀ P₁) (σ : Strategy (Problems.plus P₀ P₁)) (p : Prog P₁ R) :
    ∀ q ∈ p.path (lift impl σ),
      ((impl q).path σ.left).map Sum.inl ⊆ (flatten impl p).path σ ∧
      ((∀ a, (impl q).eval σ.left = .ans a → P₁.chk q a = false) →
        (impl q).eval σ.left ≠ .no → Sum.inr q ∈ (flatten impl p).path σ) := by
  induction p with
  | ret r => intro q hq; cases hq
  | ask q₀ k ih =>
    intro q hq
    have hq' : q = q₀ ∨ q ∈ (k (lift impl σ q₀)).path (lift impl σ) := by
      simpa [Prog.path] using hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL]
    obtain ⟨-, hsub, hin⟩ := cont_eval_path impl σ q₀ k ((impl q₀).eval σ.left)
    rcases hq' with rfl | hq'
    · exact ⟨List.subset_append_left _ _, fun hr hn => List.mem_append_right _ (hin
        (fun a ha => hr a ha) hn)⟩
    · rw [lift_eq] at hq'
      obtain ⟨h1, h2⟩ := ih _ q hq'
      exact ⟨fun x hx => List.mem_append_right _ (hsub (h1 hx)),
        fun hr hn => List.mem_append_right _ (hsub (h2 hr hn))⟩

theorem lift_checked (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) :
    Checked (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **D5d.** Soundness of an implementation: under a checked, admissible level-0 strategy, an
explicit `no` is true. (`open` needs no justification: it is passed through and cited.) -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

/-- Admissibility lifts through a sound implementation, with pass-through questions. -/
theorem admissible_lift {impl : Impl P₀ P₁} (hi : ImplSound impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hadm : AdmissibleOn σ ((flatten impl p).path σ)) :
    AdmissibleOn (lift impl σ) (p.path (lift impl σ)) := by
  intro q hq hnone
  obtain ⟨h1, h2⟩ := path_flatten impl σ p q hq
  unfold lift at hnone
  cases he : (impl q).eval σ.left with
  | ans a =>
    rw [he] at hnone
    by_cases hc : P₁.chk q a = true
    · simp [hc] at hnone
    · simp [hc] at hnone
      exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb; simpa using hc)
        (by rw [he]; exact nofun)) hnone
  | no =>
    refine hi q σ.left (fun x b hb => hσ (.inl x) b hb) (fun x hx hn => ?_) he
    exact hadm (.inl x) (h1 (List.mem_map_of_mem hx)) hn
  | open_ =>
    rw [he] at hnone
    exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb) (by rw [he]; exact nofun)) hnone

/-- **S3.** Soundness composes through a sound implementation (pass-through included). -/
theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl hσ) hneg
  · rw [eval_flatten]
    exact hp.2 _ (lift_checked impl hσ) (admissible_lift hi hσ p hadm)

/-- **S4.** Implementations compose (the composed one runs over `plus (plus …)`). -/
theorem implSound_comp {i01 : Impl P₀ P₁} {i12 : Impl P₁ P₂} (h01 : ImplSound i01)
    (h12 : ImplSound i12) : ImplSound (fun q => flatten i01 (i12 q)) := by
  intro q σ hσ hadm hno
  rw [eval_flatten] at hno
  exact h12 q (lift i01 σ) (lift_checked i01 hσ) (admissible_lift h01 hσ (i12 q) hadm) hno

/-! ## D7: refinement of a concrete run by its tree -/

/-- **D7.** A concrete run (a function of the answers it receives) refines a tree when, under every
checked strategy admissible on the tree's path, they agree. Each S1 provenance body proves this
(the pilots' `eval_eq`); it closes the gap between the spec and the library run (review §10). -/
def Refines (p : Prog P R) (run : Strategy P → R) : Prop :=
  ∀ σ : Strategy P, Checked σ → AdmissibleOn σ (p.path σ) → p.eval σ = run σ

/-- **S15.** A refined run inherits the tree's soundness. -/
theorem refines_sound {sp : Spec R} {p : Prog P R} {run : Strategy P → R} (hr : Refines p run)
    (hp : SoundProg sp p) (σ : Strategy P) (hσ : Checked σ) (hadm : AdmissibleOn σ (p.path σ)) :
    sp.Ok (run σ) := by
  rw [← hr σ hσ hadm]; exact hp.2 σ hσ hadm

/-! ## D12: classes checked by recomputation (the S1 template; review H3) -/

/-- **D12.** A class whose checker recomputes a verified procedure `f` (positives AND negatives):
it accepts exactly `f q`. `hf` is the procedure's correctness. -/
def recomputeClass (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Problems where
  Q := Q
  A := A
  Ok := Ok
  chk := fun q a => decide (a = f q)
  chk_sound := by intro q a h; rw [of_decide_eq_true h]; exact hf q
  Pess := Pess

/-- **S16.** Recomputation classes are canonical (rule 9c (a) holds for them). -/
theorem recomputeClass_canonical (Q : Type) [DecidableEq Q] (A : Q → Type) [∀ q, DecidableEq (A q)]
    (f : (q : Q) → A q) (Ok : (q : Q) → A q → Prop) (hf : ∀ q, Ok q (f q)) (Pess : Q → Prop) :
    Canonical (recomputeClass Q A f Ok hf Pess) := by
  intro q a b ha hb
  simp only [recomputeClass, decide_eq_true_eq] at ha hb
  rw [ha, hb]

/-! ## D8: reports, answers and their meaning -/

/-- **D8a.** What a level's program returns: a certificate, an invalid-tower witness, or a negative
verdict. -/
inductive Res (Cert W : Type) where
  | pos (c : Cert)
  | invalid (w : W)
  | neg
  deriving DecidableEq

/-- **D8b.** The answer type of every level. `refused` is produced by front ends (a presentation
outside a class, a failed parse), never by `report`. -/
inductive Answer (Cert W Q Ref : Type) where
  | integral (c : Cert)
  | notElementary
  | invalidTower (w : W)
  | unknown (qs : List Q)
  | refused (r : Ref)
  deriving DecidableEq

/-- **D8c.** What a result claims, from the level's meanings: `IntHolds c` (F3: the certificate's
identity in the realization), `NotElem` (no elementary integral, any constants), and
`Invalid w` (review H2): the relation witness's **data-level** claim (as v1's
`rischV_invalidTower_iff`: the tower is not regular), stated without any realization. Irregular
towers CAN have realizations over an algebraically closed `C` (Appendix B's `irregular_real`). -/
def resSpec {Cert W : Type} (IntHolds : Cert → Prop) (NotElem : Prop) (Invalid : W → Prop) :
    Spec (Res Cert W) where
  isNeg := fun r => match r with | .neg => True | _ => False
  Ok := fun r => match r with
    | .pos c => IntHolds c
    | .invalid w => Invalid w
    | .neg => NotElem

/-- **D8d.** The report of a run: a negative verdict with cited questions is `unknown`. -/
def report {Cert W Ref : Type} (O : Oracle P) (p : Prog P (Res Cert W)) : Answer Cert W P.Q Ref :=
  match p.eval (stratOf O) with
  | .pos c => .integral c
  | .invalid w => .invalidTower w
  | .neg => if (cited O p).isEmpty then .notElementary else .unknown (cited O p)

/-- **D8e.** The meaning of an answer (`IntHolds`/`NotElem` in one realization; `Invalid` and
`Pess` realization-independent; `refused` claims nothing). -/
def Answer.Holds {Cert W Q Ref : Type} (IntHolds : Cert → Prop) (NotElem : Prop)
    (Invalid : W → Prop) (Pess : Q → Prop) : Answer Cert W Q Ref → Prop
  | .integral c => IntHolds c
  | .notElementary => NotElem
  | .invalidTower w => Invalid w
  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem
  | .refused _ => True

/-- **S7 (report soundness).** -/
theorem report_sound {Cert W Ref : Type} {IntHolds : Cert → Prop} {NotElem : Prop}
    {Invalid : W → Prop} {p : Prog P (Res Cert W)}
    (hp : SoundProg (resSpec IntHolds NotElem Invalid) p) (O : Oracle P) :
    (report (Ref := Ref) O p).Holds IntHolds NotElem Invalid P.Pess := by
  unfold report
  cases hr : p.eval (stratOf O) with
  | pos c =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | invalid w =>
    have := run_pos hp O (by rw [hr]; simp [resSpec])
    rw [hr] at this; exact this
  | neg =>
    by_cases he : (cited O p).isEmpty
    · simp only [he, ite_true, Answer.Holds]
      have := run_sound_of_cited hp O (by
        intro q hq; simp [List.isEmpty_iff.mp he] at hq)
      rw [hr] at this; exact this
    · simp only [he, Bool.false_eq_true, ite_false, Answer.Holds]
      intro hc
      have := run_sound_of_cited hp O hc
      rw [hr] at this; exact this

/-! ## D13: faithful pessimistic assumptions (review M7) -/

/-- **D13.** A yes/no class's pessimistic assumption is faithful when it is exactly "the question
has no positive answer" for a stated meaning `Holds`. Every stage ADR proves it per class, with a
question where `Pess` holds and one where it fails (Appendix B does so for the toy classes). -/
def PessFaithful (P : Problems) (Holds : P.Q → Prop) : Prop := ∀ q, P.Pess q ↔ ¬ Holds q

/-- **S17.** With faithful `Pess`, an `unknown`'s premise is exactly "every cited question is false". -/
theorem unknown_premise_faithful {P : Problems} {Holds : P.Q → Prop} (h : PessFaithful P Holds)
    (qs : List P.Q) : (∀ q ∈ qs, P.Pess q) ↔ ∀ q ∈ qs, ¬ Holds q :=
  ⟨fun hq q hm => (h q).1 (hq q hm), fun hq q hm => (h q).2 (hq q hm)⟩

/-! ## D9: completeness in the correct-answer form, and the `unknown`-iff (review H1) -/

/-- **D9a.** A strategy whose every answer is TRUE (semantic; not necessarily checkable). -/
def Correct (σ : Strategy P) : Prop := ∀ q a, σ q = some a → P.Ok q a

theorem checked_correct {σ : Strategy P} (h : Checked σ) : Correct σ :=
  fun q a hs => P.chk_sound q a (h q a hs)

/-- **D9b.** Answers every question on the program's own path (path-local; review H1). -/
def DecisiveOn (σ : Strategy P) (p : Prog P R) : Prop := ∀ q ∈ p.path σ, σ q ≠ none

/-- **D9c.** Completeness: under every correct strategy decisive on its path, `pos` iff the goal. -/
def CompleteProg {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → DecisiveOn σ p → (Goal ↔ ∃ c, p.eval σ = .pos c)

/-- **D9d.** Every question has a true answer (semantic completeness of the answer type: excluded
middle for yes/no classes, finite-dimensionality for basis classes). The hypothesis of S9. -/
def OkComplete (P : Problems) : Prop := ∀ q, ∃ a, P.Ok q a

/-- **S9 (non-vacuity).** With `OkComplete`, a correct strategy answering every question and
agreeing with every checked answer of the run exists. -/
theorem exists_decisive_correct (hok : OkComplete P) (O : Oracle P) :
    ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      ∀ q, stratOf O q ≠ none → τ q = stratOf O q := by
  classical
  refine ⟨fun q => match stratOf O q with
    | some a => some a
    | none => some (Classical.choose (hok q)), ?_, ?_, ?_⟩
  · intro q a h
    cases hs : stratOf O q with
    | none => simp only [hs] at h; cases h; exact Classical.choose_spec (hok q)
    | some b => simp only [hs] at h; cases h; exact P.chk_sound q _ (stratOf_checked O q _ hs)
  · intro q; cases hs : stratOf O q <;> simp [hs]
  · intro q hq
    cases hs : stratOf O q with
    | none => exact absurd hs hq
    | some b => simp [hs]

/-- **S8 (the generic `unknown`-iff, both forms; review H1, M6).** For a complete program over an
`OkComplete` class: the goal holds iff the program answers `pos` under EVERY correct strategy
decisive on its path (first form, the ∀-choice form of rule 9c (a′)), iff it does under SOME correct,
everywhere-decisive strategy that agrees with the run's checked answers ("the same run with the cited
questions answered truthfully"; second form). The first form's ← needs S9 (v1's sketch missed it). -/
theorem unknown_iff {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (hc : CompleteProg Goal p) (hok : OkComplete P) (O : Oracle P) :
    (Goal ↔ ∀ τ : Strategy P, Correct τ → DecisiveOn τ p → ∃ c, p.eval τ = .pos c) ∧
    (Goal ↔ ∃ τ : Strategy P, Correct τ ∧ (∀ q, τ q ≠ none) ∧
      (∀ q, stratOf O q ≠ none → τ q = stratOf O q) ∧ ∃ c, p.eval τ = .pos c) := by
  obtain ⟨τ₀, hc₀, hd₀, hag₀⟩ := exists_decisive_correct hok O
  have hd₀' : DecisiveOn τ₀ p := fun q _ => hd₀ q
  refine ⟨⟨fun hg τ hτ hd => (hc τ hτ hd).1 hg, fun h => (hc τ₀ hc₀ hd₀').2 (h τ₀ hc₀ hd₀')⟩,
    ⟨fun hg => ⟨τ₀, hc₀, hd₀, hag₀, (hc τ₀ hc₀ hd₀').1 hg⟩, ?_⟩⟩
  rintro ⟨τ, hτ, hd, -, hpos⟩
  exact (hc τ hτ (fun q _ => hd q)).2 hpos

/-! ## D5′: completeness through composition (review M3) -/

/-- **D5′.** An implementation is exact when, under every CORRECT lower strategy admissible on its
path, an explicit `no` is true. With pass-through, `open` and rejected answers need nothing: they
are asked as level-1 questions, which a correct strategy answers (or leaves to a true `Pess`). So an
implementation that never claims `no` is exact, and an internal class may check by recomputation
without losing completeness (a correct answer it rejects is passed through). -/
def ImplExact (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Correct σ → AdmissibleOn σ ((impl q).path σ) →
    (impl q).eval σ = .no → P₁.Pess q

theorem ImplExact.toSound {impl : Impl P₀ P₁} (h : ImplExact impl) : ImplSound impl :=
  fun q σ hσ hadm hn => h q σ (checked_correct hσ) hadm hn

/-- Completeness under exact strategies (correct answers; missing answers truthful). -/
def CompleteProgE {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Correct σ → AdmissibleOn σ (p.path σ) → (Goal ↔ ∃ c, p.eval σ = .pos c)

theorem completeE_toComplete {Cert W : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (h : CompleteProgE Goal p) : CompleteProg Goal p :=
  fun σ hσ hd => h σ hσ (fun q hq hn => absurd hn (hd q hq))

theorem lift_correct (impl : Impl P₀ P₁) {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Correct σ) :
    Correct (lift impl σ) := by
  intro q a h
  unfold lift at h
  cases he : (impl q).eval σ.left with
  | ans b =>
    rw [he] at h
    by_cases hc : P₁.chk q b = true
    · simp [hc] at h; subst h; exact P₁.chk_sound q _ hc
    · simp [hc] at h; exact hσ (.inr q) a h
  | no => rw [he] at h; cases h
  | open_ => rw [he] at h; exact hσ (.inr q) a h

/-- **S18 (`flatten_complete`).** Completeness composes through an exact implementation. -/
theorem flatten_complete {Cert W : Type} {Goal : Prop} {p : Prog P₁ (Res Cert W)}
    (hp : CompleteProgE Goal p) {impl : Impl P₀ P₁} (hi : ImplExact impl) :
    CompleteProgE Goal (flatten impl p) := by
  intro σ hσ hadm
  rw [eval_flatten]
  refine hp _ (lift_correct impl hσ) ?_
  intro q hq hnone
  obtain ⟨h1, h2⟩ := path_flatten impl σ p q hq
  unfold lift at hnone
  cases he : (impl q).eval σ.left with
  | ans a =>
    rw [he] at hnone
    by_cases hc : P₁.chk q a = true
    · simp [hc] at hnone
    · simp [hc] at hnone
      exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb; simpa using hc)
        (by rw [he]; exact nofun)) hnone
  | no =>
    refine hi q σ.left (fun x b hb => hσ (.inl x) b hb) (fun x hx hn => ?_) he
    exact hadm (.inl x) (h1 (List.mem_map_of_mem hx)) hn
  | open_ =>
    rw [he] at hnone
    exact hadm (.inr q) (h2 (fun b hb => by rw [he] at hb; cases hb) (by rw [he]; exact nofun)) hnone


/-- **D5″ (review of v2.1, H2).** An implementation DECIDES when, with the level below answered on
its path, it returns a checked answer or an explicit `no`. Without it, a do-nothing implementation
(always `open`) is `ImplExact` and its composition "complete" (S18), yet every run cites the level-1
question itself. Per-stage obligation beside `ImplExact` for any completeness, iff or never-`unknown`
claim. -/
def ImplDecides (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.chk q a = true) ∨ (impl q).eval σ = .no

/-- **S20 (`no_passthrough`; the reviewer's proof).** Under `ImplDecides`, if every level-0 question
on the composed path is answered, no level-1 question is passed through. Equivalently, an `unknown`
citing an internal question also cites an unanswered lower question. -/
theorem no_passthrough {impl : Impl P₀ P₁} (hd : ImplDecides impl)
    {σ : Strategy (Problems.plus P₀ P₁)} (hσ : Checked σ) (p : Prog P₁ R)
    (hall : ∀ x, Sum.inl x ∈ (flatten impl p).path σ → σ (.inl x) ≠ none) :
    ∀ q, Sum.inr q ∉ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q h; cases h
  | ask q₀ k ih =>
    intro q hq
    rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL] at hq
    have hdec : DecisiveOn σ.left (impl q₀) := by
      intro x hx
      apply hall x
      rw [flatten_ask, Prog.path_bind, path_mapL]
      exact List.mem_append_left _ (List.mem_map_of_mem hx)
    have hσl : Checked σ.left := fun x b hb => hσ (.inl x) b hb
    rcases hd q₀ σ.left hσl hdec with ⟨a, ha, hc⟩ | hno
    · rw [ha] at hq
      simp only [cont, hc, ↓reduceIte] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih (some a) (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, ha]
        simp only [cont, hc, ↓reduceIte]
        exact List.mem_append_right _ hx
    · rw [hno] at hq
      simp only [cont] at hq
      rcases List.mem_append.mp hq with h | h
      · simp at h
      · refine ih none (fun x hx => hall x ?_) q h
        rw [flatten_ask, Prog.path_bind, path_mapL, eval_mapL, hno]
        simp only [cont]
        exact List.mem_append_right _ hx

/-! ## D10: the leaf classes as one sum class, indexed by presentations (review M2) -/

/-- **D10.** The sum of a family of question classes indexed by a `Type` of data (presentations:
level presentations are data in `Type`, while `Lev : Type 1`, so indexing by levels fails). -/
def Problems.sum {ι : Type} [DecidableEq ι] (Ps : ι → Problems) : Problems where
  Q := Σ i, (Ps i).Q
  A := fun q => (Ps q.1).A q.2
  Ok := fun q a => (Ps q.1).Ok q.2 a
  chk := fun q a => (Ps q.1).chk q.2 a
  chk_sound := fun q a h => (Ps q.1).chk_sound q.2 a h
  Pess := fun q => (Ps q.1).Pess q.2

/-- **D10b.** A leaf family: presentations `Idx` (data), their classes, and a rank (transcendence
degree of the presentation's level). The spec program is defined by recursion on rank: every O0
call (a constant extension, `k(α)`, or `k′` from O0r) asks into a presentation of rank STRICTLY
below the asking level's, so the recursion terminates (review M2). -/
structure LeafFamily where
  Idx : Type
  [decIdx : DecidableEq Idx]
  cls : Idx → Problems
  rank : Idx → ℕ

def Prog.inj {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) :
    Prog (Ps i) R → Prog (Problems.sum Ps) R
  | .ret r => .ret r
  | .ask q k => .ask ⟨i, q⟩ (fun o => Prog.inj i (k o))

/-- **S10.** Injection into the sum preserves soundness. -/
theorem inj_sound {ι : Type} [DecidableEq ι] {Ps : ι → Problems} (i : ι) {sp : Spec R}
    {p : Prog (Ps i) R} (hp : SoundProg sp p) : SoundProg sp (Prog.inj i p) := by
  have he : ∀ (σ : Strategy (Problems.sum Ps)) (p : Prog (Ps i) R),
      (Prog.inj i p).eval σ = p.eval (fun q => σ ⟨i, q⟩) ∧
      (Prog.inj i p).path σ = (p.path (fun q => σ ⟨i, q⟩)).map (fun q => ⟨i, q⟩) := by
    intro σ p
    induction p with
    | ret r => exact ⟨rfl, rfl⟩
    | ask q k ih =>
      obtain ⟨h1, h2⟩ := ih (σ ⟨i, q⟩)
      exact ⟨h1, by simp only [Prog.inj, Prog.path]; rw [h2]; rfl⟩
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [(he σ p).1] at hneg ⊢
    exact hp.1 _ (fun q a h => hσ _ _ h) hneg
  · rw [(he σ p).1]
    refine hp.2 _ (fun q a h => hσ _ _ h) (fun q hq hn => ?_)
    exact hadm ⟨i, q⟩ (by rw [(he σ p).2]; exact List.mem_map_of_mem hq) hn

end Risch.S0


/-! # Part 2: S1 -/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

universe u

/-! ## E1: D11, final (sign-off moved here from ADR 0034; universe-polymorphic, review M1) -/

structure Lev where
  E : Type
  [fld : Field E]
  [deq : DecidableEq E]
  [cz : CharZero E]
  D : Derivation ℤ E E

attribute [instance] Lev.fld Lev.deq Lev.cz

/-- **E1a.** A realization of a level, in any universe (so that v1's `Realization` is an instance). -/
structure Real (k : Lev) (C L : Type u) [Field C] [Field L] [Differential L] [Algebra C L] where
  ρ : k.E →+* L
  deriv : ∀ a, ρ (k.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

structure DiffHom (C L L' : Type u) [Field C] [Field L] [Differential L] [Algebra C L] [Field L']
    [Differential L'] [Algebra C L'] where
  toAlgHom : L →ₐ[C] L'
  deriv : ∀ a, toAlgHom (a′) = (toAlgHom a)′

/-- **E1b.** Transport of a realization along a differential `C`-algebra map onto a field with the same
constants and generated by the image (uses `DiffHom.deriv`: P22's debt). -/
def Real.map {k : Lev} {C L L' : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    [Field L'] [Differential L'] [Algebra C L'] (R : Real k C L) (ι : DiffHom C L L')
    (hconst : ∀ z : L', z′ = 0 → z ∈ Set.range (algebraMap C L'))
    (hgen : IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ)) = ⊤) :
    Real k C L' where
  ρ := ι.toAlgHom.toRingHom.comp R.ρ
  deriv a := by
    show ι.toAlgHom (R.ρ (k.D a)) = (ι.toAlgHom (R.ρ a))′
    rw [R.deriv, ι.deriv]
  const c := by
    rw [← ι.toAlgHom.commutes c, ← ι.deriv, R.const c, map_zero]
  constants := hconst
  gen := hgen

inductive MonoKind (k : Lev) where
  | log (u : k.E) (hu : u ≠ 0)
  | exp (b : k.E)
  | general (η : Polynomial k.E)

structure MonoStep (k : Lev) where
  kind : MonoKind k
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  θ : up.E
  shape : match kind with
    | .log u _ => up.D θ = emb (k.D u / u)
    | .exp b => up.D θ = emb (k.D b) * θ
    | .general η => up.D θ = η.eval₂ emb θ
  transc : ∀ p : Polynomial k.E, p.eval₂ emb θ = 0 → p = 0
  gen : ∀ z : up.E, ∃ p q : Polynomial k.E, q.eval₂ emb θ ≠ 0 ∧ z = p.eval₂ emb θ / q.eval₂ emb θ

def MonoStep.Regular {k : Lev} (s : MonoStep k) : Prop :=
  ∀ a : s.up.E, s.up.D a = 0 → ∃ b : k.E, k.D b = 0 ∧ a = s.emb b

/-- **E1c (P21's debt).** A witness of a new constant refutes regularity. -/
theorem MonoStep.not_regular {k : Lev} (s : MonoStep k) (a : s.up.E) (ha : s.up.D a = 0)
    (hnew : ∀ b : k.E, k.D b = 0 → a ≠ s.emb b) : ¬ s.Regular := by
  intro h
  obtain ⟨b, hb, rfl⟩ := h a ha
  exact hnew b hb rfl

/-- **S13 (now with its hypothesis; proved in the build from ADR 0005's `MO`).** -/
theorem MonoStep.extends {k : Lev} (s : MonoStep k) (hreg : s.Regular) {C L : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type u) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (R' : Real s.up C L'), ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

/-! ## E2: towers as levels -/

/-- **E2a.** The level of a tower: `Lvl n` with the tower's derivation. -/
def towerLev {n : ℕ} (T : Tower n) : Lev := { E := Lvl n, D := T.D }

/-- **E2b.** v1's realizations ARE realizations of the tower's level (and back): S21. -/
def realOfRealization {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : Realization T C L) : Real (towerLev T) C L where
  ρ := R.ρ
  deriv := R.deriv
  const := R.const
  constants z hz := RingHom.mem_range.mp (R.constants z hz)
  gen := R.gen

def realizationOfReal {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : Real (towerLev T) C L) : Realization T C L where
  ρ := R.ρ
  deriv := R.deriv
  const := R.const
  constants z hz := RingHom.mem_range.mpr (R.constants z hz)
  gen := R.gen

/-- **S21.** The two are inverse: D11's `Real` specializes exactly to v1's `Realization`. -/
theorem realization_real_inverse {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] :
    (∀ R : Realization T C L, realizationOfReal (realOfRealization R) = R) ∧
    (∀ R : Real (towerLev T) C L, realOfRealization (realizationOfReal R) = R) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **S22 (goal).** A tower step is a monomial step, regular iff the tower is (given the tower below
is), and its realizations extend (S13). -/
theorem exists_towerMono {n : ℕ} (T : Tower n) (s : Step n) :
    ∃ m : MonoStep (towerLev T), m.up = towerLev (T.snoc s) ∧
      (IsRegularTower T → (m.Regular ↔ IsRegularTower (T.snoc s))) := by
  sorry

/-! ## E3: the level's question classes (ADR 0034 §6.1's O2, O3, O4, O5) -/

/-- **E3a.** The questions about level `n`: limited integration (O3), the Risch DE (O4, its `m = 1`
form; the parametric form is the build's), integration (O2), and the PLD leaf question (O5). -/
inductive LQ (n : ℕ) where
  | li (α η : Lvl n)
  | rde (g g' : Lvl n)
  | int (a : Lvl n)
  | pld (η α : Lvl n)
  deriving DecidableEq

/-- Their checkable answers. Implemented classes (`li`, `rde`, `int`) have POSITIVE answers only:
their negatives are explicit `.no`s of implementations (`ImplSound`, item 13). The leaf `pld` has
both (a negative is the library oracle's `no`, re-checked by recomputation, D12). -/
abbrev LA {n : ℕ} (T : Tower n) : LQ n → Type
  | .li _ _ => Lvl n × Lvl n
  | .rde _ _ => Lvl n
  | .int a => TowerIntegralCert T a
  | .pld _ _ => ExpLogDerivAns (Lvl n)

/-- **E3b. Positive meanings, stated in the tower's own data** (ADR 0034 §6.3: before any
completeness claim). They are exactly what the checkers decide; `checkTowerIntegral_sound_gen`
carries `int`'s to every realization. -/
def LOk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Prop
  | .li α η, (b, c) => T.D c = 0 ∧ α = T.D b + c * η
  | .rde g g', y => T.D y + g * y = g'
  | .int a, c => checkTowerIntegral T a c = true
  | .pld η α, .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
  | .pld η α, .no => IsRegularTower T →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α)
  | .pld _ _, .undecided => False

def LChk {n : ℕ} (T : Tower n) : (q : LQ n) → LA T q → Bool
  | .li α η, (b, c) => decide (T.D c = 0 ∧ α = T.D b + c * η)
  | .rde g g', y => decide (T.D y + g * y = g')
  | .int a, c => checkTowerIntegral T a c
  | .pld η α, .yes m z => decide (z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z)
  | .pld η α, .no => match combFam T η α with | .no => true | _ => false
  | .pld _ _, .undecided => false

/-- **E3c. Pessimistic assumptions, realization-independent** (ADR 0034 §6.3, item 13). The
implemented classes use the STATED ALTERNATIVE to the descent lemma: closed statements over every
model `MO C n` (no realization appears). `pld` is in the tower's own data. -/
def LPess {n : ℕ} (T : Tower n) : LQ n → Prop
  | .li α η => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n η
  | .rde g g' => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g'
  | .int a => ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C],
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)
  | .pld η α => letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsExpLogDerivElt η α

/-- **E3d.** The level's question class. -/
def levelClass {n : ℕ} (T : Tower n) : Problems where
  Q := LQ n
  A := LA T
  Ok := LOk T
  chk := LChk T
  chk_sound := by
    intro q a h
    cases q with
    | li α η =>
      obtain ⟨b, c⟩ := a
      simp only [LChk, decide_eq_true_eq] at h; exact h
    | rde g g' => simp only [LChk, decide_eq_true_eq] at h; exact h
    | int x => exact h
    | pld η α =>
      cases a with
      | yes m z => simp only [LChk, decide_eq_true_eq] at h; exact h
      | no =>
        intro hreg hη
        have hc := combFam_correct T hreg η α hη
        dsimp only at hc
        cases hcf : combFam T η α with
        | no => rw [hcf] at hc; exact hc
        | yes m z => simp [LChk, hcf] at h
        | undecided => simp [LChk, hcf] at h
      | undecided => cases h
  Pess := LPess.{u} T

/-! ## E4: the per-level implementation contract (what the build provides) -/

/-- The empty class (below level 0). -/
def emptyClass : Problems where
  Q := Empty
  A := fun e => e.elim
  Ok := fun e => e.elim
  chk := fun e => e.elim
  chk_sound := fun e => e.elim
  Pess := fun e => e.elim

/-- **E4a. `LevelImpl`.** For every regular tower step `T.snoc s`, an implementation of the step's
level questions by programs over the level below; and of level 0's by computation. The fields
are S1's per-implementation obligations (ADR 0034 §6.3, CLAUDE.md item 13). `pld` questions are
always `open` (passed through to the oracle): they are the leaves. The bodies are the P11b
provenance trees (`stepLogW`, `stepExpR`, `paramPrimX0`, …; the pilots' `stepLogWProg`,
`stepExpRProg` are two), each with its `Refines` lemma against the library body. -/
structure LevelImpl where
  base : Impl emptyClass (levelClass.{u} Tower.base)
  step : ∀ {n : ℕ} (T : Tower n) (s : Step n), Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  base_sound : ImplSound base
  step_sound : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplSound (step T s)
  base_exact : ImplExact base
  step_exact : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) → ImplExact (step T s)
  base_decides : ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, (base q).eval σ ≠ .open_
  step_decides : ∀ {n} (T : Tower n) (s : Step n), IsRegularTower (T.snoc s) →
      ∀ q, (∀ η α, q ≠ LQ.pld η α) → ∀ σ, Checked σ → DecisiveOn σ (step T s q) →
        (∃ a, (step T s q).eval σ = .ans a ∧ (levelClass.{u} (T.snoc s)).chk q a = true) ∨
          (step T s q).eval σ = .no
  pld_open : ∀ {n} (T : Tower n) (s : Step n) η α σ, (step T s (LQ.pld η α)).eval σ = .open_

/-! ## E5: the composed class and the specification program -/

/-- **E5a.** Everything below level `n`: every lower level's class, nested by `Problems.plus`. -/
def CompBelow : {n : ℕ} → Tower n → Problems
  | 0, .base => emptyClass
  | _, .snoc T _ => Problems.plus (CompBelow T) (levelClass.{u} T)

/-- **E5b.** The composed implementation of a level's questions over everything below
(S0's `flatten`, iterated; `implSound_comp` and `flatten_complete` compose its obligations). -/
def implComp (L : LevelImpl.{u}) : {n : ℕ} → (T : Tower n) → Impl (CompBelow.{u} T) (levelClass.{u} T)
  | 0, .base => L.base
  | _, .snoc T s => fun q => flatten (implComp L T) (L.step T s q)

/-- **E5c. The composed class** of `T` (ADR 0034 §4.1's `Comp T`): citations range over it. -/
abbrev Comp {n : ℕ} (T : Tower n) : Problems := Problems.plus (CompBelow.{u} T) (levelClass.{u} T)

/-- **E5d. The specification program** for `∫ f` on `T`: the tower check (data-level
`invalidTower`), then the level question `int f`, flattened through every level below. -/
def spec (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Prog (Comp.{u} T) (Res (TowerIntegralCert T f) (TowerRelation T)) :=
  match checkTower T with
  | .relation w => .ret (.invalid w)
  | _ => flatten (implComp L T) (.ask (LQ.int f) fun o => match o with
      | some c => .ret (.pos c)
      | none => .ret .neg)

/-- **E5e. The library oracle:** the deterministic `combFam` answers `pld` questions (the leaves);
nothing else is asked of an oracle (every other question is implemented). -/
def levelOracle {n : ℕ} (T : Tower n) : Oracle (levelClass.{u} T) := fun q => match q with
  | .pld η α => some (combFam T η α)
  | _ => none

def oracleBelow : {n : ℕ} → (T : Tower n) → Oracle (CompBelow.{u} T)
  | 0, .base => fun e => e.elim
  | _, .snoc T _ => fun q => match q with
    | .inl q => oracleBelow T q
    | .inr q => levelOracle T q

def libOracle {n : ℕ} (T : Tower n) : Oracle (Comp.{u} T) := fun q => match q with
  | .inl q => oracleBelow T q
  | .inr q => levelOracle T q

/-- **E5f. The S1 integrator:** S0's report of the specification program under the library oracle. -/
def integrateS1 (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    Answer (TowerIntegralCert T f) (TowerRelation T) (Comp.{u} T).Q Unit :=
  report (libOracle T) (spec L T f)

/-! ## E6: S1's statements (goals for the build) -/

/-- Verdicts, to compare runs whose certificates may differ (ADR 0034 §2.1–2.5's decision). -/
def verdictA {Cert W Q R : Type} : Answer Cert W Q R → Option Bool
  | .integral _ => some true
  | .notElementary => some false
  | _ => none

def verdictR {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Option Bool
  | .integral _ _ => some true
  | .notElementary => some false
  | _ => none

/-- **S23 (goal; `risch` as an instance, equal on verdicts).** On a regular tower, the S1 integrator
and v1's `risch` give the same verdict. Through `runUW`'s dispatch this covers P10 (`runX`, log
towers) and P11a (`runUcoreWith`) behind verdict equalities: both are decision procedures there. -/
theorem integrateS1_verdict_eq (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (f : Lvl n) : verdictA (integrateS1 L T f) = verdictR (risch T f) := by
  sorry

/-- **S24 (goal; soundness).** Every answer holds in every realization: `integral` as its
certificate's identity, `notElementary` as non-elementarity with any constants, `invalidTower` as
the data-level `¬ IsRegularTower T`, `unknown` through the cited questions' `Pess`. -/
theorem integrateS1_sound (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) {C L' : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (integrateS1 L T f).Holds (fun c => checkTowerIntegral T f c = true)
      (¬ HasElementaryIntegralAnyConstants L' (R.ρ f)) (fun _ => ¬ IsRegularTower T)
      (Comp.{u} T).Pess := by
  sorry

/-- **S25 (goal; ADR 0034's S14 instantiated: `integrate_unknown_iff` for S1).** -/
theorem integrateS1_unknown_iff (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n)
    {qs : List (Comp.{u} T).Q} (h : integrateS1 L T f = .unknown qs) {C L' : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Field L'] [Differential L'] [Algebra C L']
    (R : Real (towerLev T) C L') :
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∀ τ : Strategy (Comp.{u} T), Correct τ → DecisiveOn τ (spec L T f) →
        ∃ c, (spec L T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L' (R.ρ f) ↔
      ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q) ∧
        ∃ c, (spec L T f).eval τ = .pos c) := by
  sorry

/-- **S26 (goal; never `unknown`, v1's `risch_ne_unknown` carried over).** With `ImplDecides`
(`step_decides`) and the library oracle deciding every `pld` question it is asked (`combFam`, K1-H),
nothing is cited. -/
theorem integrateS1_ne_unknown (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n) :
    ∀ qs, integrateS1 L T f ≠ .unknown qs := by
  sorry

/-! ## E3e: statement-level controls (moved from the tests: the failure-site table cites them) -/

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide

/-- Checker soundness, as a named lemma (`levelClass`'s field). -/
theorem LChk_sound {n : ℕ} (T : Tower n) (q : LQ n) (a : LA T q) (h : LChk T q a = true) :
    LOk T q a :=
  (levelClass.{0} T).chk_sound q a h

/-- `Real.map`'s embedding is the composite (P22's debt: its `deriv` field uses `DiffHom.deriv`). -/
theorem Real.map_ρ {k : Lev} {C L L' : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    [Field L'] [Differential L'] [Algebra C L'] (R : Real k C L) (ι : DiffHom C L L') (h1 h2) :
    (R.map ι h1 h2).ρ = ι.toAlgHom.toRingHom.comp R.ρ := rfl

/-- **Pess fails** where a solution exists (item 13: a question where `Pess` fails). -/
theorem rde_pess_fails : ¬ LPess.{0} Tower.base (.rde 0 1) := by
  intro h
  apply h (AlgebraicClosure ℚ)
  letI : Differential (MO (AlgebraicClosure ℚ) 0) := ⟨MD (AlgebraicClosure ℚ) Tower.base⟩
  refine ⟨emb (AlgebraicClosure ℚ) 0 x0, ?_⟩
  show MD _ Tower.base (emb _ 0 x0) + _ = _
  rw [← emb_D, Tower.D_base_x]; simp

theorem pld_pess_fails : ¬ LPess.{0} Tower.base (.pld 1 1) := by
  intro h
  apply h
  exact ⟨1, 1, one_ne_zero, by simp⟩

/-- **Realization control:** no realization of level 0 sends `x` to a constant (`deriv`). -/
theorem real_x_not_const {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
    (R : Real (towerLev Tower.base) C L) : (R.ρ x0)′ = 1 := by
  have h := R.deriv x0
  have hx : (towerLev Tower.base).D x0 = 1 := Tower.D_base_x
  rw [hx, map_one] at h
  exact h.symm


/-! ## E7: decisiveness in the correct-answer form, and non-vacuity from leaves (S1 finding) -/

/-- **E7a.** ADR 0034's `ImplDecides` quantifies over CHECKED lower strategies. The iff's
strategies are only CORRECT (a correct leaf `no` may fail the recomputing checker), so S1 needs
decisiveness over correct strategies too. -/
def ImplDecidesC {P₀ P₁ : Problems} (impl : Impl P₀ P₁) (leaf : P₁.Q → Prop) : Prop :=
  ∀ q, ¬ leaf q → ∀ σ : Strategy P₀, Correct σ → DecisiveOn σ (impl q) →
    (∃ a, (impl q).eval σ = .ans a ∧ P₁.Ok q a) ∨ (impl q).eval σ = .no

/-- **S27 (goal; S1's route to S9's non-vacuity).** If every LEAF (`pld`) question has a true answer
and every implementation decides over correct strategies, a correct strategy decisive on the
specification program's path exists, agreeing with the library oracle's checked answers. No
`OkComplete` is needed for the implemented classes (whose answers are positive-only, so it would
need the descent lemma). -/
theorem exists_decisive_correct_leaves (L : LevelImpl.{u}) {n : ℕ} (T : Tower n) (f : Lvl n)
    (hleaf : ∀ {m} (T' : Tower m) η α, ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a) :
    ∃ τ : Strategy (Comp.{u} T), Correct τ ∧ DecisiveOn τ (spec L T f) ∧
      ∀ q, stratOf (libOracle T) q ≠ none → τ q = stratOf (libOracle T) q := by
  sorry

/-- The leaf hypothesis of S27 holds: every `pld` question has a true answer (excluded middle). -/
theorem pld_okComplete {m : ℕ} (T' : Tower m) (η α : Lvl m) :
    ∃ a, (levelClass.{u} T').Ok (LQ.pld η α) a := by
  classical
  letI : Differential (Lvl m) := ⟨T'.D⟩
  by_cases h : IsExpLogDerivElt η α
  · obtain ⟨k, z, hz, he⟩ := h
    exact ⟨.yes k z, hz, he⟩
  · exact ⟨.no, fun _ _ => h⟩

end Risch.S1
```

## Appendix B: `Tests.lean`

```lean
/-! # S1 tests (Appendix B): sanity tests, controls, and the "Pess fails" cases -/
namespace Risch.S1.T
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.B1
open scoped Differential


/-- `ℚ(x)(log x)` and `ℚ(x)(eˣ)`. -/
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)

-- E2 sanity (towers as levels): `x′ = 1`, constants have derivative 0, `(log x)′ = 1/x`, `(eˣ)′ = eˣ`
#guard (towerLev Tower.base).D x0 == 1
#guard (towerLev Tower.base).D (5 : Lvl 0) == 0
#guard (towerLev Tlog).D (LvlK.t 0) == LvlK.up (1 / x0)
#guard (towerLev Texp).D (LvlK.t 0) == LvlK.t 0
-- a non-constant: `x` is not a constant of level 0
#guard (towerLev Tower.base).D x0 != 0

-- E3 checkers: honest positives accepted, wrong positives rejected (item 12/13 controls)
#guard LChk Tower.base (.rde 0 1) (x0 : Lvl 0)                      -- y = x solves y′ = 1
#guard !LChk Tower.base (.rde 0 1) (1 : Lvl 0)                     -- y = 1 does not
#guard LChk Tower.base (.rde 1 (x0 + 1)) (x0 : Lvl 0)               -- y = x solves y′ + y = x + 1
#guard !LChk Tower.base (.rde 1 1) (x0 : Lvl 0)                     -- but not y′ + y = 1 (g matters)
#guard LChk Tower.base (.li 1 0) ((x0, 0) : Lvl 0 × Lvl 0)         -- 1 = (x)′ + 0·0
#guard !LChk Tower.base (.li 1 0) ((0, 0) : Lvl 0 × Lvl 0)
#guard !LChk Tower.base (.li 1 1) ((0, x0) : Lvl 0 × Lvl 0)         -- c = x is not a constant
#guard !LChk Tower.base (.li x0 1) ((0, x0) : Lvl 0 × Lvl 0)        -- x = 0′ + x·1 holds, but c = x is not constant
#guard LChk Tower.base (.int 1) ({ v := x0, logs := [], roots := [] } : TowerIntegralCert _ _)
#guard !LChk Tower.base (.int 1) ({ v := 1, logs := [], roots := [] } : TowerIntegralCert _ _)
#guard LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 1)          -- 1 = 1·1 + (1)′/1
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 2 1)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.undecided
#guard !LChk Tower.base (.pld 1 1) (ExpLogDerivAns.yes 1 0)          -- `z = 0` rejected (the identity alone holds)
#guard !LChk Tower.base (.pld 1 1) ExpLogDerivAns.no                 -- a `no` the oracle did not give (it says yes 1)
#guard LChk Tower.base (.int 0) ({ v := 0, logs := [], roots := [] } : TowerIntegralCert _ _)
#guard !LChk Tower.base (.int 1) ({ v := x0, logs := [((1 : ℚ), (0 : Lvl 0))], roots := [] } : TowerIntegralCert _ _)  -- a zero log argument

/-- **Irregular control (ADR 0034's `irregular_real`, at D11's final universe-polymorphic `Real`):**
an irregular level has a realization; `invalidTower` stays data-level. -/
noncomputable def kConst : Lev :=
  letI : DecidableEq (RatFunc ℚ) := Classical.decEq _
  { E := RatFunc ℚ, D := 0 }

abbrev C0 := AlgebraicClosure (RatFunc ℚ)

theorem irregular_real :
    letI : Differential C0 := ⟨0⟩
    Nonempty (Real kConst C0 C0) ∧
      ∃ a : kConst.E, kConst.D a = 0 ∧ ∀ q : ℚ, a ≠ RatFunc.C q := by
  letI : Differential C0 := ⟨0⟩
  refine ⟨⟨Real.mk (algebraMap (RatFunc ℚ) C0) ?_ ?_ ?_ ?_⟩, ⟨RatFunc.X, rfl, fun q h => ?_⟩⟩
  · intro a
    change algebraMap (RatFunc ℚ) C0 0 = 0
    exact map_zero _
  · intro c; rfl
  · intro z _; exact ⟨z, rfl⟩
  · refine eq_top_iff.mpr (fun x _ => ?_)
    exact IntermediateField.algebraMap_mem _ x
  · have := congrArg RatFunc.intDegree h
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact one_ne_zero this

end Risch.S1.T
```
