# ADR 0034: S0 of the integrator architecture — the specification layer

**Status:** **draft v1, for the lead's review brief** (2026-11-15). Not signed off. Branch
`adr34-s0` (`~/scratch/wt-adr34`).
- **Number reservation (rule 14b):** on `main` as `4181f30` (documentation-only, pushed under the gate
  lock after the gate of `ca19a36`; 2026-11-15).
- **Draft files** (Lean, outside the repo, as for ADRs 0029–0032): `~/scratch/adr34/Draft.lean`
  (Appendix A) and `Tests.lean` (Appendix B). The mutation spec is
  `notes/decisions/0034-mutants.json`.

**Sources:**
- the architecture spike, `notes/research/integrator-architecture/ARCHITECTURE.md` v2.1 (branch
  `spike/integrator-architecture`);
- its independent review and resolutions, `notes/reviews/2026-11-15-arch-spike.md`;
- the rule-9c audit, `audit/AUDIT-9C.md` on the spike branch.

*Our reading* marks this ADR's interpretation; *unverified* marks a citation not checked against
a source. Page numbers are printed ones.

## 1. Context and the lead's instruction

**The lead's decisions on ARCHITECTURE.md v2** (2026-11-15):
1. **Rule 9c:** option (b) as the general rule. Canonical witnesses are required for
   completeness and `unknown`-iff statements. The amendment is awaiting sign-off, after the audit
   (§9).
2. **`integrate_unknown_iff` is a headline goal,** planned with canonical witnesses from the
   start, and not blocking early stages.
3. **ADR 0032's item 1** is deferred to one amendment at S3/S4.
4. **The 2.2× pilot overrun does not block S0.**
5. **GAP-2's plan is agreed:** C1 by the isotrivial reduction, C2 by lemma S and the dovetail,
   lemma I second.

**The instruction for this ADR:**
> Draft the S0 ADR (reserve the number, rule 14b), including: the Frac/Lvl instance diamond (fix
> it, or make named continuations the documented standard), with stepExpR measured against the
> 2× trigger; integrate_unknown_iff stated precisely; S5's scoping (classifying the 16 Rubi
> entries, the isotrivial reduction, lemma S) allowed to run in parallel with S1; an
> analytic-model track noted in §4 for the top-level theorem's faithful reading; early source
> checks for lemma I and the Néron/Silverman specialization theorems. Full checklist; stop for my
> review brief.

## 2. Decision (what S0 is, and is not)

**S0 signs off the specification layer** that every later stage (S1–S7) instantiates:
- **question classes** with Spec-typed, checked answers;
- **runs as decision trees**, with their meaning;
- **the driver**: re-checking, citing, reporting;
- **composition** of levels;
- **the answer type** and its meaning;
- **completeness and the generic `unknown`-iff** in the ∀-choice form;
- **the leaf-class sum**;
- **the shapes of a level, its realizations, and its two step kinds,** with their non-vacuity
  statements.

**S0 does not:**
- change any library file;
- define the concrete question classes of the transcendental levels: that is S1, from the two
  pilots' templates (§6);
- define the curve-level classes: that is S3–S6.

**The proof convention for refinement** (§5) is part of S0's decision. It is a documented
standard, not a definition change.

**Why a separate S0:**
- the spike's review found the composition claims unproved for the interface's real answer
  shapes (H2), and the rule-9c status unstated (H3);
- S0 proves the composition for those shapes once, states the iff schema once, and fixes the
  conventions every stage's ADR will cite.

## 3. Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| D1 | `Problems` | a question class: `Q`, Spec-typed answers `A q`, meaning `Ok q a`, checker `chk` with `chk_sound`, pessimistic assumption `Pess q` | every later class is an instance; `Pess` is the meaning of an `unknown` |
| D2 | `Prog`, `Prog.eval`, `Prog.path`, `Prog.bind` | runs as decision trees; a program sees `some a` (a checked answer) or `none` | the spec every concrete run refines |
| D3 | `Strategy`, `Checked`, `AdmissibleOn`, `Spec`, `SoundProg` | what a program's soundness means: positives under any checked strategy, negatives also under the pessimistic assumptions on the path | the soundness notion every stage proves |
| D4 | `Oracle`, `stratOf`, `cited` | the driver: proposed answers re-checked; cited = path questions with no checked answer (computable) | trust: no oracle is trusted |
| D5 | `recheck`, `Impl`, `ImplSound`, `flatten`, `lift` | composition: level 1's questions answered by programs over level 0, re-checked | the contract between levels |
| D6 | `Canonical` | a checker accepting at most one answer per question | rule 9c (a) |
| D7 | `Prog.eval_ask` (lemma), and the refinement form `eval σ prog = run (callbacks σ)` under `Checked` and `AdmissibleOn` | how a concrete run refines its tree (the pilots' `eval_eq`) | the S1 obligation per provenance body |
| D8 | `Res`, `Answer`, `resSpec`, `report`, `Answer.Holds` | results; the answer type (`integral`, `notElementary`, `invalidTower`, `unknown`, `refused`); the report; the meaning per realization | the headline answer type and its meaning |
| D9 | `Decisive`, `CompleteProg` | every question answered; completeness under every checked, decisive strategy (∀-choice) | rule 9c (a′); the `unknown`-iff |
| D10 | `Problems.sum`, `Prog.inj` | the leaf classes of all levels as one class | the type of a top-level citation |
| D11 | `Lev`, `Real`, `DiffHom`, `AlgStep`, `MonoKind`, `MonoStep` | a level (executable field, derivation as a value); a realization; a differential `C`-algebra map; an algebraic step (a presentation); a monomial step with its regularity | the trusted semantics of every level |

**Notes on D1–D11:**
- **D1's `Ok` for positive answers** may be `True` when the positive answer is re-checked
  downstream: `ippLoop3` re-checks a `sol`, and `checkTowerIntegral` checks an `int` at the top.
  This is what `stepLogW_sound`/`stepExpR_sound` state today. It is a stand-in (checklist item 6)
  until S1 states the positive side per class.
- **`Problems.chk_sound` is a structure field.** An unsound checker does not type-check, so no
  mutant can make a checker unsound at run time (§7.8).
- **D11's `Real`** is the common shape of `Realization`, `HypRealization`, `GReal` and
  `OrigRealizationK`. S1 proves `Realization T C L ≃ Real (towerLev T) C L`; S3 does the same for
  the curve realizations. *Those equivalences are statements of S1/S3, not of S0.*

## 4. Statements for sign-off (Appendix A)

| # | name | statement | status |
|---|---|---|---|
| S1 | `run_pos` | positive results of a sound program hold, whatever the oracle | proved |
| S2 | `run_sound_of_cited` | if `Pess` holds for every cited question, the result holds. **No oracle soundness is assumed** | proved |
| S3 | `flatten_sound` | a sound level-1 program, flattened through an `ImplSound` implementation, is a sound level-0 program | proved |
| S4 | `implSound_comp` | implementations compose | proved |
| S5 | `cited_congr` | cited questions are a function of the program and of the checked answers on its path (rule 9c (b)) | proved |
| S6 | `cited_invariant` | with a canonical checker, cited questions depend only on which questions were answered (rule 9c (a)) | proved |
| S7 | `report_sound` | every answer of a sound program holds (`unknown`: if every cited question's `Pess` holds, not elementary) | proved |
| S8 | `unknown_iff` | for a complete program (D9), after a run reports `unknown`, the goal holds iff the program answers `pos` under any checked, decisive strategy | proved |
| S9 | `exists_decisive` | non-vacuity of S8: with checker completeness, a checked, decisive strategy agreeing with every checked answer of the run exists | proved |
| S10 | `inj_sound` | injection into the leaf sum preserves soundness | proved |
| S11 | `AlgStep.realize_branch` | every root, in every differential extension it generates, gives a realization of the algebraic step | statement (`sorry`); proof in S3 |
| S12 | `AlgStep.exists_branch` | some root exists in a differential extension | statement; proof in S3 |
| S13 | `MonoStep.extends` | a regular monomial step extends every realization | statement; proof in S1 |
| S14 | `integrate_unknown_iff` (§4.1) | the headline goal | **a goal, stated precisely; not in the draft** (it needs S1's `integrate`) |

**Axioms** (`#print axioms` on the draft, 2026-11-15):

| statements | axioms |
|---|---|
| S1 `run_pos`, S8 `unknown_iff` | none |
| S2, S3, S4, S5, S6, S7 | `[propext]` |
| S9 `exists_decisive` | `[propext, Classical.choice]` |
| S10 `inj_sound` | `[propext, Quot.sound]` |

S11–S13 contain `sorry`, by design.

### 4.1 `integrate_unknown_iff`, stated precisely (S14; the lead's decision 2)

Let `T : ETower` (S7's tower type), `f : T.top.E`, and:
- `spec T f : Prog (Leaves T) (Res Cert W)`: the specification program, whose leaf sum `Leaves T`
  includes O0's on-demand levels (D10);
- `integrate T f := report libOracle (spec T f)`: the library's run, whose oracle is the verified
  procedures of all levels, refined per S1 (D7).

```lean
theorem integrate_unknown_iff (T : ETower) (f : T.top.E) {qs : List (Leaves T).Q}
    (h : integrate T f = .unknown qs) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Real T.top C L) :
    (HasElementaryIntegralAnyConstants L (R.ρ f) ↔
      ∀ τ : Strategy (Leaves T), Checked τ → Decisive τ → ∃ c, (spec T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L (R.ρ f) ↔
      ∃ τ : Strategy (Leaves T), Checked τ ∧ Decisive τ ∧
        (∀ q, stratOf libOracle q ≠ none → τ q = stratOf libOracle q) ∧
        ∃ c, (spec T f).eval τ = .pos c)
```

**Reading.**
- *First form (∀-choice):* `f` is elementary iff the specification program, with **its questions
  answered by any choice of checked answers**, answers `integral`.
- *Second form:* `f` is elementary iff **the same run with the cited questions answered** by some
  checked answers answers `integral`. That is `risch_unknown_iff`'s reading ("the same run, with
  every such question answered truthfully").

**What it requires** (the obligations S0 fixes):
1. **`CompleteProg (HasElementaryIntegralAnyConstants L (R.ρ f)) (spec T f)` for every `R`**:
   per-level completeness, composed through the levels. S1 provides it for the transcendental
   levels: `runUW_int_iff_of_correct`, proved in scratch for every correct, decisive oracle
   (`audit/IffInvariance.lean`).
2. **Checker completeness of every leaf class** (`∀ q, ∃ a, chk q a = true`): the hypothesis of
   S9, so the second form is not vacuous.
   - For a leaf class whose checker is incomplete (e.g. GAP-1 with no bound, or a torsion class
     with a missing certificate type), S9 does not apply. **The iff is then stated only on the
     sub-class of towers whose leaf classes are checker-complete,** a decidable predicate as in
     review M5.7.
3. **The ∀-choice form satisfies rule 9c (a′)** (§9). Canonical checkers (a) are additionally
   used where cheap, so that the *cited set* is witness-independent too (S6). S1's classes that
   recompute verified procedures are canonical by construction (§6).
4. **`Leaves T` is realization-independent:** every leaf class's `Pess` and `Ok` are stated in
   the tower's own data (ARCHITECTURE.md §3).

**Derivation sketch:** `integrate_unknown_iff` = S8 (first form) plus S9 (second form) plus
obligation 1, instantiated at `p := spec T f`. Nothing else is needed; this ADR proves S8 and S9
generically.

## 5. The Frac/Lvl instance diamond: findings and the standard

**What the pilot hit.** In the first pilot, rewriting (`rw`/`simp`) failed on goals containing
`stepLogW`'s body, with "not type-correct under the implicit transparency":
- `Lvl (n + 1)` is `Frac (Lvl n)` only through the structurally recursive `levelDataK`;
- `Derivation ℤ (Lvl n) (Lvl n)`'s `Module ℤ` instance path differs (the project's diamond family,
  `notes/mathlib-diamond.md`).

**Probes** (`~/scratch/adr34/DiamondProbe.lean`, `PilotNaive.lean`; compiled against the built
closure of `Risch.P11b.Spec.RunWAll`):
1. **A fix by making `levelDataK` reducible is not available.** `attribute [local reducible]
   levelDataK` is refused by Lean (structural recursion; "affects the term indexing data
   structures"). A global change would alter a signed-off definition (ADR 0005 D3, E1) and every
   unification over levels.
2. **Rewriting a goal containing the body works:** `unfold stepLogW; simp only [h1, h2, h3]`
   compiles (`naive_no`, `naive_int`).
3. **What fails is `cases`/`generalize` after unfolding.** Case-splitting on a subterm *inside* an
   unfolded body abstracts it in an ill-typed motive. The pilot's first `eval_eq` did exactly
   that.
4. **The full refinement proof with the convention below compiles** (`PilotNaive.lean`'s
   `eval_eq`: 37 lines against the first pilot's 53, with no named continuations needed), with
   standard axioms.

**Decision (the standard; no definition change).** Refinement proofs of provenance bodies:
1. **case-split on the folded goal first** (`cases h : stage …`, on subterms as they appear in
   the folded body);
2. **then `unfold` the body and `simp only` with the case equations;**
3. **never `cases`/`generalize` inside an unfolded body.**

Named continuations (the first pilot's `downK`) and `delta`/`generalize` are a fallback, not the
standard. This is recorded in CLAUDE.md's "Lean conventions" at S1, proposed text in §10.

**stepExpR against the 2× trigger** (`~/scratch/adr34/PilotExp.lean`; no `sorry`;
`stepExpRProg_sound`, `eval_eq`: `[propext, Classical.choice, Quot.sound]`):

| | `stepLogW` (first pilot; naive refinement) | `stepExpR` (second pilot) |
|---|---|---|
| existing spec (soundness + case lemmas) | 125 | 95 |
| pilot, step-specific (definitions + refinement + soundness) | 255 | 211 |
| raw ratio | 2.0× | 2.2× |
| of which the question-class definitions (the level's O2/O4 interface, defined once per level kind in S1, not per step) | about 55 | 50 |
| **ratio net of the interface definitions** | **1.6×** | **1.7×** |
| compile iterations / time | about 10, about 1 h | 3, about 10 min |

- **By the per-step measure, both steps are under 2×.** Raw, `stepExpR` is 2.2×.
- 21 of `stepExpR`'s lines duplicate its tail (`finish`). That could be removed by naming the tail
  in the body: a definitional refactor of a signed-off body, so not proposed.

## 6. What S0 leaves to S1, and the templates

- **The two pilots are S1's templates:**
  - question classes checked by **recomputation** of the verified lower procedures, which are
    canonical;
  - a tree per provenance body;
  - `eval_eq`;
  - soundness from the existing step lemma.
- **S1's estimate for P11b's about 10 bodies:** 2,000–3,500 lines.
- **Multi-level citation** (the lower level's leaf `PLDQ`s) needs the lower levels as trees too,
  flattened by S3/S4 (`flatten_sound`, `implSound_comp`).

## 7. Pre-sign-off checklist (CLAUDE.md)

### 7.1 Rule 9c table

| stage / checker | input | witness or problem data |
|---|---|---|
| `Prog` (any) | questions it asks | **computed** by the program from `f` and the checked answers on its path (S5) |
| `Oracle` | proposed answers | **witness**, untrusted (re-checked by `stratOf`) |
| `stratOf` | `P.chk` | checker of the class (signed off with the class) |
| `Impl` | level-1 question | problem data, computed by the level-1 program |
| `Impl` | level-0 answers | witnesses (re-checked); the level-1 answer it returns is re-checked (`recheck`) |
| `report` | the run's result and `cited` | computed |
| `unknown_iff` | `τ` | **any** checked, decisive strategy (∀-choice), so no choice is hidden |
| `exists_decisive` | `hchk` | checker completeness (a hypothesis, stated) |
| `Problems.sum` | index `i` | data of the leaf family, fixed by the levels |
| S11–S13 | the step data (`f`, `irr`, `θ`, `regular`) | **certificates** (irreducibility from O7; regularity from O6) |

No problem data is supplied by a producer anywhere in S0. **Rule 9c (b) holds by S5, (a) by S6
where canonical, (a′) by S8.**

### 7.2 Degenerate settings (machine-checked where feasible: Appendix B)

| setting | what happens | test / reason |
|---|---|---|
| a program asking nothing (`ret`) | nothing cited; its verdict stands | `#guard`s: `cited silent (ret neg) = []`, `report … = .notElementary`, `report … (ret pos) = .integral ()` |
| a silent oracle (all `none`) | every asked question cited; a negative becomes `unknown` | `#guard report silent (p1 3) = .unknown [3]` |
| a lying oracle | its answer fails the checker and is cited, not believed | `#guard cited liar (p1 4) = [4]`, `report liar (p1 4) = .unknown [4]` |
| a class whose checker accepts nothing (`Never`) | every asked question cited, whatever the oracle | `#guard` (`Never`) |
| **an implementation that is not `ImplSound`** (never answers; see §7.12) | **the composed run reports `notElementary` with nothing cited: a wrong verdict.** Only `ImplSound`, a proof obligation of `flatten_sound` (S3), excludes it | `#guard`s (`implNone`): `.neg`, `cited = []`, `report = .notElementary`. **This is S3's hypothesis shown necessary.** Each stage's ADR must prove `ImplSound` for its implementations |
| a buggy implementation returning wrong positives | re-checked away by `recheck` | `#guard (flatten implBad (q1 6)).eval … = .neg` |
| empty leaf family / a class with no checked answers | `exists_decisive`'s hypothesis fails; S8 is vacuous for it | stated in §4.1 obligation 2: the iff is restricted to checker-complete classes |
| characteristic `p` | S11–S13 assume `CharZero C`, and `Lev` has `CharZero`; the spec layer (D1–D10) has no field | by statement |
| zero derivation on a level | `Real` requires constants = `C` and generation; a level with `D = 0` and `E ≠` constants has no realization, so S13's regularity hypothesis is false and nothing is claimed | reason (no test: needs S1's instances) |
| degenerate witnesses in steps (`f` of degree 0, `θ` constant) | `AlgStep.irr` (irreducible, so degree ≥ 1); `MonoStep.transc` excludes constant `θ` | by structure fields |
| **inputs outside the call-site shape** (item 2, second paragraph) | `ImplSound` is quantified over *every* checked strategy, not just the run's | by statement; the `implNone` test shows the obligation is real |

**Against each statement's own hypotheses** (item 2's third paragraph): S2 assumes only
`SoundProg`; S3 assumes `SoundProg` and `ImplSound`; S8 assumes `CompleteProg`; S9 assumes `hchk`.
Each degenerate row above was checked against these, not against the run.

### 7.3 Honest-input controls

| exit | honest input not rejected | test |
|---|---|---|
| cited (re-check) | honest oracle: nothing cited | `#guard cited honest (p1 4) = []`, `(p1 3) = []` |
| `notElementary` | an honestly refuted question gives `notElementary`, not `unknown` | `#guard report honest (p1 3) = .notElementary` |
| composition | a correct implementation gives the right answer through two levels | `#guard (flatten implGood (q1 8)).eval … = .pos ()`, `(q1 6) … = .neg` |
| leaf sum | an answered question in the sum is used | `#guard (Prog.inj … true (p1 4)).eval (stratOf …) = .pos ()` |

### 7.4 No unstated signatures

Every definition D1–D11 has its lemmas S1–S13. D7's refinement form is stated by the two pilots'
`eval_eq` (§5). S14 is stated in §4.1.

### 7.5 Path coverage

- **The exit's target class** here is "a stage of the transcendental core, refined into the spec".
- **Both step kinds of the existing core flow through the whole spec:** the pilots instantiate
  D1 (classes), D2 (trees), D3 (`SoundProg`) and D7 (`eval_eq`) on the real `stepLogW` and
  `stepExpR`, with soundness derived from the existing lemmas.
- **The toy two-level test** flows through D4, D5 and D8 (`flatten`, `cited`, `report`).
- **A path still to be exercised by S1:** a tree whose lower level is itself a flattened tree (the
  multi-level citation, §6).

### 7.6 Stand-ins

- **D1's `Ok := True` for positive answers** in the pilots' classes (§3). It holds today because
  positives are re-checked downstream. S1 re-runs the pilots with positive meanings stated per
  class before signing off S1's completeness.
- **The pilots' callbacks `liOf`/`downOf`** carry a classical guard. They are proof devices in
  statements, not run-time stand-ins.

### 7.7 Failure-site table

| failure site | what would go wrong | excluded by |
|---|---|---|
| an oracle's false answer believed | a wrong verdict | `stratOf_checked`, `run_pos` |
| an unchecked `no` trusted (review H2) | a wrong `notElementary` | `run_sound_of_cited` |
| a lower level hands up a witness the upper checker rejects | an unsound composition | `flatten_sound`, `lift_checked` |
| a non-`ImplSound` implementation (`implNone`) | a wrong `notElementary` with nothing cited | `flatten_sound` (hypothesis `ImplSound`; shown necessary by the implNone tests of Appendix B) |
| cited questions chosen, not computed (rule 9c) | an `unknown` citing producer-chosen questions | `cited_congr`, `cited_invariant` |
| an answer mislabelled (`unknown` vs `notElementary`, positives) | a meaning that does not hold | `report_sound` |
| the iff's right-hand side depends on a choice | an iff about one classical choice | `unknown_iff` |
| the iff is vacuous (no decisive strategy) | a vacuous headline | `exists_decisive` |
| leaf citations from different levels conflated | a mis-typed citation | `inj_sound` |
| composed levels lose soundness | an unsound top level | `implSound_comp` |
| an answer holds for one branch only | branch-dependent meaning | `AlgStep.realize_branch` |
| no realization exists (non-vacuity) | vacuous meanings | `AlgStep.exists_branch`, `MonoStep.extends` |

Output of `python3 scripts/check_failure_sites.py notes/decisions/0034-s0-integrator-interface.md
--section "7.7 Failure-site table" --draft ~/scratch/adr34/Draft.lean`: see §7.7.1.

#### 7.7.1 Script output

```
ok   row an oracle's false answer believed: stratOf_checked, run_pos
ok   row an unchecked `no` trusted (review H2): run_sound_of_cited
ok   row a lower level hands up a witness the upper checker rejects: flatten_sound, lift_checked
ok   row a non-`ImplSound` implementation (`implNone`): flatten_sound, ImplSound
ok   row cited questions chosen, not computed (rule 9c): cited_congr, cited_invariant
ok   row an answer mislabelled (`unknown` vs `notElementary`, positives): report_sound
ok   row the iff's right-hand side depends on a choice: unknown_iff
ok   row the iff is vacuous (no decisive strategy): exists_decisive
ok   row leaf citations from different levels conflated: inj_sound
ok   row composed levels lose soundness: implSound_comp
ok   row an answer holds for one branch only: AlgStep.realize_branch
ok   row no realization exists (non-vacuity): AlgStep.exists_branch, MonoStep.extends
failure-site check passed (12 rows, draft /home/claude/scratch/adr34/Draft.lean)
exit 0
```

### 7.8 Mutation table (shared harness)

`python3 scripts/mutate_common.py notes/decisions/0034-mutants.json --root ~/scratch/wt-adr34`,
on the draft with all 16 proved `:= by` helpers `sorry`'d:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 stratOf: no re-check: 3 #guard failures, 0 other errors -> caught
M2 cited: isSome: 14 #guard failures, 0 other errors -> caught
M3 cited: whole path: 6 #guard failures, 0 other errors -> caught
M4 report: unknown and notElementary swapped: 5 #guard failures, 0 other errors -> caught
M5 report: neg always notElementary: 2 #guard failures, 0 other errors -> caught
M6 recheck: dropped: 1 #guard failures, 0 other errors -> caught
M7 path: drops the asked question: 13 #guard failures, 0 other errors -> caught
M8 eval: ignores the answer: 4 #guard failures, 0 other errors -> caught
M9 flatten: no re-check: 1 #guard failures, 0 other errors -> caught
M10 bind: ignores the answer: 3 #guard failures, 0 other errors -> caught
M11 inj: drops the answer: 1 #guard failures, 0 other errors -> caught
M12 report: pos reported as notElementary: 2 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
```

**Exit code:** `0`.

**Not a mutant:** an unsound checker. `Problems.chk_sound` is a structure field, so a mutated
checker that accepts a false answer does not elaborate. That is type-enforced, and the harness
counts only `#guard` failures. Recorded, not run.

### 7.9 Corpus reach

Not applicable. S0 adds no entry point and answers no corpus entry. Reach is measured from S1 on
(the equality lemmas keep `risch`'s answers; S1's ADR re-runs the corpus).

### 7.10 Non-vacuity

- **Every "every realization" meaning** (D8's `Answer.Holds`, D11's `Real`) comes with
  non-vacuity statements: S12 (some branch), S13 (regular monomial steps), and the failure-site
  row "no realization exists".
- **S8's iff** has its own non-vacuity: S9.

### 7.11 Routing conservativity

Not applicable: S0 changes no routing. S3's dispatcher, which replaces `Routed…Routed4`, will carry
the guards (CLAUDE.md item 11).

### 7.12 Proposed CLAUDE.md checklist item: `ImplSound` (for the lead's sign-off)

Added at the lead's request (2026-11-15). It comes from §7.2's `implNone` row. Proposed as a new
item 12 of CLAUDE.md's pre-sign-off checklist:

> 12. **Implementations of a level's questions prove `ImplSound`.** Every stage ADR that
>     implements a level's questions must prove `ImplSound` for its implementations
>     (`flatten_sound`'s obligation, ADR 0034). A non-`ImplSound` implementation can make a composed
>     run answer `notElementary` with nothing cited, and nothing checks this at run time. (Lead,
>     2026-11-15; ADR 0034 §7.2, the `implNone` tests.)

**Evidence:** Appendix B's `implNone`. A lower implementation that never answers the upper
question gives, through `flatten`, a run whose result is `neg` with `cited = []`, reported as
`.notElementary` for `8`, which is divisible by 4. All three `#guard`s pass on the draft. The
re-check (`recheck`) cannot catch it, because there is no answer to re-check.

**For ADR 0034 itself:**
- S0 defines `ImplSound` and proves `flatten_sound` under it (S3).
- S0 implements no level's questions, so the item applies from S1 on: S1's trees for `drvs`'s
  `li`/`param` and the PLD oracle are implementations, and each needs its `ImplSound` lemma.

## 8. Plan notes (the lead's items)

### 8.1 S5's scoping runs in parallel with S1

S5's preparatory work touches no S1 file and needs none of S1's definitions. It may run in
parallel with S1:
- **classifying shape (c)'s 16 Rubi entries:**
  - class C1 (isotrivial: the radicand's coefficients free of `x`) vs C2 (`j` non-constant) vs
    neither;
  - genus;
  - whether the integrand is integration *on* the curve (S5's scope) or has a monomial above it
    (S4);
  - the S5 reach trigger is set from the result;
- **the isotrivial reduction** (prototype: `spec/isotrivial.py`) as an ADR-ready certificate
  design;
- **lemma S** (the specialization homomorphism) and its good-reduction checks (ARCHITECTURE.md
  §3.1, conditions 1–4).

**Synchronization point:** S5's build consumes S1's `Lev`/`Real` instances and S2's constants. Only
the scoping, the certificate designs and the Python prototypes run before S1 lands.

### 8.2 An analytic-model track (for the top-level theorem's faithful reading)

**The problem.** Every meaning today is **formal**: it holds in every realization (a differential
field with constants `C`), not in a field of functions with chosen branches. ADR 0030 says so
("formal, not analytic": `√(−x²)` has one), and ADR 0018 states its analytic model (A1) without
formalizing it.

**The proposal.** The top-level theorem's *faithful reading* ("`∫ f dx` is an elementary
function") needs a separate track, **S8-A (analytic models)**:
- a realization of a tower in a field of germs of meromorphic functions on a domain (a Hardy-field
  or Liouville-field construction), with branch choices for the algebraic steps and logarithms;
- the transfer: a formal `integral` gives an analytic antiderivative on the domain (F3's identity
  evaluated), and a formal `notElementary` gives no elementary antiderivative in the analytic sense
  (Liouville's theorem in the analytic setting, via the realization);
- **the sources to read first:** Risch 1969/1979, Rosenlicht 1972, and the Hardy-field literature
  (*unverified*, not yet chosen).

**Status:** noted, not scheduled. It does not block S1–S7. Every statement in S0–S7 stays formal,
and the top-level theorem's §4.1 reading is formal.

### 8.3 Early source checks (lemma I; Néron/Silverman)

**Checked now** (2026-11-15, text layers):
- **Silverman AEC Prop. VII.3.1** (printed p.192, `~/sources-local/silverman-arithmetic-of-elliptic-curves.pdf`):
  for `K` complete with a discrete valuation and perfect residue field, `E₁(K)` has no `m`-torsion
  for `m` prime to the residue characteristic, and with good reduction `E(K)[m]` injects. The
  setting is stated on the chapter's notation page (complete, discrete valuation, `K` and `k`
  perfect). **Lemma I for genus 1.**
- **Serre–Tate 1968, §1 Lemma 2** (printed p.495, `~/sources-local/Serre-GoodReductionAbelian-1968.pdf`):
  for `m` prime to `char(k)`, reduction is an isomorphism of the inertia-invariant `m`-torsion onto
  the special fibre's. **Lemma I for abelian varieties,** via Néron models, so not the Lean route.
  The Lean route is the "tiny Abel" analogue in characteristic 0 (`spec/LEMMA-I.md`, I5).

**Not available locally:**
- **Silverman, "Heights and the specialization map for families of abelian varieties", J. reine
  angew. Math. 342 (1983) 197–211.** Cited as such by Masser–Zannier 2020 ([74], p.197 used in
  their Lemma 8.1; reference list checked in the local MZ copy).
- **Néron's specialization theorem** (1952; *unverified* reference).

**Do they matter?**
- **With lemma I, any single good rational `x₀` decides GAP-2** (ARCHITECTURE.md §3.1). Only the
  finitely many bad `x₀` need avoiding (good reduction off finitely many fibres; Bronstein Prop.
  1.16's analogue). So **neither theorem is needed on the lemma-I route.**
- They matter only for the dovetail route's *termination* without lemma I. Mazur covers genus 1
  there.

**Action:** obtain Silverman 1983 before S5's ADR, to confirm this reading, and add it to
SOURCES.md's local copies.

## 9. Rule 9c: the audit and the amendment (status)

**The audit** (`audit/AUDIT-9C.md`, spike branch):
- v1's cited questions are a function of `(T, f)`: `combFam` is deterministic. That meets the
  original rule and option (b).
- PLD yes-answers are **not canonical** (`z` up to a constant), and `cancelExpStage`/`intExp` build
  sub-problems from `z`. So (a) fails.
- **`risch_unknown_iff`'s truth does not depend on the choice.** `runUW_int_iff_of_correct` is
  proved in scratch for every correct, decisive oracle.

**The amendment** (`RULE-9C-AMENDMENT.md` v2) therefore accepts **(a) canonical answers, or
(a′) the ∀-choice form**. This ADR's S8/S14 use (a′).

**Fix proposed, for the lead:** merge `runUW_int_iff_of_correct` (about 40 lines, proof-only, no
signed-off statement changed) before signing the amendment.

## 10. Proposed CLAUDE.md text (for sign-off)

**Pre-sign-off checklist, new item 12:** the `ImplSound` item, text in §7.12.

**Lean conventions (at S1):**

> - **Refinement proofs of provenance bodies** (ADR 0034 §5): case-split on the folded goal first
>   (`cases h : stage …`), then `unfold` the body and `simp only` with the case equations. Never
>   `cases`/`generalize` on a subterm inside an unfolded body: the motive is ill-typed at
>   reducible transparency (`Lvl (n+1)` is `Frac (Lvl n)` only through `levelDataK`), and Lean
>   refuses `[local reducible]` on `levelDataK`.

## 11. Estimate and stop triggers

**S0's build** (after sign-off): move the draft into `Risch/Spec/` (D1–D11, S1–S10 proved; S11–S13
stay statements until S1/S3), plus `Test/Spec*.lean` (Appendix B).
- **Estimate:** 600–1,000 lines (the draft is 465 lines; the tests are 133); 2–3 days.

**Stop triggers:**
1. Any S1–S10 proof fails when moved into the library (import or universe changes).
2. The leaf sum (D10) cannot index O0's on-demand levels without a universe bump. Then S0 stops
   for a design change.
3. Any `#guard` fails in `Test/`.
4. The CLAUDE.md convention (§10) proves insufficient on a third body (`paramPrimX0`) in S1.

## Appendix A: `Draft.lean`

```lean
/-
ADR 0034 (S0) draft: the specification layer of the integrator architecture. DRAFT, not for `main`.
Definitions D1–D11 and statements S1–S14 for sign-off. Proved here: S1–S10 (the composition
layer, the report and its meaning, the generic `unknown`-iff). Statement shapes only (`sorry`):
S11–S13 (realizations of steps; proved in S1/S3). Mathlib only; S1 connects it to `Risch`.
-/
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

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

/-! ### Composition -/

def recheck (q : P₁.Q) : Option (P₁.A q) → Option (P₁.A q)
  | some a => if P₁.chk q a then some a else none
  | none => none

/-- An implementation of level 1's questions by programs over level 0, returning Spec-typed
answers (bases, three-valued verdicts, …). -/
abbrev Impl (P₀ P₁ : Problems) := (q : P₁.Q) → Prog P₀ (Option (P₁.A q))

/-- Its contract (stated after re-checking, review L3): if no checked level-1 answer comes out,
level 1's pessimistic assumption holds, given level 0's on the path. -/
def ImplSound (impl : Impl P₀ P₁) : Prop :=
  ∀ q (σ : Strategy P₀), Checked σ → AdmissibleOn σ ((impl q).path σ) →
    recheck q ((impl q).eval σ) = none → P₁.Pess q

def flatten (impl : Impl P₀ P₁) : Prog P₁ R → Prog P₀ R
  | .ret r => .ret r
  | .ask q k => (impl q).bind (fun o => flatten impl (k (recheck q o)))

def lift (impl : Impl P₀ P₁) (σ : Strategy P₀) : Strategy P₁ :=
  fun q => recheck q ((impl q).eval σ)

theorem lift_checked (impl : Impl P₀ P₁) (σ : Strategy P₀) : Checked (lift impl σ) := by
  intro q a h
  unfold lift recheck at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem eval_flatten (impl : Impl P₀ P₁) (σ : Strategy P₀) (p : Prog P₁ R) :
    (flatten impl p).eval σ = p.eval (lift impl σ) := by
  induction p with
  | ret r => rfl
  | ask q k ih =>
    simp only [flatten, Prog.eval_bind, Prog.eval]
    exact ih _

theorem path_flatten (impl : Impl P₀ P₁) (σ : Strategy P₀) (p : Prog P₁ R) :
    ∀ q ∈ p.path (lift impl σ), (impl q).path σ ⊆ (flatten impl p).path σ := by
  induction p with
  | ret r => intro q hq; cases hq
  | ask q₀ k ih =>
    intro q hq
    simp only [Prog.path, List.mem_cons] at hq
    simp only [flatten, Prog.path_bind]
    rcases hq with rfl | hq
    · exact List.subset_append_left _ _
    · intro x hx
      exact List.mem_append_right _ (ih _ q hq hx)

/-- Admissibility lifts through a sound implementation. -/
theorem admissible_lift {impl : Impl P₀ P₁} (hi : ImplSound impl) (σ : Strategy P₀)
    (hσ : Checked σ) (p : Prog P₁ R) (hadm : AdmissibleOn σ ((flatten impl p).path σ)) :
    AdmissibleOn (lift impl σ) (p.path (lift impl σ)) := by
  intro q hq hnone
  exact hi q σ hσ (fun x hx => hadm x (path_flatten impl σ p q hq hx)) hnone

theorem flatten_sound {sp : Spec R} {p : Prog P₁ R} (hp : SoundProg sp p)
    {impl : Impl P₀ P₁} (hi : ImplSound impl) : SoundProg sp (flatten impl p) := by
  refine ⟨fun σ hσ hneg => ?_, fun σ hσ hadm => ?_⟩
  · rw [eval_flatten] at hneg ⊢
    exact hp.1 _ (lift_checked impl σ) hneg
  · rw [eval_flatten]
    exact hp.2 _ (lift_checked impl σ) (admissible_lift hi σ hσ p hadm)

/-- **Iterated composition** (review L4): implementations compose. -/
theorem implSound_comp {i01 : Impl P₀ P₁} {i12 : Impl P₁ P₂} (h01 : ImplSound i01)
    (h12 : ImplSound i12) : ImplSound (fun q => flatten i01 (i12 q)) := by
  intro q σ hσ hadm hnone
  rw [eval_flatten] at hnone
  exact h12 q (lift i01 σ) (lift_checked i01 σ) (admissible_lift h01 σ hσ (i12 q) hadm) hnone


/-! ## D8: reports, answers and their meaning -/

/-- **D8a.** What a level's program returns: a certificate, an invalid-tower witness, or a negative
verdict. -/
inductive Res (Cert W : Type) where
  | pos (c : Cert)
  | invalid (w : W)
  | neg
  deriving DecidableEq

/-- **D8b.** The answer type of every level. -/
inductive Answer (Cert W Q Ref : Type) where
  | integral (c : Cert)
  | notElementary
  | invalidTower (w : W)
  | unknown (qs : List Q)
  | refused (r : Ref)
  deriving DecidableEq

/-- **D8c.** What a result claims, from the level's meanings: `IntHolds c` (F3: the certificate's
identity in the realization), `NotElem` (no elementary integral, any constants), `NoReal`
(no realization exists). Positive results and invalid-tower witnesses rest on checked data;
only `neg` rests on the pessimistic assumptions. -/
def resSpec {Cert W : Type} (IntHolds : Cert → Prop) (NotElem NoReal : Prop) : Spec (Res Cert W) where
  isNeg := fun r => match r with | .neg => True | _ => False
  Ok := fun r => match r with
    | .pos c => IntHolds c
    | .invalid _ => NoReal
    | .neg => NotElem

/-- **D8d.** The report of a run: a negative verdict with cited questions is `unknown`. -/
def report {Cert W Ref : Type} (O : Oracle P) (p : Prog P (Res Cert W)) : Answer Cert W P.Q Ref :=
  match p.eval (stratOf O) with
  | .pos c => .integral c
  | .invalid w => .invalidTower w
  | .neg => if (cited O p).isEmpty then .notElementary else .unknown (cited O p)

/-- **D8e.** The meaning of an answer (in one realization; `refused` claims nothing). -/
def Answer.Holds {Cert W Q Ref : Type} (IntHolds : Cert → Prop) (NotElem NoReal : Prop)
    (Pess : Q → Prop) : Answer Cert W Q Ref → Prop
  | .integral c => IntHolds c
  | .notElementary => NotElem
  | .invalidTower _ => NoReal
  | .unknown qs => (∀ q ∈ qs, Pess q) → NotElem
  | .refused _ => True

/-- **S7 (report soundness).** Every answer of a sound program holds; an `unknown` holds in the
sense of its meaning (if every cited question's pessimistic assumption holds, `f` is not
elementary). No oracle is trusted. -/
theorem report_sound {Cert W Ref : Type} {IntHolds : Cert → Prop} {NotElem NoReal : Prop}
    {p : Prog P (Res Cert W)} (hp : SoundProg (resSpec IntHolds NotElem NoReal) p) (O : Oracle P) :
    (report (Ref := Ref) O p).Holds IntHolds NotElem NoReal P.Pess := by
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

/-! ## D9: completeness and the generic `unknown`-iff (rule 9c (a′), the ∀-choice form) -/

/-- **D9a.** A strategy that answers every question (with a checked answer, when `Checked`). -/
def Decisive (σ : Strategy P) : Prop := ∀ q, σ q ≠ none

/-- **D9b.** Completeness of a program for a goal: under every checked, decisive strategy (every
choice of checked answers), it answers `pos` iff the goal holds. -/
def CompleteProg {Cert W : Type} (Goal : Prop) (p : Prog P (Res Cert W)) : Prop :=
  ∀ σ : Strategy P, Checked σ → Decisive σ → (Goal ↔ ∃ c, p.eval σ = .pos c)

/-- **S8 (the generic `unknown`-iff, ∀-choice form).** If a complete program's run reports
`unknown`, the goal holds iff the program, with its questions answered by ANY checked, decisive
strategy (e.g. the same run with the cited questions answered truthfully), answers `pos`. -/
theorem unknown_iff {Cert W Ref : Type} {Goal : Prop} {p : Prog P (Res Cert W)}
    (hc : CompleteProg Goal p) (O : Oracle P) {qs : List P.Q}
    (_h : report (Ref := Ref) O p = .unknown qs) (τ : Strategy P) (hτ : Checked τ)
    (hd : Decisive τ) : Goal ↔ ∃ c, p.eval τ = .pos c :=
  hc τ hτ hd

/-- **S9 (non-vacuity of S8).** If every question has a checked answer (checker completeness),
there is a checked, decisive strategy that agrees with the run on every answer the run checked:
"the same run with every other question answered". -/
theorem exists_decisive (hchk : ∀ q, ∃ a, P.chk q a = true) (O : Oracle P) :
    ∃ τ : Strategy P, Checked τ ∧ Decisive τ ∧
      ∀ q, stratOf O q ≠ none → τ q = stratOf O q := by
  classical
  refine ⟨fun q => match stratOf O q with
    | some a => some a
    | none => some (Classical.choose (hchk q)), ?_, ?_, ?_⟩
  · intro q a h
    cases hs : stratOf O q with
    | none => simp only [hs] at h; cases h; exact Classical.choose_spec (hchk q)
    | some b => simp only [hs] at h; cases h; exact stratOf_checked O q _ hs
  · intro q; cases hs : stratOf O q <;> simp [hs]
  · intro q hq
    cases hs : stratOf O q with
    | none => exact absurd hs hq
    | some b => simp [hs]

/-! ## D10: the leaf classes as one sum class -/

/-- **D10.** The sum of a family of question classes (the leaf classes of all levels, including
O0's on-demand levels, indexed by `ι`). -/
def Problems.sum {ι : Type} (Ps : ι → Problems) : Problems where
  Q := Σ i, (Ps i).Q
  A := fun q => (Ps q.1).A q.2
  Ok := fun q a => (Ps q.1).Ok q.2 a
  chk := fun q a => (Ps q.1).chk q.2 a
  chk_sound := fun q a h => (Ps q.1).chk_sound q.2 a h
  Pess := fun q => (Ps q.1).Pess q.2

/-- Injecting one class's program into the sum. -/
def Prog.inj {ι : Type} {Ps : ι → Problems} (i : ι) : Prog (Ps i) R → Prog (Problems.sum Ps) R
  | .ret r => .ret r
  | .ask q k => .ask ⟨i, q⟩ (fun o => Prog.inj i (k o))

/-- **S10.** Injection into the sum preserves soundness (so leaf citations of different levels
can be reported together). -/
theorem inj_sound {ι : Type} {Ps : ι → Problems} (i : ι) {sp : Spec R} {p : Prog (Ps i) R}
    (hp : SoundProg sp p) : SoundProg sp (Prog.inj i p) := by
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

/-! ## D11: levels, realizations and steps (shapes; P2 v2) -/

namespace Risch.S0

structure Lev where
  E : Type
  [fld : Field E]
  [deq : DecidableEq E]
  [cz : CharZero E]
  D : Derivation ℤ E E

attribute [instance] Lev.fld Lev.deq Lev.cz

/-- **D11a.** A realization of a level (the common shape of `Realization`, `HypRealization`,
`GReal`, `OrigRealizationK`). -/
structure Real (k : Lev) (C L : Type) [Field C] [Field L] [Differential L] [Algebra C L] where
  ρ : k.E →+* L
  deriv : ∀ a, ρ (k.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- **D11b.** A differential `C`-algebra map. -/
structure DiffHom (C L L' : Type) [Field C] [Field L] [Differential L] [Algebra C L] [Field L']
    [Differential L'] [Algebra C L'] where
  toAlgHom : L →ₐ[C] L'
  deriv : ∀ a, toAlgHom (a′) = (toAlgHom a)′

/-- **D11c.** An algebraic step (a presentation `k[Y]/(f)`; O0a/O0c produce these on demand). -/
structure AlgStep (k : Lev) where
  f : Polynomial k.E
  irr : Irreducible f
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  y : up.E
  root : f.eval₂ emb y = 0
  gen : ∀ z : up.E, ∃ p : Polynomial k.E, z = p.eval₂ emb y

/-- **S11 (every branch).** -/
theorem AlgStep.realize_branch {k : Lev} (s : AlgStep k) {C L L' : Type} [Field C] [IsAlgClosed C]
    [Field L] [Differential L] [Algebra C L] [Field L'] [Differential L'] [Algebra C L']
    (R : Real k C L) (ι : DiffHom C L L') (r : L')
    (hr : s.f.eval₂ (ι.toAlgHom.toRingHom.comp R.ρ) r = 0)
    (hgen : IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ) ∪ {r}) = ⊤) :
    ∃ R' : Real s.up C L', R'.ρ s.y = r ∧ ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

/-- **S12 (some branch exists).** -/
theorem AlgStep.exists_branch {k : Lev} (s : AlgStep k) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (r : L'), s.f.eval₂ (ι.toAlgHom.toRingHom.comp R.ρ) r = 0 ∧
      IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ) ∪ {r}) = ⊤ := by
  sorry

inductive MonoKind (k : Lev) where
  | log (u : k.E) (hu : u ≠ 0)
  | exp (b : k.E)

/-- **D11d.** A monomial step (log/exp) with its regularity (decided by O6). -/
structure MonoStep (k : Lev) where
  kind : MonoKind k
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  θ : up.E
  shape : match kind with
    | .log u _ => up.D θ = emb (k.D u / u)
    | .exp b => up.D θ = emb (k.D b) * θ
  transc : ∀ p : Polynomial k.E, p.eval₂ emb θ = 0 → p = 0
  gen : ∀ z : up.E, ∃ p q : Polynomial k.E, q.eval₂ emb θ ≠ 0 ∧ z = p.eval₂ emb θ / q.eval₂ emb θ
  regular : ∀ a : up.E, up.D a = 0 → ∃ b : k.E, k.D b = 0 ∧ a = emb b

/-- **S13 (regular monomial steps extend realizations).** -/
theorem MonoStep.extends {k : Lev} (s : MonoStep k) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (R' : Real s.up C L'), ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

end Risch.S0
```

## Appendix B: `Tests.lean`

```lean
/-! # ADR 0034 tests (appended to the draft; `#guard`s count for the mutation harness) -/
namespace Risch.S0.T

open Risch.S0

/-- Toy class: "is `n` even?" Answers are checked verdicts. -/
abbrev Even : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun n b => (b = true ↔ n % 2 = 0)
  chk := fun n b => b == (n % 2 == 0)
  chk_sound := by intro n b h; simp at h; subst h; simp
  Pess := fun n => n % 2 ≠ 0

def honest : Oracle Even := fun (n : ℕ) => some (n % 2 == 0)
def liar : Oracle Even := fun (n : ℕ) => some !(n % 2 == 0)
def silent : Oracle Even := fun _ => none

abbrev R0 := Res Unit Unit
abbrev A0 := Answer Unit Unit ℕ Unit

/-- Ask whether `n` is even; `pos` iff yes. -/
def p1 (n : ℕ) : Prog Even R0 :=
  .ask (n : Even.Q) fun o => match o with
    | some true => .ret (.pos ())
    | _ => .ret .neg

/-- Two questions in sequence: `pos` iff both even. -/
def p2 (a b : ℕ) : Prog Even R0 :=
  .ask (a : Even.Q) fun o => match o with
    | some true => .ask (b : Even.Q) fun o' => match o' with
        | some true => .ret (.pos ())
        | _ => .ret .neg
    | _ => .ret .neg

-- the driver re-checks: a lie is not believed, it is cited
#guard cited honest (p1 4) = []
#guard cited liar (p1 4) = [((4 : ℕ) : Even.Q)]
#guard cited silent (p1 4) = [((4 : ℕ) : Even.Q)]
#guard cited honest (p1 3) = []
-- reports
#guard (report (Ref := Unit) honest (p1 4) : A0) = .integral ()
#guard (report (Ref := Unit) honest (p1 3) : A0) = .notElementary
#guard (report (Ref := Unit) liar (p1 4) : A0) = .unknown [4]
#guard (report (Ref := Unit) silent (p1 3) : A0) = .unknown [3]
-- paths and evaluation
#guard (p2 2 6).path (stratOf honest) = [((2 : ℕ) : Even.Q), ((6 : ℕ) : Even.Q)]
#guard (p2 3 6).path (stratOf honest) = [((3 : ℕ) : Even.Q)]
#guard (p2 2 6).eval (stratOf honest) = .pos ()
#guard (p2 2 5).eval (stratOf honest) = .neg
#guard cited silent (p2 2 6) = [((2 : ℕ) : Even.Q)]
#guard cited (fun (n : ℕ) => if n = 2 then some true else none) (p2 2 6) = [((6 : ℕ) : Even.Q)]
-- bind
#guard ((p1 2).bind (fun r => match r with | .pos _ => p1 8 | r => .ret r)).path (stratOf honest)
  = [((2 : ℕ) : Even.Q), ((8 : ℕ) : Even.Q)]

/-- Level 1 above `Even`: "is `n` divisible by 4?", implemented over `Even`. -/
abbrev By4 : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun n b => (b = true ↔ n % 4 = 0)
  chk := fun n b => b == (n % 4 == 0)
  chk_sound := by intro n b h; simp at h; subst h; simp
  Pess := fun n => n % 4 ≠ 0

/-- A correct implementation: ask `n` even, then `n/2` even. -/
def implGood : Impl Even By4 := fun (n : ℕ) =>
  .ask (n : Even.Q) fun o => match o with
    | some true => .ask ((n / 2 : ℕ) : Even.Q) fun o' => match o' with
        | some b => .ret (some b)
        | none => .ret none
    | some false => .ret (some false)
    | none => .ret none

/-- A buggy implementation: always claims divisible by 4. Its answers fail By4's re-check. -/
def implBad : Impl Even By4 := fun _ => .ret (some true)

def q1 (n : ℕ) : Prog By4 R0 :=
  .ask (n : By4.Q) fun o => match o with
    | some true => .ret (.pos ())
    | _ => .ret .neg

#guard (flatten implGood (q1 8)).eval (stratOf honest) = .pos ()
#guard (flatten implGood (q1 6)).eval (stratOf honest) = .neg
#guard (flatten implGood (q1 8)).path (stratOf honest) = [((8 : ℕ) : Even.Q), ((4 : ℕ) : Even.Q)]
-- a buggy lower implementation's wrong answer is re-checked away: q1 6 stays negative
#guard (flatten implBad (q1 6)).eval (stratOf honest) = .neg
#guard (flatten implBad (q1 8)).eval (stratOf honest) = .pos ()
-- citations of the composed run are level-0 questions
#guard cited silent (flatten implGood (q1 8)) = [((8 : ℕ) : Even.Q)]

/-- Two leaf classes in one sum. -/
abbrev Two : Bool → Problems := fun b => if b then Even else By4
def sumOracle : Oracle (Problems.sum Two) := fun q => none
#guard (cited sumOracle (Prog.inj (Ps := Two) true (p1 4))).length = 1
#guard ((Prog.inj (Ps := Two) true (p1 4)).eval (fun q => none)) = .neg
#guard ((Prog.inj (Ps := Two) true (p1 4)).eval
  (stratOf (P := Problems.sum Two) (fun q => match q with
    | ⟨true, n⟩ => some (decide ((show ℕ from n) % 2 = 0))
    | ⟨false, _⟩ => none))) = .pos ()


/-! ## Degenerate settings (checklist item 2) -/

-- a program that asks nothing: nothing cited; its verdict stands
#guard cited silent (Prog.ret (.neg : R0) : Prog Even R0) = []
#guard (report (Ref := Unit) silent (Prog.ret (.neg : R0) : Prog Even R0) : A0) = .notElementary
#guard (report (Ref := Unit) silent (Prog.ret (.pos () : R0) : Prog Even R0) : A0) = .integral ()

/-- A class whose checker accepts nothing: every asked question is cited, whatever the oracle. -/
abbrev Never : Problems where
  Q := ℕ
  A := fun _ => Bool
  Ok := fun _ _ => False
  chk := fun _ _ => false
  chk_sound := by intro _ _ h; cases h
  Pess := fun _ => True

#guard cited (P := Never) (fun (n : ℕ) => some (n % 2 == 0))
  (.ask ((4 : ℕ) : Never.Q) (fun _ => .ret (.neg : R0))) = [((4 : ℕ) : Never.Q)]

/-- **A degenerate implementation that is NOT `ImplSound`**: it never answers the upper question.
The composed run then takes the pessimistic branch with NOTHING cited at level 0 (every level-0
question it asked was answered): a wrong `notElementary` for `8`. Only the proof obligation
`ImplSound` (hypothesis of `flatten_sound`) excludes this; it is not checked at run time. -/
def implNone : Impl Even By4 := fun (n : ℕ) => .ask (n : Even.Q) fun _ => .ret none

#guard (flatten implNone (q1 8)).eval (stratOf honest) = .neg
#guard cited honest (flatten implNone (q1 8)) = []
#guard (report (Ref := Unit) honest (flatten implNone (q1 8)) : A0) = .notElementary

end Risch.S0.T
```
