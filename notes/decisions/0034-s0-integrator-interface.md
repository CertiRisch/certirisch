# ADR 0034: S0 of the integrator architecture — the specification layer

**Status:** **accepted** (signed off by the lead, 2026-11-16, on draft v2.2). The lead's condition:
"If no statement changed beyond S14's retyping and the added lemmas, record ADR 0034 as signed off
by the lead and merge it (docs-only, under the lock)."
- **Checked:** `diff Draft-v21.lean Draft.lean` adds the D5″/S20 block (45 lines) and removes or
  changes nothing.
- S14 is retyped over `Comp T` in §4.1.
- The tests gain `implNone_not_decides`, `implBad_exact`, `implGood_decides` and a `no_passthrough`
  instance.
- **S1 starts after the lead's go-ahead.**
- **v2.2** applies the targeted re-review of v2.1 (`notes/reviews/2026-11-16-adr34v2.md`; §12.2).
- **v2.1** applied the lead's three decisions on v2 (§12.1): the raw trigger metric, **pass-through
  citation**, and the harness's proofs-on mode (merged, `ad79b50`). Branch `adr34-s0`
(`~/scratch/wt-adr34`).
- **v1:** `b9679ed`, reviewed (`notes/reviews/2026-11-15-adr34.md`: the report verbatim, the
  provenance check, the resolutions). §12 lists every change.
- **Number:** reserved on `main` as `4181f30` (rule 14b).
- **Draft files** (Lean, outside the repo, as for ADRs 0029–0032): `~/scratch/adr34/Draft.lean`
  (Appendix A) and `Tests.lean` (Appendix B). v1's are kept as `Draft-v1.lean` and
  `Tests-v1.lean`.
- **The mutation specs:** `notes/decisions/0034-mutants.json` (the shared harness) and
  `~/scratch/adr34/mutate_props.py` (the proofs-on mode for Prop definitions, §7.8).

**Sources:**
- the architecture spike, `notes/research/integrator-architecture/ARCHITECTURE.md` v2.1;
- its review, `notes/reviews/2026-11-15-arch-spike.md`;
- the rule-9c audit, `audit/AUDIT-9C.md`, and the amendment v3, `RULE-9C-AMENDMENT.md` (spike
  branch).

*Our reading* marks this ADR's interpretation; *unverified* marks a citation not checked against
a source. Page numbers are printed ones.

## 1. Context and the lead's instructions

**v1's instruction** (2026-11-15):
> Draft the S0 ADR (reserve the number, rule 14b), including: the Frac/Lvl instance diamond (fix
> it, or make named continuations the documented standard), with stepExpR measured against the
> 2× trigger; integrate_unknown_iff stated precisely; S5's scoping (classifying the 16 Rubi
> entries, the isotrivial reduction, lemma S) allowed to run in parallel with S1; an
> analytic-model track noted in §4 for the top-level theorem's faithful reading; early source
> checks for lemma I and the Néron/Silverman specialization theorems. Full checklist; stop for my
> review brief.

**v2's instruction** (2026-11-16, on the review):
> H1: restate D9/S8/S9/S14 in the correct-answer form (the reviewer's Correct, CompleteProgC,
> exists_decisive_correct, Probe.lean), with path-local decisiveness; fix the derivation sketch.
> H2: invalidTower's meaning as v1's data-level claim (¬ IsRegularTower, the relation witness),
> stated without R; remove MonoStep.regular (regularity becomes S13's hypothesis); the reviewer's
> irregular Real as a control. H3: S1 templates must check positives (recompute or differentiate)
> before any completeness claim; negative controls for wrong positives. H4: add the level
> interface (O0c/O0a/O0r indexed by presentations, O1–O11 kinds, a level's constant field, O3/O5
> as generic constructions) with sanity tests, or record explicitly which stage signs off each
> item. M1 (D11 sanity tests and controls, or defer D11), M2 (design the presentation-indexed leaf
> sum and the termination measure), M3 (ImplComplete/flatten_complete; the per-stage ImplSound
> and "producers only at leaves" obligations), M4 (the amendment's wording), M5 (a proofs-on
> mutation mode for Prop definitions), M6, M7, L1–L4. Re-run the checklist; push; stop for a
> targeted re-review.

**The lead's decisions on v2** (2026-11-16):
> (1) the trigger metric stays raw going forward; this stepExpR overrun (2.2× raw) is accepted once
> with its explanation, and S1's estimates use the raw per-body figure. (2) Adopt pass-through
> citation now (D4/D5 change while S0 is still a draft), with a test that a broken Impl yields
> unknown, not notElementary. (3) Signed off: the harness's proofs-on mutation mode, with its
> self-test, through gate_merge.sh. Item 12 (extended) and amendment v3 wait for the re-review.

**The lead's instruction on the re-review of v2.1** (2026-11-16):
> H1: extend the realization-independence, PessFaithful and OkComplete obligations to every class
> that can be passed through (every implemented class); retype S14 over the composed class; restate
> the pilots' Pess in the tower's own data (no solution in Lvl n), or add a transfer lemma; fix §6.3's
> "never become leaves" and the "unknowns cite leaf questions" framing. H2: add ImplDecides and
> no_passthrough (the reviewer's proofs, Probe2.lean) with implNone_not_decides as control; make
> ImplDecides a per-stage obligation beside ImplExact for any completeness, iff or never-unknown
> claim; add the two failure-site rows. M1: in the new checklist item, "prefer a checkable negative
> answer (.ans no); use .no only where the class has none", and state the precise producer rule ("a
> producer never determines a .no"), keeping the stricter "producers only at leaves" with its reason.
> M2: the new checklist item is item 13 (12 exists); amendment v3 wording: "proved in the library as
> an instance of such a lemma", and form (a) as invariance over canonical checked answers (S6). L1,
> L2, L4. Re-run the checklist. If no statement changed beyond S14's retyping and the added lemmas,
> record ADR 0034 as signed off by the lead and merge it (docs-only, under the lock); also merge,
> docs-only, checklist item 13 and the rule-9c amendment v3, both signed off.

**Earlier decisions in force** (2026-11-15):
- rule 9c (b) as the general rule, with (a)/(a′) for completeness and `unknown`-iff statements;
- `integrate_unknown_iff` as a headline goal;
- ADR 0032's item 1 deferred to S3/S4;
- the 2.2× pilot overrun does not block S0;
- the GAP-2 plan.

## 2. Decision (what S0 is, and is not)

**S0 signs off the specification layer** (D1–D10, D12, D13; S1–S10, S15–S19):
- **question classes** with Spec-typed, checked answers, and their faithful pessimistic
  assumptions;
- **runs as decision trees**, with their meaning and their **refinement** by concrete runs;
- **the driver**: re-checking, citing, reporting;
- **composition** of levels, for **soundness and for completeness**;
- **the answer type** and its meaning, **realization-independent for `invalidTower` and
  `unknown`**;
- **completeness in the correct-answer form** and the generic `unknown`-iff;
- **the presentation-indexed leaf sum** and its termination measure;
- **recomputation classes** (the S1 template), which are canonical.

**S0 does not sign off D11** (levels, realizations, steps). D11 is a proposal here, revised per
the review (H2), with its controls. **Its sign-off moves to S1 (`Lev`, `Real`, `MonoStep`) and S3
(`AlgStep`, `DiffHom`),** where it can be tested on the project's executable levels (review M1).

**The level interface (O0–O11) is assigned item by item** to the stages that sign it off (§6.1;
review H4).

**Per-stage obligations** fixed by S0 (§6.3), each a proof every later stage ADR must carry:
- `ImplSound`, and `ImplExact` for completeness;
- producers only at leaf oracles;
- `PessFaithful` per class;
- `OkComplete` per leaf class;
- `Refines` per provenance body.

**The proof convention for refinement** (§5) is a documented standard, not a definition change.

## 3. Definitions for sign-off (Lean text: Appendix A)

| # | names | content |
|---|---|---|
| D1 | `Problems` | a question class: `Q` (with `DecidableEq`), Spec-typed answers `A q`, meaning `Ok q a`, checker `chk` with `chk_sound`, pessimistic assumption `Pess q` |
| D2 | `Prog`, `Prog.eval`, `Prog.path`, `Prog.bind` | runs as decision trees; a program sees `some a` (a checked answer) or `none` |
| D3 | `Strategy`, `Checked`, `AdmissibleOn`, `Spec`, `SoundProg` | soundness: positives under any checked strategy; negatives also under the pessimistic assumptions on the path |
| D4 | `Oracle`, `stratOf`, `cited` | the driver: proposed answers re-checked; cited = path questions with no checked answer |
| D5 | `IOut`, `Impl`, `Problems.plus`, `Prog.mapL`, `flatten`, `lift`, `ImplSound` | composition, **with pass-through citation** (v2.1, the lead's decision 2): an implementation returns `ans a` (re-checked), an explicit `no`, or `open`; the flattened run asks over `plus P₀ P₁`, and on `open` or a rejected answer it asks the level-1 question itself (`inr q`), which is cited unless answered. `ImplSound` constrains only explicit `no`s |
| D5″ | `ImplDecides` | an implementation **decides**: with the level below answered on its path, it returns a checked answer or an explicit `no` (re-review H2). Without it, a do-nothing implementation is `ImplExact` and its composition "complete", while every run cites the level-1 question itself |
| D5′ | `ImplExact`, `CompleteProgE` | composition for completeness (review M3): `ImplExact` (under correct lower answers, an explicit `no` is true) gives `flatten_complete`. With pass-through, an implementation that never claims `no` is exact. v2's `ImplComplete` is dropped (superseded) |
| D6 | `Canonical` | a checker accepting at most one answer per question (rule 9c (a)) |
| D7 | `Refines` | a concrete run refines its tree: equal under every checked strategy admissible on the path (the pilots' `eval_eq`; closes review §10's refinement gap) |
| D8 | `Res`, `Answer`, `resSpec`, `report`, `Answer.Holds` | results; the answer type; the report; the meaning. **`invalidTower w` means `Invalid w`, the relation witness's data-level claim,** stated without a realization (review H2). `refused` comes from front ends, never from `report` (review L4) |
| D9 | `Correct`, `DecisiveOn`, `CompleteProg`, `OkComplete` | **the correct-answer form** (review H1): completeness under every correct strategy that is decisive on the program's own path; every question has a true answer |
| D10 | `Problems.sum`, `LeafFamily`, `Prog.inj` | the leaf sum, **indexed by presentations (data in `Type`), with a rank** (transcendence degree) bounding O0's recursion (review M2). **With pass-through, a top-level citation ranges over the composed class** (the nested `Problems.plus` of the leaf sum and every implemented class), not over leaves only (re-review H1) |
| D12 | `recomputeClass` | a class whose checker recomputes a verified procedure, **positives and negatives** (the S1 template; review H3) |
| D13 | `PessFaithful` | a yes/no class's `Pess` is exactly "no positive answer" (review M7) |
| D11 *(proposal; sign-off at S1/S3)* | `Lev`, `Real`, `DiffHom`, `AlgStep`, `MonoKind` (now with `general`, review L4), `MonoStep` (**no `regular` field**; `MonoStep.Regular` is a predicate), S11–S13 | levels, realizations, steps |

**Notes:**
- **`Problems.chk_sound` is a structure field.** An unsound checker does not type-check, so no
  run-time mutant can make one (§7.8).
- **`Real` is not a regularity test.** Appendix B's `irregular_real` builds a `Real` of an
  irregular level, `ℚ(t)` with `t′ = 0` (a new constant), over `C = AlgebraicClosure (RatFunc ℚ)`.
  This is the reviewer's H2 point, machine-checked. So `invalidTower` is stated at the data level
  (D8).

## 4. Statements for sign-off (Appendix A)

| # | name | statement | status |
|---|---|---|---|
| S1 | `run_pos` | positive results of a sound program hold, whatever the oracle | proved |
| S2 | `run_sound_of_cited` | if `Pess` holds for every cited question, the result holds; **no oracle soundness assumed** | proved |
| S3 | `flatten_sound` | soundness composes through an `ImplSound` implementation; `open` and rejected answers are passed through and cited (v2.1) | proved |
| S4 | `implSound_comp` | `ImplSound` implementations compose | proved |
| S5 | `cited_congr` | cited questions are a function of the program and of the checked answers on its path (rule 9c (b)) | proved |
| S6 | `cited_invariant` | with a canonical checker, cited questions depend only on which questions were answered (rule 9c (a)) | proved |
| S7 | `report_sound` | every answer of a sound program holds, `invalidTower` as its data-level claim | proved |
| S8 | `unknown_iff` | **both forms** (review H1, M6). For a complete program over an `OkComplete` class: goal ⟺ `pos` under every correct strategy decisive on the path, and ⟺ `pos` under some correct, everywhere-decisive strategy agreeing with the run's checked answers. The first form's ← uses S9 | proved |
| S9 | `exists_decisive_correct` | with `OkComplete` (every question has a TRUE answer), a correct, everywhere-decisive strategy agreeing with the run exists | proved |
| S10 | `inj_sound` | injection into the leaf sum preserves soundness | proved |
| S15 | `refines_sound` | a run refining a sound tree is sound | proved |
| S16 | `recomputeClass_canonical` | recomputation classes are canonical | proved |
| S17 | `unknown_premise_faithful` | with faithful `Pess`, an `unknown`'s premise is exactly "every cited question is false" | proved |
| S18 | `flatten_complete` | completeness composes through an exact implementation | proved |
| S19 | `ImplExact.toSound`, `completeE_toComplete` | exact ⟹ sound; exact-form completeness ⟹ correct-and-decisive-form completeness | proved |
| S20 | `no_passthrough` (re-review H2; the reviewer's proof) | under `ImplDecides`, if every level-0 question on the composed path is answered, no level-1 question is passed through: an `unknown` that cites an internal question also cites an unanswered lower question | proved |
| S11–S13 | `AlgStep.realize_branch`, `AlgStep.exists_branch`, `MonoStep.extends` (now with `hreg : s.Regular`) | D11's shapes | statements (`sorry`); **with D11, signed off at S1/S3** |
| S14 | `integrate_unknown_iff` (§4.1) | the headline goal | a goal, stated precisely; not in the draft (needs S1's `integrate`) |

**Axioms** (`#print axioms` on Draft v2.2, 2026-11-16):

| statement | axioms |
|---|---|
| `run_pos` | none |
| `run_sound_of_cited` | `[propext]` |
| `flatten_sound` | `[propext, Quot.sound]` |
| `implSound_comp` | `[propext, Quot.sound]` |
| `cited_congr` | `[propext]` |
| `cited_invariant` | `[propext]` |
| `report_sound` | `[propext]` |
| `unknown_iff` | `[propext, Classical.choice]` |
| `exists_decisive_correct` | `[propext, Classical.choice]` |
| `inj_sound` | `[propext, Quot.sound]` |
| `refines_sound` | none |
| `recomputeClass_canonical` | `[propext]` |
| `unknown_premise_faithful` | none |
| `flatten_complete` | `[propext, Quot.sound]` |
| `ImplExact.toSound` | none |
| `completeE_toComplete` | none |
| `no_passthrough` | `[propext, Quot.sound]` |

S11–S13 contain `sorry`, by design.

### 4.1 `integrate_unknown_iff`, stated precisely (S14; correct-answer form)

Let `T : ETower`, `f : T.top.E`, and:
- `Comp T`: the **composed class** of `T`, the nested `Problems.plus` of the presentation-indexed leaf
  sum (D10) and every implemented class of every level. A pass-through question of an implemented
  class can be cited (D5), so citations range over `Comp T`, not over leaves only (re-review H1);
- `spec T f : Prog (Comp T) (Res Cert W)`: the specification program (the flattened programs of all
  levels);
- `integrate T f := report libOracle (spec T f)`, refined per S1 (D7).

```lean
theorem integrate_unknown_iff (T : ETower) (f : T.top.E) {qs : List (Comp T).Q}
    (h : integrate T f = .unknown qs) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Real T.top C L) :
    (HasElementaryIntegralAnyConstants L (R.ρ f) ↔
      ∀ τ : Strategy (Comp T), Correct τ → DecisiveOn τ (spec T f) →
        ∃ c, (spec T f).eval τ = .pos c) ∧
    (HasElementaryIntegralAnyConstants L (R.ρ f) ↔
      ∃ τ : Strategy (Comp T), Correct τ ∧ (∀ q, τ q ≠ none) ∧
        (∀ q, stratOf libOracle q ≠ none → τ q = stratOf libOracle q) ∧
        ∃ c, (spec T f).eval τ = .pos c)
```

**Derivation (fixed per H1):** S14 is S8 at `p := spec T f`, `Goal := HasElementaryIntegralAnyConstants
L (R.ρ f)`. It needs two obligations:
1. **`CompleteProg Goal (spec T f)`**, i.e. completeness under every correct strategy decisive on
   the path. It is obtained per level in the exact form `CompleteProgE`, composed by S18
   (`flatten_complete`) through `ImplExact` implementations, and converted by S19
   (`completeE_toComplete`).
   - v1's transcendental instance is `runUW_int_iff_of_correct` (being merged to `main`, §9). It
     quantifies over `OracleCorrectAll` oracles: semantic correctness, as here.
2. **`OkComplete (Comp T)`**: every question of the composed class (every leaf class **and every
   implemented class**) has a *true* answer. This is excluded middle
   for yes/no classes with a semantic `no` answer (`Ok := ¬ Holds`), and finite-dimensionality for
   basis classes (O4, GAP-1). It is semantic, so it holds for **every** class, unlike v1's checker
   completeness (review H1). S9 then gives the first form's ← and the second form.

**What changed from v1:**
- v1's first form quantified over *checked*, *globally* decisive strategies, which was vacuous for
  every incomplete checker in the sum (review H1, machine-checked there). The correct-answer form
  with path-local decisiveness removes the scoping.
- `Pess` and `Ok` of **every class in `Comp T`** (leaf and implemented) must be realization-
  independent, so `R` enters only through `Goal`. That is an S1–S6 obligation, §6.3 (re-review H1).
- **For the iff to say something** beyond the tautology "elementary iff, with *is f elementary?*
  answered truthfully, the answer is yes", every implementation also proves `ImplDecides` (D5″).
  By S20, an `unknown` then cites an unanswered *leaf-level* question whenever it cites an internal
  one (re-review H2).

**Matches v1 and (a′):** S14 quantifies over correct answers (the ∀-choice form). `risch_unknown_iff`
is a stated instance of `runUW_int_iff_of_correct` (amendment v3, §9).

## 5. The Frac/Lvl instance diamond: the standard (unchanged from v1; L1, L2)

**Probes** (`~/scratch/adr34/DiamondProbe.lean`, `PilotNaive.lean`):
1. `[local reducible] levelDataK` is refused by Lean.
2. Rewriting a goal containing a provenance body works.
3. What fails is `cases`/`generalize` after unfolding.
4. The fully naive refinement proof compiles under the convention below.

**The standard:**
1. case-split on the folded goal first;
2. then `unfold` and `simp only` with the case equations;
3. never `cases`/`generalize` inside an unfolded body.

Proposed CLAUDE.md text in §10.

**Review L2's caveat:** the stage term written for the case split must match the unfolded
occurrence syntactically, including instance arguments. Stop trigger 4 (a third body) guards it.

**`stepExpR` against the 2× trigger** (L1):

| | `stepLogW` (naive refinement) | `stepExpR` |
|---|---|---|
| existing spec (soundness + case lemmas) | 125 | 95 |
| pilot, step-specific | 255 | 211 |
| **raw ratio** | **2.0×** | **2.2×** |
| net of the question-class definitions | 1.6× | 1.7× |

**Decided (lead, 2026-11-16):**
- the trigger metric stays **raw** going forward;
- **this `stepExpR` overrun (2.2× raw) is accepted once,** with its explanation: the question-class
  definitions, and the duplicated tail;
- **S1's estimates use the raw per-body figure:** about 210–255 lines × 10 bodies = 2,100–2,550
  lines, inside S1's 2,000–3,500.

The net figures above are kept for the record only.

## 6. What S0 leaves to later stages, and the obligations it fixes

### 6.1 The level interface, assigned item by item (review H4)

ARCHITECTURE v2.1 §2.6 defines the obligations O0–O11 and their kinds: **B** Bronstein's
hypothesis, **D** derived, **A** assumption on `k`, **P** prerequisite. S0 signs off none of them
as Lean structures. Each is signed off by the stage below, **with its sanity tests in that
stage's `Test/`**. The table is the binding assignment.

| item | kind | what is signed off | stage | sanity tests required there |
|---|---|---|---|---|
| **the level type** (`Lev`, `Real`) | — | D11a | **S1** (on `TowerK`/`Lvl`; `Realization T C L ≃ Real (towerLev T) C L`) | `ℚ(x)` with `d/dx`; `log x` and `eˣ` levels; `irregular_real` (kept as a control) |
| **a level's constant field** | A | `Lev.Const : Set E` with `D c = 0 ↔ c ∈ Const` decided, and `ConstCoords` on it | **S1** (ℚ) / **S2** (`QF`, `BQ`, `NF`) | `x ∉ Const`; `log 2 ∉` (formal); `√2 ∈ Const` over `QF 2` |
| **O0c** constant extensions, indexed by presentations (`ConstPres := (m : Poly ℚ) × IrrCert m`) | B | the level `k ⊗ ℚ[z]/(m)` on demand | **S2** | `QF 2`, `BQ (−1) 2`, an `NF` of degree 3 |
| **O0a** non-constant extensions, indexed by presentations (`AlgPres k := (f : Poly k) × IrrCert`) | B | the level `k[y]/(f)` on demand | **S6** (over transcendental `k`); **S3** (over constants: the curve presentations of ADRs 0011–0032) | `√x`; a Kummer step over `eˣ`; a refused reducible `f` |
| **O0r** regularization (relative algebraic closure `k′`, its certificate with a no-side, the new constant field) | B | `RegCert` and its soundness | **S3** (over constants: GI-S1, D-S10–12) / **S6** (non-constant) | `y² = x²` refused (reducible); `y² = 2` over ℚ(x) gives `k′ = ℚ(√2)(x)` |
| O1 arithmetic, normal form, zero test; `k` finitely generated over ℚ with explicit constants | A | the `Lev` instances | **S1** | — |
| O2 integration in `k` | B | the class (recomputation, D12) | **S1** (transcendental) / **S3** (curves over constants) | `∫ 1/x`, `∫ e^{−x²}` (no) |
| **O3** limited integration | D | **a generic construction over O4** (`liFromParam`'s shape) and its theorem | **S1** | `liFromParam`'s existing tests |
| O4 parametric RDE | B | the class (basis + completeness, `ParamRdeAns`) | **S1** / **S4** (curves) / **S6** | an empty solution space; a 2-dimensional one |
| **O5** PLD / μ | D | **a generic construction over O2 and O0** (B1's shape) and its theorem | **S1** (transcendental, B1) / **S5–S6** (curve levels) | QLog's existing tests |
| O6 structure / monomial test | P | the class (regular / relation / undecided) | **S1** (`checkTowerK`) / **S7** (algebraic steps) | `log x²` after `log x` (relation) |
| O7 factorization / irreducibility over `k` | A | certificates | **S2** (ℚ, `NF`: ADR 0033) / **S6** | — |
| O8 integral bases | A | `MaxCert` over `k[θ]` | **S3** (ℚ) / **S5** (radical, explicit) / **S6** | — |
| O9 places, expansions | A | `PlaceW` over `k(α)` | **S3** / **S6** | — |
| O10 residues τ_p | A | the resultant identity | **S5** | N1's `τ = ±½` |
| O11 divisors, principality, torsion | A | `L(D)`, torsion certificates | **S3** (number fields) / **S5** (ℚ(x): isotrivial reduction, lemma S) | E1, E2 of `spec/isotrivial.py` |

**S2's constants stage, scope note (the lead, 2026-11-17; no action now).** S2's constant fields
should also admit **purely transcendental constant fields `ℚ(c₁, …, cₖ)`** as levels. Their use, for
a later ADR, is a **conditional `notElementary`** (ADR 0026's follow-up F5). Recorded here and in
ARCHITECTURE.md's S2 row. **Revised (the lead, 2026-11-18), so that a conditional answer cannot be
vacuous** (the earlier wording, "under stated algebraic independence of the constants", let the run
state its own hypothesis, which for dependent constants such as `√2, ∛2` is false, making the answer
vacuous): (1) the only conditional hypothesis is a fixed statement, Schanuel's conjecture, stated
once in Lean and signed off, plus proved theorems (Lindemann–Weierstrass, Baker) where they apply;
the algorithm never states its own hypothesis; (2) an answer carries a checked certificate deriving
the independence it uses from that statement (e.g. ℚ-linear independence of the `αᵢ`;
multiplicative independence of rationals by factorization); (3) constants recognizable as algebraic
go into a number-field level, never into `ℚ(c)`; (4) conditional answers are a distinct result
kind, reported separately from unconditional verdicts. Details: ADR 0026, F5.

**Estimates for composition proofs (the lead, 2026-11-17).** Later stages' estimates should apply
a factor of about **2×** to composition proofs (assembling per-implementation obligations into an
interface instance, refinement through the composed implementation, the per-tree invariance and
fill-the-strategy arguments): in S1 (ADR 0036 §8, §12.12–§12.13) the actuals ran at about twice the
estimates for that work, and triggers 9 and 10 were raised for it.

**O3 and O5 are generic constructions** (ARCHITECTURE M1): S1 states them as theorems about
`liFromParam`/B1 over O0+O2+O4, not as provider obligations.

### 6.2 The leaf sum and the termination measure (review M2)

- **The index is a `Type` of presentations,** not of levels. `Lev : Type 1`, so `Problems.sum`
  over levels does not type-check (the reviewer's `ProbeLev.lean`).
- **D10b `LeafFamily`:** presentations `Idx` (with `DecidableEq`), their classes `cls`, and a rank.
  - The rank is the transcendence degree of the presentation's level over ℚ.
  - `Idx` is concretely a sum of presentation types: `TowerPres` (an `ETower`'s steps as data),
    `ConstPres`, `AlgPres`, `RegPres`, each with its checks (O7, O0r) and a total `mkLev : Idx →
    Lev`.
- **Termination:** `spec T f` is defined by well-founded recursion on rank. Every O0 call asks into a
  presentation of rank **strictly lower** than the asking level's:
  - a constant extension of `k` has the rank of `k`'s base, not `k`'s;
  - `k(α)` has `k`'s transcendence degree, i.e. that of the level *below* the asking `k(θ)`;
  - `k′` from O0r likewise.

  Integration in `k(α)` is a call at transcendence degree below `K = k(θ)(y)` (ARCHITECTURE §1).
  **S1 states the measure lemma** `rank (O0 call) < rank (asking level)` per presentation kind.
- **`Problems` has `DecidableEq Q`** (D1), so leaf sums over `DecidableEq` indices have decidable
  questions, as executable reports need.
- **Citations range over the composed class** `Comp T` (§4.1), not over leaves only. "Unknowns cite
  leaf questions" (ARCHITECTURE v2.1 §5's `q.IsLeaf`) no longer holds as stated. **With
  `ImplDecides` (S20), every `unknown` that cites an internal question also cites an unanswered
  question below it,** so the leaf-level questions remain the source of every `unknown` (re-review
  H1, H2).

### 6.3 Per-stage obligations (each stage ADR carries these proofs)

| obligation | where | why |
|---|---|---|
| **`ImplSound`** for every implementation of a level's questions | S1, S3–S6 | `flatten_sound`'s hypothesis, now only about **explicit `no`s**. Pass-through (v2.1) turns a never-answering implementation (`implNone`) into an `unknown`. But an implementation that *claims* `no` falsely (`implLiar`, Appendix B) still gives a wrong `notElementary` with nothing cited, and nothing checks it at run time (§7.12) |
| **`ImplExact`** for every implementation used in a completeness claim | S1 (before `integrate_unknown_iff`) | `flatten_complete`'s hypothesis |
| **`ImplDecides`** for every implementation used in a completeness, iff or never-`unknown` claim | S1 (before any such claim) | without it, a do-nothing implementation is exact and its composition "complete" (`implNone_exact`), while every run cites the level-1 question itself (re-review H2). `no_passthrough` (S20) gives the content back. Control: `implNone_not_decides`; honest: `implGood_decides` |
| **Prefer a checkable negative answer** (`.ans no`, re-checked) to an explicit `.no`; use `.no` only where the class has no checkable negative | all | a re-checked negative needs no `ImplSound` argument; every `recomputeClass` (D12) has one (re-review M1 (a)) |
| **Producers only at leaf oracles,** never inside an `Impl` | all | **The precise rule is "a producer never determines a `.no`"** (re-review M1 (b)): under pass-through, producer-supplied `.ans` candidates are re-checked and passed through on rejection, so they are harmless. The stricter rule is kept **because** it is easy to audit (no producer call in an implementation at all), and an implementation that calls a producer is one refactor away from letting it decide a `.no` |
| ~~Internal classes do not recompute the library's run~~ (**withdrawn in v2.1**) | — | With pass-through, a correct answer that a recomputing internal checker rejects is asked as a level-1 question, and any correct strategy answers it. So completeness (S18) no longer constrains internal checkers. Recomputation stays canonical (D12) |
| **`PessFaithful`**, with a question where `Pess` holds and one where it fails (rule 9b) | **every class that can be cited: every leaf class and every implemented class** (re-review H1) | a vacuous `Pess` makes `unknown` claim nothing (review M7) |
| **`OkComplete`** for **every class in `Comp T`** (leaf and implemented) | before S14 | S9's hypothesis over the composed class (re-review H1) |
| **`Refines`** per provenance body, under the §5 convention | S1 | D7; closes the spec/library gap |
| **Positives checked** (recomputation or differentiation) before any completeness claim, with a negative control for a wrong positive | S1 | review H3 |
| **`Pess`/`Ok` realization-independent for every class that can be passed through, i.e. every implemented class and every leaf class** | S1–S6 | with pass-through, an internal question can be cited, and the meaning of `unknown`, `(∀ q ∈ qs, Pess q) → NotElem`, must not depend on the realization (re-review H1; v2's "internal classes may depend on `C` but never become leaves" is **withdrawn**). The pilot shows one way (below) |

**The S1 templates, updated (review H3).** `PilotExp.lean` v2 now recomputes positives too:
- `chk (.rde g g') (.sol y) = decide (rde g g' = .sol y)`, and likewise for `down`'s `int`;
- `pilot_canonical : Canonical (probs …)` is proved;
- **negative controls:** a solution, and an integral, that the verified procedure did not return
  are rejected (`example … = false`).

It compiles: `stepExpRProg_sound` and `eval_eq` with `[propext, Classical.choice, Quot.sound]`.

**The pilot's `Pess`, made realization-independent (v2.2, re-review H1).** `PilotExp.lean` v2.2
restates `rdeNo`/`downNo` as **closed statements over every model**,
`∀ C', ¬ ∃ y : MO C' n, y′ + g·y = g′` (likewise for integration). No realization appears, and the
soundness proof specializes them to its own `C`. It compiles, with standard axioms, and soundness and
refinement are unchanged.

**The tower-data form** (no solution in `Lvl n`) is S1's choice. It needs the descent lemma
"no solution in `Lvl n` ⟹ none in `MO C n`". The library has only the converse (`rde_no_lvl`,
`P11b/Spec/RunWExp.lean:200`). **If S1 takes that form, the descent lemma (for the RDE and for
integration) is an S1 obligation.**

**Pass-through citation (review M3's option): adopted in v2.1** (the lead's decision 2).
- **The change:** D5 now has `IOut`, `Problems.plus` and the pass-through `flatten`. S3, S4 and S18
  are re-proved, and the axioms are tabled in §4.
- **The tests** (Appendix B):
  - **`implNone`** (never answers) now reports `unknown [inr 8]`, not `notElementary`: the lead's
    required test;
  - **`implBad`'s** wrong positive is re-checked away and passed through: `unknown [inr 6]`;
  - **`implLiar`** (claims `no` falsely) still reports `notElementary`. It is excluded only by
    `ImplSound` (`implLiar_not_sound`).
- **What remains a proof obligation:** explicit `no`s only.

### 6.4 Known limitation: decisiveness does not compose through a lower `.no` (the lead, 2026-11-17)

Found at ADR 0036's M4 (ADR 0036 §14.12). S0's `lift` reads an implementation's `.no` as no answer
(`none`). So a level-`n+1` program that asks a question whose level-`n` implementation says `.no` is
not decisive on the lifted strategy, and a per-level `step_decides`-style field (over checked
strategies decisive on the tree) says nothing about it; no other per-level field excludes an
unchecked answer there. **Consequence:** never-`unknown` and verdict-equality headlines (ADR 0036's
S26, S23, S25) cannot be proved for every instance of an interface of per-level fields; ADR 0036
states them for its concrete implementation `p11bLevel` instead (soundness, S24, stays generic).
**To address when a second instance needs generic headlines (S3 or later):** a vocabulary change
in S0, e.g. a `lift` variant (or a decisiveness notion) that treats a lower `.no` as decided, or a
field form of `step_decides` over strategies decisive except at lower `.no`s. Not needed before then.

## 7. Pre-sign-off checklist (re-run for v2)

### 7.1 Rule 9c table

| stage / checker | input | witness or problem data |
|---|---|---|
| `Prog` (any) | questions it asks | **computed** by the program from its inputs and the checked answers on its path (S5). For the top level: "computed from `f`" means by `spec T f` (its signature) with the fixed `libOracle` (review M4) |
| `Oracle` | proposed answers | **witness**, untrusted (re-checked by `stratOf`) |
| `stratOf` / `recheck` | `P.chk` | the class's checker (signed off with the class) |
| `Impl` | level-1 question; level-0 answers | problem data computed by the level-1 program; witnesses re-checked |
| `report` | the run's result and `cited` | computed |
| S8 / S14 | `τ` | **any** correct strategy (∀-choice), so no choice is hidden |
| S9 | `hok` | semantic answer-completeness (a hypothesis, stated, per class) |
| `Problems.sum` / `LeafFamily` | presentations | data, checked (O7, O0r) |
| D12 | `f` | the verified procedure (part of the library, not a producer) |
| D11 (proposal) | step data | certificates (O7 irreducibility; O6 regularity as S13's **hypothesis**) |

No problem data is supplied by a producer. **Rule 9c (b) holds by S5; (a) by S6 where canonical,
with S16 for recomputation classes; (a′) by S8.**

### 7.2 Degenerate settings (machine-checked: Appendix B)

| setting | what happens | test |
|---|---|---|
| a program asking nothing | nothing cited; its verdict stands | `#guard`s (`ret neg`, `ret pos`) |
| a silent oracle | every asked question cited | `#guard report silent (p1 3) = .unknown [3]` |
| a lying oracle | cited, not believed | `#guard cited liar (p1 4) = [4]` |
| a class whose checker accepts nothing (`Never`) | every asked question cited; **not `OkComplete`** (S9 inapplicable) | `#guard`; `never_not_okComplete` |
| **an implementation that never answers** (`implNone`) | **passed through: `unknown [inr 8]`** (v2.1). It is exact (`implNone_exact`), so S18 calls its composition "complete", **but it does not decide** | `#guard`s; `implNone_exact`; **`implNone_not_decides`** (v2.2) |
| **an implementation that claims `no` falsely** (`implLiar`) | wrong `notElementary`, nothing cited: excluded only by `ImplSound` | `#guard`s; **`implLiar_not_sound`** |
| a buggy implementation returning wrong positives (`implBad`) | re-checked away **and passed through:** `unknown [inr 6]` | `#guard`s |
| **an irregular level** | **has a `Real`** over an algebraically closed `C` | **`irregular_real`** (review H2) |
| **a wrong goal** | a program is not complete for it | **`p1_not_complete_true`** |
| **a wrong positive or negative for a recomputation class** | rejected | `#guard`s (`EvenR`) |
| characteristic `p` | the spec layer has no field; D11's statements assume `CharZero` | by statement |
| zero derivation | `irregular_real` is exactly this case: a `Real` exists; nothing claims otherwise any more | test |
| degenerate step witnesses | `AlgStep.irr`; `MonoStep.transc` | by structure fields |
| inputs outside the call-site shape | `ImplSound`/`ImplExact`/`CompleteProg` quantify over every strategy | by statement; `implNone`, `p1_not_complete_true` |

**Against each statement's own hypotheses:**
- S2 assumes only `SoundProg`;
- S3 assumes `SoundProg` and `ImplSound`;
- S8 assumes `CompleteProg` and `OkComplete`;
- S9 assumes `OkComplete`;
- S18 assumes `CompleteProgE` and `ImplExact`.

Each degenerate row above was checked against these.

### 7.3 Honest-input controls

| exit | honest input not rejected | test |
|---|---|---|
| cited (re-check) | honest oracle: nothing cited | `#guard`s |
| `notElementary` | an honestly refuted question gives `notElementary` | `#guard report honest (p1 3) = .notElementary` |
| completeness | `p1 n` is complete for "n even" | `p1_complete` |
| the iff | instantiated on `p1 3` | `example` (S8) |
| composition (soundness) | correct implementation gives the right answer | `#guard`s (`implGood`) |
| composition (completeness) | `implGood` is exact; the composed `flatten implGood (q1 n)` is complete | `implGood_exact`, `q1_complete`, `example` (S18) |
| `Pess` faithful | `even_pessFaithful`; `Pess` holds at 3, fails at 4 | `#guard`s |
| recomputation class | honest answers accepted | `#guard EvenR.chk 4 true = true` |

### 7.4 No unstated signatures

Every definition has its lemmas. D7's refinement is stated (S15) and instantiated by the two
pilots' `eval_eq`. S14 is stated in §4.1.

### 7.5 Path coverage

- **Both step kinds of the existing core flow through the spec:** the pilots instantiate D1, D2,
  D3, D7 and D12 on the real `stepLogW` and `stepExpR`.
- **The toy two-level test** flows through D4, D5, D5′, D8, D9 and D13, including completeness
  through `flatten`.
- **Still to be exercised by S1:** multi-level citation (a lower level itself a flattened tree).

### 7.6 Stand-ins

v1's stand-in, `Ok := True` for the pilots' positives, is **partly resolved.** The pilots now
*check* positives by recomputation (H3), but their `Ok` for positives is still `True`, because
soundness needs no more. **Before S1's completeness claim, S1 states positive meanings per class**
(§6.3).

### 7.7 Failure-site table

| failure site | what would go wrong | excluded by |
|---|---|---|
| an oracle's false answer believed | a wrong verdict | `stratOf_checked`, `run_pos` |
| an unchecked `no` trusted | a wrong `notElementary` | `run_sound_of_cited` |
| a lower level hands up a witness the upper checker rejects | an unsound composition | `flatten_sound`, `lift_checked` |
| an implementation that never answers, or answers wrongly | a wrong `notElementary` with nothing cited (v2) | `flatten_sound`, `path_flatten` (pass-through: the level-1 question is asked and cited; the implNone and implBad tests) |
| an implementation that claims `no` falsely | a wrong `notElementary` with nothing cited | `flatten_sound`, `ImplSound` (the implLiar tests show the hypothesis is necessary) |
| **an internal question cited with a realization-dependent pessimistic assumption** (re-review H1) | an `unknown` whose meaning depends on the realization | `report_sound`, `unknown_premise_faithful`, `PessFaithful` (the per-class obligations of §6.3, extended to every implemented class; the pilot's Pess is restated over every model) |
| **a do-nothing implementation passes `ImplExact`** (re-review H2) | completeness and the iff without content: every run cites the level-1 question itself | `no_passthrough`, `ImplDecides` (the implNone_not_decides control) |
| completeness lost through composition | an iff false at the top | `flatten_complete`, `ImplExact` |
| cited questions chosen, not computed | an `unknown` citing producer-chosen questions | `cited_congr`, `cited_invariant` |
| unchecked positives make classes non-canonical (review H3) | cited sets and completeness depend on junk positives | `recomputeClass_canonical` |
| an answer mislabelled | a meaning that does not hold | `report_sound` |
| **`invalidTower` claims "no realization" (false: review H2)** | a false meaning | `report_sound` (its meaning is the data-level Invalid parameter of `resSpec`; the irregular_real test refutes the old reading) |
| the iff's right-hand side depends on a choice | an iff about one classical choice | `unknown_iff` |
| the iff is vacuous (no decisive strategy; review H1) | a vacuous headline | `exists_decisive_correct`, `OkComplete` |
| a vacuous or wrong `Pess` (review M7) | an `unknown` that claims nothing | `unknown_premise_faithful`, `PessFaithful` |
| a concrete run drifts from its tree | spec theorems not about the library run | `refines_sound`, `Refines` |
| leaf citations from different presentations conflated | a mis-typed citation | `inj_sound` |
| composed levels lose soundness | an unsound top level | `implSound_comp` |
| an answer holds for one branch only (D11, proposal) | branch-dependent meaning | `AlgStep.realize_branch` |
| no realization exists (D11, proposal) | vacuous meanings | `AlgStep.exists_branch`, `MonoStep.extends` |

#### 7.7.1 Script output

```
ok   row an oracle's false answer believed: stratOf_checked, run_pos
ok   row an unchecked `no` trusted: run_sound_of_cited
ok   row a lower level hands up a witness the upper checker rejects: flatten_sound, lift_checked
ok   row an implementation that never answers, or answers wrongly: flatten_sound, path_flatten
ok   row an implementation that claims `no` falsely: flatten_sound, ImplSound
ok   row **an internal question cited with a realization-dependent pessimistic assumption** (re-review H1): report_sound, unknown_premise_faithful, PessFaithful
ok   row **a do-nothing implementation passes `ImplExact`** (re-review H2): no_passthrough, ImplDecides
ok   row completeness lost through composition: flatten_complete, ImplExact
ok   row cited questions chosen, not computed: cited_congr, cited_invariant
ok   row unchecked positives make classes non-canonical (review H3): recomputeClass_canonical
ok   row an answer mislabelled: report_sound
ok   row **`invalidTower` claims "no realization" (false: review H2)**: report_sound, resSpec
ok   row the iff's right-hand side depends on a choice: unknown_iff
ok   row the iff is vacuous (no decisive strategy; review H1): exists_decisive_correct, OkComplete
ok   row a vacuous or wrong `Pess` (review M7): unknown_premise_faithful, PessFaithful
ok   row a concrete run drifts from its tree: refines_sound, Refines
ok   row leaf citations from different presentations conflated: inj_sound
ok   row composed levels lose soundness: implSound_comp
ok   row an answer holds for one branch only (D11, proposal): AlgStep.realize_branch
ok   row no realization exists (D11, proposal): AlgStep.exists_branch, MonoStep.extends
failure-site check passed (20 rows, draft /home/claude/scratch/adr34/Draft.lean)
exit 0
```

**Rows that are only proof obligations.** The reviewer noted (M6) that a row passing the script
need not exclude anything in practice. Three rows exclude only by a stated per-stage obligation:
- `ImplSound`/`ImplExact`;
- `OkComplete`;
- `PessFaithful`.

§6.3 makes each a proof every stage ADR must carry, and the toy proofs show each is satisfiable
and refutable.

### 7.8 Mutation tables (v2.1: one run, both modes)

**The command:** `python3 scripts/mutate_common.py notes/decisions/0034-mutants.json --root
~/scratch/wt-adr34`, with the harness's **proofs-on mode** (signed off by the lead, 2026-11-16;
merged to `main` as `ad79b50`, record `3ca652b`). The run used that version (`6d3b0e5`):
- **executable mutants:** 26 proved helpers `sorry`'d, `#guard`s only;
- **`prop_mutants`:** proofs kept; caught if anything fails to compile.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 stratOf: no re-check: 3 #guard failures, 0 other errors -> caught
M2 cited: isSome: 16 #guard failures, 0 other errors -> caught
M3 cited: whole path: 7 #guard failures, 0 other errors -> caught
M4 report: unknown and notElementary swapped: 7 #guard failures, 0 other errors -> caught
M5 report: neg always notElementary: 4 #guard failures, 0 other errors -> caught
M7 path: drops the asked question: 16 #guard failures, 4 other errors -> caught
M8 eval: ignores the answer: 4 #guard failures, 4 other errors -> caught
M10 bind: ignores the answer: 4 #guard failures, 0 other errors -> caught
M11 inj: drops the answer: 1 #guard failures, 0 other errors -> caught
M12 report: pos reported as notElementary: 2 #guard failures, 0 other errors -> caught
M6 pass-through dropped on open: 3 #guard failures, 0 other errors -> caught
M9 flatten: no re-check: 2 #guard failures, 0 other errors -> caught
M13 pass-through dropped on rejected answers: 1 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 Checked := True: 0 #guard failures, 12 other errors -> caught (proofs on)
P2 AdmissibleOn := True: 0 #guard failures, 9 other errors -> caught (proofs on)
P3 SoundProg: negatives without admissibility: 0 #guard failures, 6 other errors -> caught (proofs on)
P4 Canonical := True: 0 #guard failures, 2 other errors -> caught (proofs on)
P5 ImplSound without AdmissibleOn: 0 #guard failures, 6 other errors -> caught (proofs on)
P6 Refines without AdmissibleOn: 0 #guard failures, 2 other errors -> caught (proofs on)
P7 resSpec: neg := True: 0 #guard failures, 2 other errors -> caught (proofs on)
P8 resSpec: invalid := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 Answer.Holds: unknown := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P10 Answer.Holds: unknown without Pess: 0 #guard failures, 1 other errors -> caught (proofs on)
P11 Answer.Holds: invalidTower := True: 0 #guard failures, 1 other errors -> caught (proofs on)
P12 PessFaithful := True: 0 #guard failures, 3 other errors -> caught (proofs on)
P13 Correct := True: 0 #guard failures, 7 other errors -> caught (proofs on)
P14 DecisiveOn := True: 0 #guard failures, 10 other errors -> caught (proofs on)
P15 CompleteProg without Correct: 0 #guard failures, 9 other errors -> caught (proofs on)
P16 CompleteProg: one direction only: 0 #guard failures, 7 other errors -> caught (proofs on)
P17 OkComplete := True: 0 #guard failures, 6 other errors -> caught (proofs on)
P18 ImplExact without Correct: 0 #guard failures, 6 other errors -> caught (proofs on)
P19 CompleteProgE without AdmissibleOn: 0 #guard failures, 3 other errors -> caught (proofs on)
P20 Real: constants dropped (D11, deferred): 0 #guard failures, 2 other errors -> caught (proofs on)
P21 MonoStep.Regular := True (D11, deferred): 0 #guard failures, 0 other errors -> survives (listed: D11 (MonoStep.Regular) is a proposal whose sign-off is deferred to S1; S13 is a sorry'd statement, so nothing proved uses it (debt of S1))
P22 DiffHom: deriv dropped (D11, deferred): 0 #guard failures, 0 other errors -> survives (listed: D11 (DiffHom.deriv) is a proposal whose sign-off is deferred to S3; S11–S13 are sorry'd (debt of S3))
P23 ImplDecides := True: 0 #guard failures, 5 other errors -> caught (proofs on)
P24 ImplDecides: explicit no not allowed: 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 22 caught, 2 listed survivors, 0 unexplained survivors []
exit 0
```

**Results:**
- **Executable mutants:** 13 of 13 caught, including three on the pass-through branches (M6, M9,
  M13).
- **Prop definitions (proofs on):** 22 of 24 caught (v2.2 adds P23, P24 on `ImplDecides`; both
  caught).
  - **Listed survivors P21 and P22** are in D11, which is deferred (S11–S13 are `sorry`). **They
    are debts of S1/S3.**
  - **P20** is caught only because a constructor's arity breaks (weak; S1's `Real` tests must catch
    it by meaning).
- **Not a mutant:** an unsound checker (`chk_sound` is a structure field; type-enforced).

### 7.9 Corpus reach

Not applicable: S0 adds no entry point.

### 7.10 Non-vacuity

- **S8's iff:** S9 under `OkComplete`. That is semantic, so it holds for every class whose answer
  type has a semantic `no` (review H1).
- **D11's realizations:** S12, S13 (with D11, at S1/S3).
- **Two meanings are realization-independent:** `invalidTower`'s `Invalid` and every `unknown`'s
  `Pess`. No vacuity through realizations arises.

### 7.11 Routing conservativity

Not applicable: S0 changes no routing.

### 7.12 CLAUDE.md checklist item 13: `ImplSound` and `ImplDecides` (signed off by the lead, 2026-11-16)

At the lead's request (2026-11-15), extended per review M3 and the re-review (H2, M1, M2). It is
**item 13** of CLAUDE.md's pre-sign-off checklist, because item 12 ("Negative controls are
non-vacuous") already exists on `main` (re-review M2):

> 13. **Implementations of a level's questions prove `ImplSound`, and `ImplDecides` for any
>     completeness claim.** Every stage ADR that implements a level's questions must prove
>     `ImplSound` for its implementations (`flatten_sound`'s obligation, ADR 0034): every explicit
>     `no` an implementation returns is true. **Prefer a checkable negative answer (`.ans no`,
>     re-checked); use `.no` only where the class has none.** An implementation that cannot decide
>     returns `open`; its question is passed through and cited (an `unknown`). But an implementation
>     that claims `no` falsely makes a composed run answer `notElementary` with nothing cited, and
>     nothing checks this at run time. **A producer never determines a `.no`;** the stricter rule
>     "untrusted producers sit only at leaf oracles, never inside an implementation" is kept,
>     because it is easy to audit and one refactor away from the precise one. **Any completeness,
>     `unknown`-iff or never-`unknown` claim also proves `ImplExact` and `ImplDecides`**
>     (`flatten_complete`'s and `no_passthrough`'s obligations): without `ImplDecides`, a
>     do-nothing implementation is exact and its composition "complete" while every run cites the
>     upper question itself. Every class that can be cited (every leaf and every implemented class)
>     has a realization-independent, faithful `Pess` (`PessFaithful`, with a question where it holds
>     and one where it fails). (Lead, 2026-11-15/16; ADR 0034 §6.3, §7.2, the `implNone`,
>     `implLiar` and `implNone_not_decides` tests.)

**Evidence** (Appendix B):
- **`implNone`** (never answers): `unknown [inr 8]`; `implNone_not_decides`;
- **`implLiar`** (claims `no` falsely): `.notElementary` with `cited = []`, and
  `implLiar_not_sound`;
- **`implGood`** (honest): `implGood_exact`, `implGood_decides`, and no pass-through (S20).

## 8. Plan notes (unchanged from v1 except L3)

### 8.1 S5's scoping runs in parallel with S1

The preparatory work can run in parallel with S1 because it uses neither D11 nor S1's definitions:
- classifying shape (c)'s 16 entries (C1, C2, neither; genus; on-curve vs above-curve);
- the isotrivial reduction's certificate design;
- lemma S and its good-reduction checks.

**Synchronization:** S5's build consumes S1's `Lev`/`Real` and S2's constants.

**S5's acceptance set** (re-review L4). `main`'s `e42d0a8` (ADR 0028R's status note) records that
shape (c)'s 16 Rubi entries are exactly the 16 G0X entries: genus 0 over ℚ(x), already decided by
`routeExpr4`. So the classification has a known outcome, **0 of 16 in C1/C2**, and **the corpus has
no in-class entry.**

S5's acceptance set is therefore **constructed genus-1 cases**:
- ARCHITECTURE §4.4's M1, M2, M4, M6, M7;
- N1 (C2, non-isotrivial, `notElementary` once its caveats are discharged) and N2;
- the isotrivial prototype's E1/E2.

Each comes with its expected answer and its derivation. S5's reach stop trigger is restated over
this set.

### 8.2 The analytic-model track (S8-A)

Noted, not scheduled. The reviewer adds (L3):
- a formal `notElementary` transfers to any analytic field that is a `Real` with constants ℂ, with
  no extra Liouville argument;
- the real work is branch-consistent evaluation for positives, and the irregular realizations in an
  uncountable `C` that H2 exposed.

### 8.3 Early source checks

Checked, and verified by the reviewer:
- **AEC Prop. VII.3.1** (printed p.192), with chapter VII's setting (complete with a discrete
  valuation; `K` and `k` perfect);
- **Serre–Tate §1 Lemma 2** (printed p.495).

Silverman 1983 and Néron: not available locally, and **not needed on the lemma-I route.**

**Mazur, for the dovetail without lemma I (review L3; *our reading*):**
1. Suppose every good rational `x₀` had `D₀` torsion.
2. By Mazur's theorem each such `D₀` (genus 1, over ℚ) is killed by `N = lcm(1, …, 12) = 27720`.
3. So the section `27720·D` of the elliptic surface meets the zero section in infinitely many
   fibres.
4. A section meeting the zero section infinitely often is the zero section. So `27720·D = 0`, and
   `D` is torsion.

Contrapositive: a non-torsion `D` has a good rational `x₀` with `D₀` non-torsion, so the dovetail
terminates. (Mazur 1977, *unverified*; not in `sources/`.)

## 9. Rule 9c: the audit, the fix, and the amendment

**The audit** (spike branch, `audit/AUDIT-9C.md`):
- v1's cited questions are computed by deterministic `combFam`;
- PLD yes-answers are not canonical;
- the iff's verdict is invariant.

**The fix: `runUW_int_iff_of_correct`** (with `runUW_int_iff_oracles`; `runUW_trueOracle_int_iff`
re-proved from it, statement unchanged). It is on branch `p11b-iff-any-oracle` (`106c553`):
- full `lake build` green (4,523 jobs);
- axioms `[propext, Classical.choice, Quot.sound]`;
- pre-flight passed;
- **merged to `main`** through `gate_merge.sh` (`4bcf2fe`, record `05865d5`, local CI passed, 2026-11-16).

**The amendment is now v3** (`RULE-9C-AMENDMENT.md`, review M4):
- "correct" throughout;
- (a′) admits "a stated instance of such a lemma in the library", so the unchanged
  `risch_unknown_iff` meets it as an instance of `runUW_int_iff_of_correct`;
- "computed from `f`" is defined as "by `spec T f` with the fixed library oracle".

## 10. Proposed CLAUDE.md text (for sign-off)

**Pre-sign-off checklist, item 13** (signed off, 2026-11-16): the `ImplSound`/`ImplDecides` item,
text in §7.12.

**Lean conventions (at S1):**
> - **Refinement proofs of provenance bodies** (ADR 0034 §5): case-split on the folded goal first
>   (`cases h : stage …`), then `unfold` the body and `simp only` with the case equations. Never
>   `cases`/`generalize` on a subterm inside an unfolded body: the motive is ill-typed at
>   reducible transparency (`Lvl (n+1)` is `Frac (Lvl n)` only through `levelDataK`), and Lean
>   refuses `[local reducible]` on `levelDataK`.

**The mutation harness's proofs-on mode** (§7.8): **signed off** (lead, 2026-11-16).
- branch `mutate-proofs-on`, with its self-test `scripts/test_mutate_common.py` (9 new cases with
  negative controls);
- merged through `gate_merge.sh` (`ad79b50`, record `3ca652b`, local CI passed, 2026-11-16).

## 11. Estimate and stop triggers

**S0's build:** D1–D10, D12, D13 and S1–S10, S15–S20 into `Risch/Spec/`, plus `Test/Spec*.lean`.
D11 is not moved; it goes to S1/S3.
- **The linter warnings** of the draft (about 59, mostly unreachable `first | …` alternatives in
  `flatten_ask` and `cont_eval_path`) are cleaned when moving into `Risch/Spec/`, so the build is
  warning-stable (re-review L2).
- **P20** (`Real.constants`, caught only by arity) remains **S1's debt** (§7.8).
- **Estimate:** 900–1,400 lines (the draft is 792 lines and the tests 315); 3–4 days.

**Stop triggers:**
1. any S1–S10 or S15–S19 proof fails when moved into the library;
2. the presentation-indexed sum (D10b) cannot carry the termination measure without a universe bump;
3. any `#guard` fails in `Test/`;
4. the §5 convention proves insufficient on a third body (`paramPrimX0`) in S1;
5. **(review L4; reworded in v2.2)** S14's obligations are not provable for S1's classes:
   `CompleteProgE` through `ImplExact` and `ImplDecides`; realization-independent, faithful `Pess`
   for every implemented class; or positives not checkable.

## 12. Changes in v2 (the review's findings → resolutions)

| finding | resolution |
|---|---|
| **H1** | D9 in the correct-answer form: `Correct`, path-local `DecisiveOn`, `CompleteProg`, `OkComplete`. S8 states both forms with real content (the first form's ← through S9); S9 is `exists_decisive_correct`. S14 and its derivation are restated (§4.1). v1's checker-completeness scoping is removed |
| **H2** | `invalidTower` means `Invalid w`, the data-level claim, without R (D8, S7). `MonoStep.regular` removed; `MonoStep.Regular` is a predicate and S13's hypothesis. The irregular `Real` is machine-checked (`irregular_real`) |
| **H3** | D12 `recomputeClass` with S16. The pilot v2 recomputes positives; `pilot_canonical`; negative controls for a wrong solution and a wrong integral. §6.3: positives checked before any completeness claim |
| **H4** | §6.1 assigns every interface item (O0c/O0a/O0r indexed by presentations, O1–O11, the constant field, O3/O5 as generic constructions) to its signing stage, with the sanity tests required there |
| **M1** | D11 deferred to S1/S3 as a proposal; its control `irregular_real`; the D11 mutant survivors recorded as S1/S3 debts |
| **M2** | D10b `LeafFamily`, presentation-indexed with a rank; §6.2's termination measure; `DecidableEq Q` in D1 |
| **M3** | D5′ `ImplExact`, `CompleteProgE`, `flatten_complete` (S18); §6.3's obligations (`ImplSound`, `ImplExact`, producers only at leaves); the pass-through option for the lead (adopted in v2.1, which also dropped `ImplComplete` and withdrew the internal-recomputation rule; `ImplDecides` restored decisiveness in v2.2) |
| **M4** | amendment v3; §7.1's "from `f`" row |
| **M5** | proofs-on mutation (§7.8 (b)): 20 caught, 2 D11 survivors recorded; the harness mode proposed for sign-off |
| **M6** | S8 now has content (two forms, via S9); the vacuity row cites `exists_decisive_correct` under the semantic `OkComplete`; §7.7.1's note on obligation-only rows |
| **M7** | D13 `PessFaithful`, S17; per-class obligation (§6.3); toy controls (`Pess` holds at 3, fails at 4) |
| **L1** | §5: raw and net both reported; the metric change put to the lead; S1's estimate from the raw figure |
| **L2** | §5: the caveat recorded; stop trigger 4 kept |
| **L3** | §8.3: the Mazur argument written out |
| **L4** | `MonoKind.general`; `refused`'s origin stated (D8b); stop trigger 5 |

### 12.1 Changes in v2.1 (the lead's decisions on v2, 2026-11-16)

| decision | change |
|---|---|
| (1) raw metric | §5: decided; the overrun accepted once; S1's estimate from the raw figure |
| (2) pass-through citation | D5: `IOut`, `Problems.plus`, `Prog.mapL`, the pass-through `flatten`, and the helper lemmas `cont_eval_path`, `path_flatten`. S3, S4 and S18 re-proved. `ImplComplete` dropped. Tests: `implNone` gives `unknown`, `implLiar` and `implLiar_not_sound` the residual obligation, `implBad` passed through. §6.3's internal-recomputation rule withdrawn. Item 12's text updated. Failure-site rows split |
| (3) proofs-on harness mode | §7.8: one run in both modes; the mode signed off and gated on branch `mutate-proofs-on` |

### 12.2 Changes in v2.2 (the targeted re-review of v2.1)

| finding | resolution |
|---|---|
| **H1** | realization-independence, `PessFaithful` and `OkComplete` extended to every implemented class (§6.3); S14 retyped over the composed class `Comp T` (§4.1); the pilot's `Pess` restated over every model (`PilotExp.lean` v2.2), with the tower-data form and its descent lemma left to S1; "never become leaves" withdrawn; the leaf framing corrected (D10, §6.2) |
| **H2** | D5″ `ImplDecides`, S20 `no_passthrough` (the reviewer's proof), `implNone_not_decides` (control) and `implGood_decides` (honest); `ImplDecides` a per-stage obligation (§6.3, item 13); the two failure-site rows |
| **M1** | item 13: prefer `.ans no`; "a producer never determines a `.no`", with the stricter rule kept and its reason |
| **M2** | item 13 (not 12); amendment v3 wording (`RULE-9C-AMENDMENT.md`): "proved in the library as an instance of such a lemma" (`runUW_int_iff_of_correct` is on `main`, `4bcf2fe`), and form (a) as invariance of the cited set over canonical checked answers (S6) |
| **L1** | §12's M3 row and stop trigger 5 corrected |
| **L2** | §11: linter cleanup at the build; P20 as S1's debt |
| **L3** | none needed |
| **L4** | §8.1: S5's acceptance set is constructed genus-1 cases |

**Statements changed in v2.2:** S14 (retyped over `Comp T`; obligations extended). **Added:** D5″
`ImplDecides` and S20 `no_passthrough`. **No other definition or statement changed**
(`diff Draft-v21.lean Draft.lean`: only the inserted D5″/S20 block; §7.8).

## Appendix A: `Draft.lean` (v2.2)

```lean
/-
ADR 0034 (S0) draft v2: the specification layer of the integrator architecture. DRAFT, not for
`main`. Definitions D1–D10 and D12–D13 for sign-off; statements S1–S10 and S15–S19 proved here.
D11 (levels, realizations, steps) is a PROPOSAL whose sign-off is deferred to S1 (Lev, Real,
MonoStep) and S3 (AlgStep, DiffHom) (review M1, H4); its statements S11–S13 are shapes (`sorry`).
Mathlib only; S1 connects it to `Risch`.
-/
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

/-! ## D11 (PROPOSAL; sign-off deferred to S1/S3): levels, realizations, steps -/

namespace Risch.S0

structure Lev where
  E : Type
  [fld : Field E]
  [deq : DecidableEq E]
  [cz : CharZero E]
  D : Derivation ℤ E E

attribute [instance] Lev.fld Lev.deq Lev.cz

/-- **D11a.** A realization of a level. NOT a regularity test: an irregular level can have one
over an algebraically closed `C` (Appendix B, `irregular_real`; review H2). -/
structure Real (k : Lev) (C L : Type) [Field C] [Field L] [Differential L] [Algebra C L] where
  ρ : k.E →+* L
  deriv : ∀ a, ρ (k.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L)
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

structure DiffHom (C L L' : Type) [Field C] [Field L] [Differential L] [Algebra C L] [Field L']
    [Differential L'] [Algebra C L'] where
  toAlgHom : L →ₐ[C] L'
  deriv : ∀ a, toAlgHom (a′) = (toAlgHom a)′

structure AlgStep (k : Lev) where
  f : Polynomial k.E
  irr : Irreducible f
  up : Lev
  emb : k.E →+* up.E
  emb_deriv : ∀ a, emb (k.D a) = up.D (emb a)
  y : up.E
  root : f.eval₂ emb y = 0
  gen : ∀ z : up.E, ∃ p : Polynomial k.E, z = p.eval₂ emb y

theorem AlgStep.realize_branch {k : Lev} (s : AlgStep k) {C L L' : Type} [Field C] [IsAlgClosed C]
    [Field L] [Differential L] [Algebra C L] [Field L'] [Differential L'] [Algebra C L']
    (R : Real k C L) (ι : DiffHom C L L') (r : L')
    (hr : s.f.eval₂ (ι.toAlgHom.toRingHom.comp R.ρ) r = 0)
    (hgen : IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ) ∪ {r}) = ⊤) :
    ∃ R' : Real s.up C L', R'.ρ s.y = r ∧ ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

theorem AlgStep.exists_branch {k : Lev} (s : AlgStep k) {C L : Type} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (r : L'), s.f.eval₂ (ι.toAlgHom.toRingHom.comp R.ρ) r = 0 ∧
      IntermediateField.adjoin C (Set.range (ι.toAlgHom.toRingHom.comp R.ρ) ∪ {r}) = ⊤ := by
  sorry

/-- Monomial kinds: log, exp, and ADR 0028's general (nonlinear) monomials `Dθ = η(θ)` (review L4). -/
inductive MonoKind (k : Lev) where
  | log (u : k.E) (hu : u ≠ 0)
  | exp (b : k.E)
  | general (η : Polynomial k.E)

/-- **D11d.** A monomial step: a PRESENTATION only (review H2: regularity is no longer a field, so an
undecided structure question can arise and be cited, and `invalidTower` is reachable). -/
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

/-- Regularity of a monomial step (no new constants), decided by O6; a hypothesis, not a field. -/
def MonoStep.Regular {k : Lev} (s : MonoStep k) : Prop :=
  ∀ a : s.up.E, s.up.D a = 0 → ∃ b : k.E, k.D b = 0 ∧ a = s.emb b

theorem MonoStep.extends {k : Lev} (s : MonoStep k) (hreg : s.Regular) {C L : Type} [Field C]
    [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L] (R : Real k C L) :
    ∃ (L' : Type) (_ : Field L') (_ : Differential L') (_ : Algebra C L') (ι : DiffHom C L L')
      (R' : Real s.up C L'), ∀ a, R'.ρ (s.emb a) = ι.toAlgHom (R.ρ a) := by
  sorry

end Risch.S0
```

## Appendix B: `Tests.lean` (v2.2)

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

/-- A correct implementation: ask `n` even, then `n/2` even; undecided below → `open`. -/
def implGood : Impl Even By4 := fun (n : ℕ) =>
  .ask (n : Even.Q) fun o => match o with
    | some true => .ask ((n / 2 : ℕ) : Even.Q) fun o' => match o' with
        | some b => .ret (.ans b)
        | none => .ret .open_
    | some false => .ret (.ans false)
    | none => .ret .open_

/-- A buggy implementation: always answers "divisible by 4". Wrong answers fail By4's re-check and
are passed through (asked as level-1 questions), not believed. -/
def implBad : Impl Even By4 := fun _ => .ret (.ans true)

def q1 (n : ℕ) : Prog By4 R0 :=
  .ask (n : By4.Q) fun o => match o with
    | some true => .ret (.pos ())
    | _ => .ret .neg

/-- Oracles over the composed class: level-0 questions answered (or not); level-1 pass-through
questions unanswered. -/
def honestP : Oracle (Problems.plus Even By4) := fun q => match q with
  | .inl n => some ((show ℕ from n) % 2 == 0)
  | .inr _ => none
def silentP : Oracle (Problems.plus Even By4) := fun _ => none

abbrev Q01 := (Problems.plus Even By4).Q
abbrev A01 := Answer Unit Unit Q01 Unit

#guard (flatten implGood (q1 8)).eval (stratOf honestP) = .pos ()
#guard (flatten implGood (q1 6)).eval (stratOf honestP) = .neg
#guard (flatten implGood (q1 8)).path (stratOf honestP) = [(.inl (8 : ℕ) : Q01), .inl (4 : ℕ)]
#guard cited honestP (flatten implGood (q1 6)) = []
-- a buggy implementation's wrong positive is re-checked away AND passed through: cited, so unknown
#guard (flatten implBad (q1 6)).eval (stratOf honestP) = .neg
#guard (report (Ref := Unit) honestP (flatten implBad (q1 6)) : A01) = .unknown [.inr (6 : ℕ)]
#guard (flatten implBad (q1 8)).eval (stratOf honestP) = .pos ()
-- undecided below: the level-0 question and the passed-through level-1 question are both cited
#guard cited silentP (flatten implGood (q1 8)) = [(.inl (8 : ℕ) : Q01), .inr (8 : ℕ)]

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

/-- **A broken implementation that never answers** (lead, 2026-11-16: pass-through citation). With
pass-through, its run asks the level-1 question itself; unanswered, it is CITED: the report is
`unknown`, not `notElementary` (v2's wrong verdict is gone). -/
def implNone : Impl Even By4 := fun (n : ℕ) => .ask (n : Even.Q) fun _ => .ret .open_

#guard (flatten implNone (q1 8)).eval (stratOf honestP) = .neg
#guard cited honestP (flatten implNone (q1 8)) = [(.inr (8 : ℕ) : Q01)]
#guard (report (Ref := Unit) honestP (flatten implNone (q1 8)) : A01) = .unknown [.inr (8 : ℕ)]

/-- **A broken implementation that CLAIMS `no`** (explicitly, falsely). Pass-through cannot help: an
explicit `no` is taken as a no, and the run reports a wrong `notElementary` for `8`. Only the proof
obligation `ImplSound` excludes this (`implLiar_not_sound`); it is not checked at run time. -/
def implLiar : Impl Even By4 := fun _ => .ret .no

#guard (report (Ref := Unit) honestP (flatten implLiar (q1 8)) : A01) = .notElementary
#guard cited honestP (flatten implLiar (q1 8)) = []
/-! ## v2: D9 (correct-answer completeness), the iff, exactness, faithful `Pess`, D12 -/

theorem even_okComplete : OkComplete Even := fun n => ⟨n % 2 == 0, by simp⟩

/-- Control: a class whose `Ok` is never satisfied is not `OkComplete` (S9 does not apply). -/
theorem never_not_okComplete : ¬ OkComplete Never := fun h => by
  obtain ⟨a, ha⟩ := h (0 : ℕ); exact ha

/-- D9 exercised: `p1 n` is complete for "n is even". -/
theorem p1_complete (n : ℕ) : CompleteProg (n % 2 = 0) (p1 n) := by
  intro σ hσ hd
  have hq : σ (n : Even.Q) ≠ none := hd _ (by simp [p1, Prog.path])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hq
  have hok := hσ _ _ hb
  simp only [p1, Prog.eval, hb]
  cases b <;> simp_all [Even, Prog.eval]

/-- Control: `p1 3` is NOT complete for the wrong goal `True`. -/
theorem p1_not_complete_true : ¬ CompleteProg True (p1 3) := by
  intro h
  have := (h (stratOf honest) (checked_correct (stratOf_checked honest))
    (fun q hq => by simp_all [p1, Prog.path, stratOf, honest, Even])).1 trivial
  obtain ⟨c, hc⟩ := this
  simp [p1, Prog.eval, stratOf, honest, Even] at hc

/-- S8 instantiated: after `silent`'s run on `p1 3` (an `unknown`), "3 is even" iff every correct
strategy decisive on the path answers `pos` (both false here). -/
example : (3 % 2 = 0 ↔ ∀ τ : Strategy Even, Correct τ → DecisiveOn τ (p1 3) →
    ∃ c, (p1 3).eval τ = .pos c) :=
  (unknown_iff (p1_complete 3) even_okComplete silent).1

theorem even_pessFaithful : PessFaithful Even (fun n => n % 2 = 0) := fun _ => Iff.rfl
-- a question where `Pess` holds and one where it fails (review M7)
#guard decide (Even.Pess (3 : ℕ))
#guard !decide (Even.Pess (4 : ℕ))

/-- `implGood` is exact: it never claims `no` (it answers or passes through). -/
theorem implGood_exact : ImplExact implGood := by
  intro n σ _ _ hno
  revert hno
  simp only [implGood, Prog.eval]
  cases h1 : σ (n : Even.Q) with
  | none => simp [Prog.eval]
  | some b =>
    cases b with
    | false => simp [Prog.eval]
    | true =>
      cases h2 : σ ((n / 2 : ℕ) : Even.Q) <;> simp [Prog.eval, h2]

/-- With pass-through, the never-answering `implNone` is exact (it never claims `no`). -/
theorem implNone_exact : ImplExact implNone := by
  intro n σ _ _ hno; simp [implNone, Prog.eval] at hno

/-- Control: `implLiar` is not sound (it claims `no` for `8`, divisible by 4). -/
theorem implLiar_not_sound : ¬ ImplSound implLiar := by
  intro h
  have := h (8 : ℕ) (stratOf honest) (stratOf_checked honest) (fun _ hq _ => by cases hq) rfl
  simp [By4] at this

/-- `flatten_complete` instantiated: the composed run `flatten implGood (q1 n)` is complete. -/
theorem q1_complete (n : ℕ) : CompleteProgE (n % 4 = 0) (q1 n) := by
  intro σ hσ hadm
  simp only [q1]
  cases h : σ (n : By4.Q) with
  | none =>
    have hp : n % 4 ≠ 0 := hadm (n : By4.Q) (by simp [q1, Prog.path]) h
    simp [Prog.eval, h, hp]
  | some b =>
    have hb := hσ _ _ h
    simp only [By4] at hb
    cases b <;> simp_all [Prog.eval]

example (n : ℕ) : CompleteProgE (n % 4 = 0) (flatten implGood (q1 n)) :=
  flatten_complete (q1_complete n) implGood_exact

/-- D12: a recomputation class (positives AND negatives recomputed): canonical, and a wrong positive
is rejected (review H3's negative control). -/
abbrev EvenR : Problems :=
  recomputeClass ℕ (fun _ => Bool) (fun n => n % 2 == 0) (fun n b => (b = true ↔ n % 2 = 0))
    (fun n => by simp) (fun n => n % 2 ≠ 0)
#guard EvenR.chk (4 : ℕ) true = true
#guard EvenR.chk (3 : ℕ) true = false   -- a wrong positive is rejected
#guard EvenR.chk (4 : ℕ) false = false  -- a wrong negative is rejected
example : Canonical EvenR := recomputeClass_canonical _ _ _ _ _ _

/-! ## v2: D11 controls (H2, M1): an IRREGULAR level that has a realization -/

/-- `ℚ(t)` with the ZERO derivation: `t` is a new constant (the level is irregular over `ℚ`). -/
noncomputable def kConst : Lev :=
  letI : DecidableEq (RatFunc ℚ) := Classical.decEq _
  { E := RatFunc ℚ, D := 0 }

abbrev C0 := AlgebraicClosure (RatFunc ℚ)

/-- **Review H2's point, machine-checked:** an irregular level (a constant `t ∉ ℚ`) has a
realization over an algebraically closed `C` (the new constant maps into `C`). So `invalidTower`
cannot mean "no realization exists"; v2 states it as the relation's data-level claim. -/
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

/-! ## v2.2: decisiveness (review of v2.1, H2) -/

/-- Control: `implNone` does not decide (the reviewer's proof). -/
theorem implNone_not_decides : ¬ ImplDecides implNone := by
  intro h
  rcases h (8 : ℕ) (stratOf honest) (stratOf_checked honest)
      (by intro x hx; simp [implNone, Prog.path, stratOf, honest] at hx ⊢) with ⟨a, ha, -⟩ | hno
  · simp [implNone, Prog.eval] at ha
  · simp [implNone, Prog.eval] at hno

/-- `implBad` is exact (never claims `no`) but does not decide either (its answers fail the check). -/
theorem implBad_exact : ImplExact implBad := by
  intro n σ _ _ hno; simp [implBad, Prog.eval] at hno

/-- Honest control: `implGood` decides. -/
theorem implGood_decides : ImplDecides implGood := by
  intro n0 σ hσ hd
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, n = n0 := ⟨n0, rfl⟩
  have h1ne : σ (n : Even.Q) ≠ none := hd _ (by simp [implGood, Prog.path])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h1ne
  have hbc : b = (n % 2 == 0) := by simpa using hσ _ _ hb
  left
  cases b with
  | false =>
    refine ⟨false, by simp [implGood, Prog.eval, hb], ?_⟩
    have : n % 2 ≠ 0 := by simpa using hbc
    show (false == (n % 4 == 0)) = true
    have : n % 4 ≠ 0 := by omega
    simp [this]
  | true =>
    have hn : n % 2 = 0 := by simpa using hbc.symm
    have h2ne : σ ((n / 2 : ℕ) : Even.Q) ≠ none := hd _ (by simp [implGood, Prog.path, hb])
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h2ne
    have hcc : c = ((n / 2) % 2 == 0) := by simpa using hσ _ _ hc
    refine ⟨c, by simp [implGood, Prog.eval, hb, hc], ?_⟩
    show (c == (n % 4 == 0)) = true
    subst hcc
    have h4 : (n % 4 = 0) ↔ ((n / 2) % 2 = 0) := by omega
    by_cases h : (n / 2) % 2 = 0
    · have h' : n % 4 = 0 := h4.2 h
      simp [h, h']
    · have h' : n % 4 ≠ 0 := fun e => h (h4.1 e)
      simp [h, h']

/-- With the level below answered honestly, `implGood`'s composition passes nothing through (S20). -/
example : ∀ q, Sum.inr q ∉ (flatten implGood (q1 8)).path (stratOf honestP) :=
  no_passthrough implGood_decides (stratOf_checked honestP) (q1 8)
    (fun x _ => by simp [stratOf, honestP])

end Risch.S0.T
```

## Appendix C: `PilotExp.lean` v2.2's classes, `Pess` and controls (reviews H3, re-review H1)

```lean
/-- v2.2 (re-review H1): realization-independent, as a closed statement over EVERY model (no
realization appears; `C'` is bound). A passed-through internal question may be cited, so its `Pess`
must not depend on the realization in which the answer's meaning is read. -/
def rdeNo (g g' : Lvl n) : Prop :=
  ∀ (C' : Type u) [Field C'] [IsAlgClosed C'] [CharZero C'],
    letI : Differential (MO C' n) := ⟨MD C' T'⟩
    ¬ ∃ y : MO C' n, y′ + emb C' n g * y = emb C' n g'

def downNo (a : Lvl n) : Prop :=
  ∀ (C' : Type u) [Field C'] [IsAlgClosed C'] [CharZero C'],
    letI : Differential (MO C' n) := ⟨MD C' T'⟩
    ¬ HasElementaryIntegralAnyConstants (MO C' n) (emb C' n a)

open Classical in
abbrev probs (rde : Lvl n → Lvl n → RdeOutX T')
    (hrno : ∀ g g', rde g g' = .no → rdeNo.{u} T' g g')
    (down : Lvl n → RunResU T') (hdno : ∀ a, down a = .no → downNo.{u} T' a) : Problems where
  Q := EQ n
  A := fun | .rde _ _ => RdeOutX T' | .down _ => RunResU T'
  Ok := fun
    | .rde g g', .no => rdeNo.{u} T' g g'
    | .rde _ _, .sol _ => True
    | .rde _ _, _ => False
    | .down a, .no => downNo.{u} T' a
    | .down _, .int _ _ _ => True
    | .down _, _ => False
  -- v2 (review H3): positives are RECOMPUTED too, so the checker accepts exactly the verified
  -- procedure's answer (canonical; `pilot_canonical`), and a wrong positive is rejected.
  chk := fun
    | .rde g g', .no => decide (rde g g' = .no)
    | .rde g g', .sol y => decide (rde g g' = .sol y)
    | .rde _ _, _ => false
    | .down a, .no => decide (down a = .no)
    | .down a, .int v l r => decide (down a = .int v l r)
    | .down _, _ => false
  chk_sound := by
    intro q a h
    cases q with
    | rde g g' =>
      cases a with
      | no => exact hrno g g' (of_decide_eq_true h)
      | sol y => trivial
      | _ => cases h
    | down a' =>
      cases a with
      | no => exact hdno a' (of_decide_eq_true h)
      | int v l r => trivial
      | _ => cases h
  Pess := fun
    | .rde g g' => rdeNo.{u} T' g g'
    | .down a => downNo.{u} T' a

-- …

/-! ### Canonicity (review H3) -/

theorem pilot_canonical : Canonical (probs T' rde hrno down hdno) := by
  intro q a b ha hb
  cases q with
  | rde g g' =>
    cases a <;> cases b <;> simp_all
  | down x =>
    cases a <;> cases b <;> simp_all

/-! ### Negative controls -/
/-- A wrong positive is rejected: a solution the verified RDE procedure did not return. -/
example (g g' y : Lvl n) (h : rde g g' ≠ .sol y) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') (.sol y) = false := by simp [h]
/-- A wrong integral is rejected. -/
example (a v : Lvl n) (l : List (ℚ × Lvl n)) (r : List (RootSumX n)) (h : down a ≠ .int v l r) :
    (probs T' rde hrno down hdno).chk (EQ.down a) (.int v l r) = false := by simp [h]
example (g g' : Lvl n) : (probs T' rde hrno down hdno).chk (EQ.rde g g') .err = false := rfl
example (g g' : Lvl n) (qs : List (PLDQ T')) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') (.undecided qs) = false := rfl
example (g g' : Lvl n) (h : rde g g' ≠ .no) :
    (probs T' rde hrno down hdno).chk (EQ.rde g g') .no = false := by simp [h]
```
