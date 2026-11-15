# ADR 0028, amendment R: routing G0X into the user-facing run (draft v1)

- **Status:** draft v1, for the lead's review brief (2026-11-14). Not signed off. Nothing in `Risch/`.
- **Branch:** `adr28-routing` (`~/scratch/wt-adr28r`). Lean draft: `~/scratch/adr28r/Draft.lean`
  (Appendix A), tests `~/scratch/adr28r/Tests.lean` (Appendix B).
- **Depends on:** ADR 0028 (all statements proved; X3–X5 milestone in the gate), ADR 0024
  (`routeExpr3`, on main).

## Summary

- **Decision proposed:** a new run `routeExpr4` that calls ADR 0024's `routeExpr3` first and acts
  **only where `routeExpr3` has no verdict** (a report or a refusal). There it runs ADR 0028's
  `runG0X` on the same `e`, and returns its answer unless `runG0X` refuses. `routeExpr3`, its
  definitions and its signed-off statements are **unchanged**, as ADR 0024 kept `routeExpr2`.
- **Definitions for sign-off:** R1 `Routed4`, R2 `routeExpr4`, R3 `Routed4.Holds` (the meaning:
  `routeExpr3`'s on `base`, ADR 0028's X9 on `g0x`), R4 `Routed4.verdict`.
- **Statements, all proved in the draft** (standard axioms):
  - R5 conservativity: where `routeExpr3` has a verdict, the run is `routeExpr3`'s answer;
  - R6 no answer lost and no flip: every verdict of `routeExpr3` is `routeExpr4`'s;
  - R7 where `runG0X` refuses, `routeExpr3`'s answer comes back;
  - R8 provenance (rule 9c): a `g0x` answer is `runG0X e`, after `routeExpr3` had no verdict, and is
    never a refusal;
  - R9 soundness under E2E's hypotheses (ADR 0024's W8a on `base`, ADR 0028's X-S7 on `g0x`).
- **Reach (checklist item 9, through Lean):** `routeExpr4` answers **all 16** G0X entries
  (10 `integral`, 6 `notElementary`, each as ADR 0028's table and Rubi's kind), where `routeExpr3`
  has no verdict on any of them; it changes nothing else (R7 with ADR 0028's X5 run).
- **Cost:** small. Stage R1 (definitions verbatim, statements, statement check and its negative
  control, `Test/` file) and stage R2 (corpus runners on `routeExpr4`, results, README, build log);
  caps 1 + 1 days, 200–400 Lean lines + Python 100–200.

## 1. Context and decision

ADR 0028 built `runG0X` standalone (the lead's answer 2: routing "in a later amendment once ADR
0024 has landed"). The 16 G0X corpus entries are reports through every routed entry point today
(`integrateExpr` `expRoot`; the router `report rootOverLog`).

- **Why a new run, not an edit of `routeExpr3`:** `routeExpr3` and its statements W6–W10 are
  signed off and checked verbatim by `Test/Adr24Statements.lean`; changing them reopens ADR 0024.
  A wrapper keeps them as they are and states its own conservativity (R5, R6), the pattern ADR 0024
  used for `routeExpr2`.
- **Why "no verdict" as the trigger,** not "a report of kind `rootOverLog`": `runG0X` refuses
  everything outside its class (X-S8 says it never refuses inside it), so asking it wherever
  `routeExpr3` has no verdict loses nothing and needs no report-kind bookkeeping. Every `routeExpr3`
  verdict is kept (R6), so no answer can be lost or flipped by construction.
- **Producers:** `routeExpr4` takes `routeExpr3`'s producers and adds none; `runG0X` is computed
  from `e` alone (rule 9c).

## 2. Definitions and statements (Lean text: Appendix A)

| id | name | content | status |
|---|---|---|---|
| R1 | `Routed4` | `base (r : Routed3 e)` or `g0x (r : G0XResult e)` | for sign-off |
| R2 | `routeExpr4` | `routeExpr3` first; only on no verdict, `runG0X e`; a refusal gives `routeExpr3`'s answer back | for sign-off |
| R3 | `Routed4.Holds` | `routeExpr3`'s meaning (ADR 0024 Q6) on `base`; ADR 0028's X9 on `g0x` | for sign-off |
| R4 | `Routed4.verdict` | `routeExpr3`'s on `base`; `integral` / `notElementary` / none on `g0x` | for sign-off |
| R5 | `routeExpr4_base_of_verdict` | conservativity | proved |
| R6 | `routeExpr4_verdict_of` | no answer lost, no flip | proved |
| R7 | `routeExpr4_base_of_refused` | a `runG0X` refusal gives `routeExpr3`'s answer | proved |
| R8 | `routeExpr4_g0x` | provenance: `r = runG0X e`, after no verdict, never a refusal | proved |
| R9 | `routeExpr4_sound` | every answer holds (R3) under E2E's hypotheses | proved |

## 3. Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `pr`, `pr2` | `routeExpr3` (passed through unchanged) | witnesses (ADR 0014/0017's untrusted producers' offers) |
| `e` | `routeExpr4`, `routeExpr3`, `runG0X` | problem data |
| the G0X problem `P` | `runG0X` | computed from `e` by `toG0X` (ADR 0028, signed off) |

No problem data is supplied; R8 states the provenance of every `g0x` answer.

### 2. Degenerate settings (machine-checked in Appendix B where feasible)

| setting | outcome | check |
|---|---|---|
| `routeExpr3` has a verdict (`e = x`) | `routeExpr3`'s answer, not `g0x` | `#guard`s; R5, R6 |
| `runG0X` refuses: `b` a square (O3, `(x − 2)/√(eˣ + x²)`, elementary) | `routeExpr3`'s answer back, no `notElementary` | `#guard`s; R7 |
| `runG0X` refuses: `b = 0` (`√(eˣ)`, hyperexponential) | `routeExpr3`'s answer back | `#guard`s; R7 |
| empty producers | `routeExpr3` may lose its own producer-based answers, never `routeExpr4`'s relation to them | R6 holds for any producers |
| characteristic `p`, zero derivation, constant inputs | inherited: R9's hypotheses are E2E's (`X′ = 1`, characteristic 0 from `C`) | R9 |

### 3. Honest-input controls

- The `notElementary` exit: R-exp-1226 `(eˣ + 1)/√(x + eˣ)` (elementary) is answered `integral`, not
  `notElementary`; `e = x` keeps `routeExpr3`'s `integral`.
- The fall-back: O3 (elementary, outside G0X by the guard) is not answered by `g0x`.

### 4. No unstated signatures

Every definition has a stated role and every claim a statement (R5–R9), all proved in the draft.

### 5. Path coverage

`routeExpr4` has three exits: `base` after a verdict (R5), `base` after a refusal (R7), and `g0x`
(R8, R9). End-to-end on the target class: R-exp-1226 and R-exp-1248, R-exp-1255 (`n = 3`) flow
through `routeExpr3` (no verdict), `runG0X` (`toG0X`, the chain), to a `g0x` answer (Appendix B).

### 6. Stand-ins

None in the statements. The tests and the reach run use empty producers (witnesses): R6 makes
`routeExpr4` keep `routeExpr3`'s verdicts for any producers, and on the 16 G0X entries the recorded
runs with the real producers give reports (`corpus/route_results.json`, `corpus/explog_expr_results.json`).

### 7. Failure-site table

| failure site | what goes wrong | excluded by |
|---|---|---|
| a `routeExpr3` verdict replaced by a G0X answer | an answer lost or flipped | `routeExpr4_base_of_verdict`, `routeExpr4_verdict_of` |
| a `runG0X` refusal surfacing as the run's answer | a report lost | `routeExpr4_base_of_refused`, `routeExpr4_g0x` |
| a G0X answer on a problem not computed from `e` | rule 9c | `routeExpr4_g0x` |
| a wrong G0X answer reaching the user | unsound | `routeExpr4_sound` |

`python3 scripts/check_failure_sites.py <this file> --section "7. Failure-site table" --draft
~/scratch/adr28r/Draft.lean`: 4 rows ok, "failure-site check passed", exit 0.

### 8. Mutation table (shared harness `scripts/mutate_common.py`, spec `~/scratch/adr28r/mutants.json`)

`python3 scripts/mutate_common.py ~/scratch/adr28r/mutants.json` (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 never route to G0X: 4 #guard failures, 0 other errors -> caught
M2 runG0X tried before routeExpr3's verdict: 0 #guard failures, 0 other errors -> survives (required by routeExpr4_base_of_verdict, routeExpr4_verdict_of: R5/R6: where routeExpr3 has a verdict the run is routeExpr3's (no corpus or test input has both a routeExpr3 verdict and a G0X answer))
M3 a G0X refusal surfaces: 2 #guard failures, 0 other errors -> caught
M4 G0X notElementary read as integral: 2 #guard failures, 0 other errors -> caught
M5 G0X integral dropped: 1 #guard failures, 0 other errors -> caught
M6 G0X runs only where routeExpr3 answers: 4 #guard failures, 0 other errors -> caught
summary: 5 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors []
```

- **M2** (`runG0X` asked before `routeExpr3`'s verdict) is caught by no `#guard`: no input has both
  a `routeExpr3` verdict and a G0X answer. It is what R5/R6 exclude. Rule 7's debt is already
  discharged: with M2 applied and the proofs kept, R5's proof fails (`unsolved goals`, draft line
  60), and so do R8's and R9's.

### 9. Corpus reach through the Lean entry points

- **Measured in Lean** (`~/scratch/adr28r/reach16.py`: the draft's `routeExpr4` and `routeExpr3`,
  empty producers, each entry through the library's sugar, one `lake env lean` file, 124 s): on the
  16 G0X entries `routeExpr3` has no verdict and `routeExpr4` answers all 16 as ADR 0028's table
  (10 `integral`, 6 `notElementary`); 0 verdicts lost or changed.
- **The other 244 corpus entries with an expression:** ADR 0028's X5 run (`corpus/G0X_RESULTS.md`)
  shows `runG0X` refuses every one of them, so by R7 `routeExpr4` is `routeExpr3` there. A direct
  Lean run of `routeExpr3` on all 260 entries hit its 50-minute limit (interpreted `integrateExpr`
  is slow on some entries outside the class); stage R2's runners measure it with the compiled
  checks and per-entry limits.
- **With the real producers:** the recorded router results give `report rootOverLog` on all 16
  (`corpus/route_results.json`); R6 keeps every `routeExpr3` verdict for any producers.

## 4. Corpus impact (rule 14)

- The 16 G0X entries go from report (`rootOverLog`) to ADR 0028's answers (10 `integral`,
  6 `notElementary`), each of Rubi's kind. No `integral` / `notElementary` flip: R6, and the reach
  run.
- Results files to change at stage R2: the routed runners' (`scripts/run_route_corpus.py`,
  `scripts/run_norm_route_corpus.py`) on `routeExpr4`, with old/new recorded in the build log.

## 5. Stages, caps, stop triggers

| stage | content | lines | cap |
|---|---|---|---|
| R1 | `Risch/Route/Run4.lean` (R1–R4 verbatim, R5–R9); `Test/Adr28RStatements.lean` and its negative control (trust base: sign-off); `Test/Route4Checks.lean` (Appendix B) | 200–400 | 1 day |
| R2 | the routed corpus runners on `routeExpr4` (and `routecheck`, if the lead wants it there); results; README; build log | Python 100–200 | 1 day |

**Stop and report:** any statement or definition has to change; any routed verdict of
`routeExpr3` differs under `routeExpr4` on the corpus (R6 says none can); reach on the 16 drops
below 16; a stage exceeds its cap.

## 6. Questions for the lead

1. **A new run `routeExpr4`** (recommended; `routeExpr3` and ADR 0024 untouched), or an edit of
   `routeExpr3` (reopens ADR 0024's signed-off W6–W10)?
2. **Record as an amendment of ADR 0028** (this file), or reserve a new ADR number (rule 14b)?
3. **`routecheck`** (ADR 0017's compiled routed check, run by local CI on `Risch/Route/` changes):
   extend it to `routeExpr4` at stage R2, or leave it on `routeExpr3`?
4. **User-facing default:** should README and the front ends name `routeExpr4` as the run, as
   ADR 0024 did for `routeExpr3`?

## Appendix A: the Lean draft v1 (`~/scratch/adr28r/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0028, amendment R (draft v1): routing G0X into the user-facing run

`routeExpr4` calls ADR 0024's `routeExpr3` first and acts only where it has **no verdict** (a
report or a refusal): there it runs ADR 0028's `runG0X` (standalone, signed off) on the same
`e`, and returns its answer unless `runG0X` refuses. `routeExpr3` is unchanged (as ADR 0024
kept `routeExpr2`). Definitions R1–R4 for sign-off; statements R5–R9, proved in this draft.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.NLM
open scoped Differential

/-- **R1.** The answer of the extended run: `routeExpr3`'s (`base`), or `runG0X`'s on `e`. -/
inductive Routed4 (e : Expr) where
  | base (r : Routed3 e)
  | g0x (r : G0XResult e)

/-- **R2. The run.** `routeExpr3` first; only where it has no verdict, `runG0X e`; a refusal of
`runG0X` gives `routeExpr3`'s answer back. -/
def routeExpr4 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed4 e :=
  match (routeExpr3 pr pr2 e).verdict with
  | some _ => .base (routeExpr3 pr pr2 e)
  | none =>
    match runG0X e with
    | .refused _ => .base (routeExpr3 pr pr2 e)
    | r => .g0x r

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **R3. The meaning**: `routeExpr3`'s on `base`, ADR 0028's X9 on `g0x`. -/
def Routed4.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed4 e → Prop
  | .base r => r.Holds C S X
  | .g0x r => r.Holds S X

end Meaning

/-- **R4. The verdict.** -/
def Routed4.verdict {e : Expr} : Routed4 e → Option Bool
  | .base r => r.verdict
  | .g0x (.integral ..) => some true
  | .g0x (.notElementary ..) => some false
  | .g0x (.refused _) => none

/-- **R5 (conservativity).** Where `routeExpr3` has a verdict, the extended run is `routeExpr3`'s
answer. **Proved.** -/
theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}
    (h : (routeExpr3 pr pr2 e).verdict = some b) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4; rw [h]

/-- **R6 (no answer lost, no flip).** A verdict of `routeExpr3` is `routeExpr4`'s. **Proved.** -/
theorem routeExpr4_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr3 pr pr2 e).verdict = some b) : (routeExpr4 pr pr2 e).verdict = some b := by
  rw [routeExpr4_base_of_verdict pr pr2 e h]; exact h

/-- **R7 (where it acts).** Where `routeExpr3` has no verdict and `runG0X` refuses, the extended
run is `routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_refused (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} (hr : runG0X e = .refused msg) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4; rw [h]; simp only; rw [hr]

/-- **R8 (provenance, rule 9c).** A `g0x` answer is `runG0X e`, computed from `e` alone, after
`routeExpr3` had no verdict; never a refusal. **Proved.** -/
theorem routeExpr4_g0x (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by
  unfold routeExpr4 at h
  split at h
  · cases h
  · rename_i hv
    refine ⟨hv, ?_⟩
    revert h
    cases hrun : runG0X e with
    | refused m => intro h; cases h
    | integral P hP v c₀ w => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩
    | notElementary P hP j m => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **R9 (soundness).** Under E2E's hypotheses every answer of the extended run holds (R3): ADR
0024's W8a on `base`, ADR 0028's X-S7 on `g0x`. **Proved.** -/
theorem routeExpr4_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X := by
  generalize hr : routeExpr4 pr pr2 e = r
  cases r with
  | base r =>
    have : r = routeExpr3 pr pr2 e := by
      unfold routeExpr4 at hr
      split at hr
      · injection hr with h; exact h.symm
      · split at hr
        · injection hr with h; exact h.symm
        · cases hr
    subst this
    exact routeExpr3_sound pr pr2 e hconst hC S X hX hgen hdef
  | g0x r =>
    obtain ⟨-, rfl, -⟩ := routeExpr4_g0x pr pr2 e r hr
    exact runG0X_sound e hconst hC S X hX hgen hdef

end Sound

end Risch.Route
```

## Appendix B: the tests v1 (`~/scratch/adr28r/Tests.lean`, verbatim; all pass, 32 s)

```lean

/-! ## Appendix B: tests (draft v1) -/

namespace Risch.Route.R4Tests

open Risch.Build Risch.NLM Risch.Route

/-- Empty producers (witnesses only; R6 holds for any). -/
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- R-exp-1226: `(eˣ + 1)/√(x + eˣ)` (Rubi: elementary). -/
def eI : Expr := .mul (.add (.exp .x) (.rat 1)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1248: `x·eˣ/√(x + eˣ)` (Rubi: no result). -/
def eN : Expr := .mul (.mul .x (.exp .x)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1255: `x/(x + eˣ)^{1/3}` (`n = 3`, Rubi: no result). -/
def eN3 : Expr := .mul .x (rpow (.add .x (.exp .x)) (-1/3))
/-- O3 (ADR 0028's guard control): `(x − 2)/√(eˣ + x²)`, elementary; `b = x²` is a square, so
`runG0X` refuses and the run keeps `routeExpr3`'s answer. -/
def eO3 : Expr := .mul (.add .x (.rat (-2))) (rpow (.add (.exp .x) (.zpow .x 2)) (-1/2))
/-- Degenerate: `b = 0`, `√(eˣ)` (hyperexponential; `runG0X` refuses). -/
def eB0 : Expr := rpow (.exp .x) (1/2)

def isG0X {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false

-- the G0X class: routeExpr3 has no verdict, routeExpr4 answers with runG0X's answer
#guard (routeExpr3 pr0 pr20 eI).verdict = none
#guard (routeExpr4 pr0 pr20 eI).verdict = some true
#guard isG0X (routeExpr4 pr0 pr20 eI)
#guard (routeExpr4 pr0 pr20 eN).verdict = some false
#guard (routeExpr4 pr0 pr20 eN3).verdict = some false
-- conservativity: where routeExpr3 answers, routeExpr4 is routeExpr3 (honest input `x`)
#guard (routeExpr3 pr0 pr20 .x).verdict = some true
#guard (routeExpr4 pr0 pr20 .x).verdict = some true
#guard !isG0X (routeExpr4 pr0 pr20 .x)
-- runG0X refuses: routeExpr3's answer back (O3, and the degenerate b = 0)
#guard !isG0X (routeExpr4 pr0 pr20 eO3)
#guard (routeExpr4 pr0 pr20 eO3).verdict = (routeExpr3 pr0 pr20 eO3).verdict
#guard !isG0X (routeExpr4 pr0 pr20 eB0)
#guard (routeExpr4 pr0 pr20 eB0).verdict = (routeExpr3 pr0 pr20 eB0).verdict

end Risch.Route.R4Tests
```
