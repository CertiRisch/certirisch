# Project plan: a verified Risch procedure in Lean 4

**Version:** 0.1 (planning)
**Date:** 2026-10-29
**Companion documents:** `notes/feasibility.md` (why the scope is what it is),
`bibliography/README.md` (reading order), `sources/SOURCES.md` (local PDFs).

---

## 1. Vision

Build a Lean 4 library and executable that, for a precisely defined class of
elementary functions, either

- returns an elementary antiderivative `F` together with a proof `F' = f`, or
- returns a machine-checked proof that no elementary antiderivative exists.

The first complete target is the **transcendental elementary case** (towers of
exponentials and logarithms over a field with decidable constants). The
algebraic case is a separate, research-level track.

The long-term artifact is a reference implementation: a mathematically
transparent, formally verified Risch algorithm that other computer algebra
systems can test against and learn from.

---

## 2. What is in scope (and what is not)

| Track | Scope | Status |
|---|---|---|
| **v0** | Differential algebra foundations + Liouville's theorem + first non-elementarity proof | Planned |
| **v1** | Rational integration + transcendental Risch (exp/log towers) + certificates | Planned |
| **v2** | Restricted algebraic extensions (simple radicals, genus 0/1) | Research |
| **v3** | General algebraic case (divisors, Jacobians, torsion bounds) | Open research |
| **Out of scope** | Definite integrals, special functions (erf, li, elliptic), numerical integration, general differential Galois theory | Not in v1 |

The project does **not** claim to decide integrability for every elementary
expression in the unrestricted sense. Richardson's theorem rules that out; see
`notes/feasibility.md` §2.1. It claims a verified decision procedure for the
class it covers, with explicit hypotheses.

---

## 3. Architecture

```
risch/
├── lakefile.toml
├── lean-toolchain
├── Risch.lean                     -- root import
├── Risch/
│   ├── DifferentialAlgebra/
│   │   ├── Basic.lean             -- derivations, constants, differential fields
│   │   ├── Monomial.lean          -- primitive / exponential / logarithmic monomials
│   │   ├── Tower.lean             -- elementary towers, height, regularity
│   │   └── Liouville.lean         -- Liouville's theorem and corollaries
│   ├── Rational/
│   │   ├── Hermite.lean           -- Hermite reduction
│   │   ├── RothsteinTrager.lean   -- logarithmic part
│   │   └── Correctness.lean
│   ├── Risch/
│   │   ├── PolynomialPart.lean
│   │   ├── Residue.lean
│   │   ├── RDE.lean               -- Risch differential equation
│   │   ├── Limited.lean           -- limited integration
│   │   └── Transcendental.lean    -- top-level algorithm + correctness
│   ├── Certificate/
│   │   ├── Basic.lean             -- certificate language
│   │   ├── Checker.lean           -- trusted checker
│   │   └── Soundness.lean
│   ├── Examples/
│   │   ├── Gaussian.lean          -- ∫ exp(-x²) is not elementary
│   │   ├── SinOverX.lean          -- ∫ sin x / x is not elementary
│   │   └── Positive.lean          -- a gallery of verified antiderivatives
│   └── Meta/
│       ├── Elab.lean              -- notation / tactics if needed
│       └── NormNum.lean           -- small normalization helpers
├── Test/
│   ├── Smoke.lean                 -- sanity tests for d/dX on ℚ(X): X′ = 1, c′ = 0, X not constant
│   └── Corpus/                    -- generated from SymPy / Rubi / Bronstein
├── Bench/
├── notes/
│   ├── feasibility.md
│   ├── formal-spec.md
│   └── lemma-map.md
└── bibliography/
```

### Design principles

1. **Small trusted checker.** The certificate checker should be a few hundred
   lines, with no `sorry` and an explicit axiom audit.
2. **Producer/checker separation.** The search procedure may use automation,
   heuristics, or even an external CAS; its output is checked.
3. **Executable and provable.** Every algorithm has a `def` for computation
   and a theorem relating it to the specification. Avoid `native_decide` for
   mathematical claims unless the underlying decision procedure is proved
   correct.
4. **Pin Mathlib.** `lean-toolchain` and `lake-manifest.json` are committed.
   Upgrades are deliberate, not automatic.
5. **No hidden axioms.** CI runs `#print axioms` on the headline theorems and
   fails on `sorryAx` or unexpected axioms.

---

## 4. Formal specification (sketch)

This is a sketch of the intended Lean API, not compilable code. The exact
definitions are the first design task; see `notes/formal-spec.md`.

### 4.1 Differential fields

```lean
namespace Risch

open scoped Differential

/-- A differential field is a field with a derivation over `ℤ`.
Mathlib supplies `Differential`, `DifferentialAlgebra`, and `logDeriv`. -/
variable {K : Type*} [Field K] [Differential K]

/-- The constant subfield `ker D`. -/
def Constants (K : Type*) [Field K] [Differential K] : Subfield K where
  carrier := {x | x′ = 0}
  -- closed under +, -, *, / (the last because D(x⁻¹) = -x⁻² D(x))
```

We do **not** define `HasDerivation K := Derivation K K K`: that type is
`K`-linear, and since the algebra map `K → K` is the identity it kills every
element, so the only such derivation is zero.  The base ring has to be `ℤ`
(equivalently `ℚ` in characteristic zero).

Mathlib `v4.35.0` already provides `Differential`, `logDeriv`, the
`IsLiouville` predicate, and a proof that finite-dimensional (in particular
algebraic) extensions are Liouville.  The transcendental tower case is ours.

### 4.2 Monomial extensions

Decisions: `notes/decisions/0002-base-field.md`. Definitions:
`notes/formal-spec.md` §2–§3. All fields live inside an ambient `L`, and the
base of each step is an `IntermediateField` (spec §7 Q3 is still open, so
this may change). Structures that carry data are `Type`-valued; existence is
`Nonempty`.

```lean
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]

/-- How a monomial's derivative is given (formal-spec §2.1). -/
inductive MonomialKind (K : IntermediateField F L) (t : L) : Type _
  | primitive (a : K) (h : t′ = a)             -- t′ ∈ K
  | hyperexponential (a : K) (h : t′ = a * t)  -- t′ / t ∈ K

/-- `t` is a regular monomial over `K` (formal-spec §2.2): transcendental,
with no new constants in `K(t)`. -/
structure RegularMonomial (K : IntermediateField F L) (t : L) where
  kind : MonomialKind K t
  transcendental : Transcendental K t
  constants : ∀ y ∈ IntermediateField.adjoin K {t}, y′ = 0 → y ∈ K

/-- Logarithms and exponentials (formal-spec §1.3). -/
inductive ExpLogKind (K : IntermediateField F L) (t : L) : Type _
  | log (u : K) (hu : u ≠ 0) (h : t′ = Differential.logDeriv (u : L))
  | exp (u : K) (h : t′ = (u : L)′ * t)
```

Bronstein's derivative criteria for regularity (Thms 5.1.1–5.1.2, p.130)
are lemma targets about `RegularMonomial`, not part of it
(`notes/lemma-map.md` MON-6 to MON-8).

### 4.3 Towers

There are two tower types: one for the theorems and one for the algorithm.

```lean
/-- Any elementary tower, algebraic steps included (formal-spec §3.1).
`HasElementaryIntegral` quantifies over these. -/
structure ElementaryTower (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Differential L] where
  n : ℕ
  gen : Fin n → L
  elementary : ∀ i, IsElementaryOver
    (IntermediateField.adjoin F (gen '' Set.Iio i)) (gen i)
  top : IntermediateField.adjoin F (Set.range gen) = ⊤

/-- Regular log/exp steps only (formal-spec §2.3): the algorithm's inputs. -/
structure ExpLogTower (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Differential L] where
  n : ℕ
  gen : Fin n → L
  regular : ∀ i, RegularMonomial
    (IntermediateField.adjoin F (gen '' Set.Iio i)) (gen i)
  kind : ∀ i, ExpLogKind (IntermediateField.adjoin F (gen '' Set.Iio i)) (gen i)
  top : IntermediateField.adjoin F (Set.range gen) = ⊤
```

`IsElementaryOver` (algebraic, a logarithm, or an exponential over `K`) is in
formal-spec §3.1.

### 4.4 Elementary integrability

```lean
/-- `f` has an elementary integral: some elementary extension with the same
constants contains an antiderivative (Rosenlicht form, formal-spec §3.2). -/
def HasElementaryIntegral (F : Type u) [Field F] [Differential F]
    (f : F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
    (_ : DifferentialAlgebra F L) (_ : Differential.ContainConstants F L),
    Nonempty (ElementaryTower F L) ∧ ∃ g : L, g′ = algebraMap F L f
```

This quantifies over all elementary extensions, algebraic steps included.
Only the algorithm's inputs are restricted to `ExpLogTower`s.

### 4.5 Liouville's theorem

The conclusion matches Mathlib's `IsLiouville`
(`Mathlib/FieldTheory/Differential/Liouville.lean`):

```lean
theorem liouville {F : Type u} [Field F] [CharZero F] [Differential F]
    {f : F} (h : HasElementaryIntegral F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0)
      (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′
```

This is the first big theorem and the engine of every non-elementarity
proof. It is proved by showing `IsLiouville F L` for every elementary `L` with
the same constants: `isLiouville_of_finiteDimensional` for algebraic steps,
`IsLiouville.trans` to compose, and new work for log/exp steps (formal-spec
§3.3).

The sketches in §4.2–4.5 and §4.7 elaborate against Mathlib v4.35.0. This was
checked with `sorry` proofs in a scratch file on 2026-10-29; the file is not
in the repository. §4.6 has not been checked: its types do not exist yet.

### 4.6 Risch correctness

For an exp/log tower `L` over `K`, the result is three-way. It distinguishes
"not elementary" from "outside the implemented class" (constant problem,
algebraic extension, unimplemented branch):

```lean
inductive RischResult (f : L)
  | integral (F : L) (proof : F′ = f)
  | notElementary (cert : NonElementaryCertificate f)
  | unknown (reason : UnimplementedReason)

/-- The transcendental Risch procedure. -/
def risch (f : L) : RischResult f

theorem risch_sound (f : L) :
    match risch f with
    | .integral F _ => F′ = f
    | .notElementary _ => ¬ HasElementaryIntegral L f
    | .unknown _ => True
```

The `unknown` case must be impossible for the advertised class; that is a
theorem, not a comment.

### 4.7 Headline examples

These are stated over `C(x)` for any algebraically closed `C` of
characteristic 0 with the trivial derivation (ADR 0002). `E = C(x)(t)` is
given by hypotheses until the Phase 2 construction of `K(t)` with a
prescribed `t′` exists. Each theorem needs a non-vacuity lemma that
instantiates the hypotheses with that construction.

```lean
open scoped Risch
variable (C : Type u) [Field C] [CharZero C] [IsAlgClosed C] [Differential C]
  [Fact (∀ c : C, c′ = 0)]
variable {E : Type u} [Field E] [Differential E] [Algebra (RatFunc C) E]
  [DifferentialAlgebra (RatFunc C) E] (t : E)
  (ht : Transcendental (RatFunc C) t)
  (hgen : IntermediateField.adjoin (RatFunc C) {t} = ⊤)
include ht hgen  -- otherwise unused section hypotheses are dropped

/-- `∫ exp(-x²)` is not elementary: t′ = -2x·t; RDE a′ − 2x·a = 1. -/
theorem gaussian_not_elementary
    (hdt : t′ = algebraMap (RatFunc C) E (-2 * RatFunc.X) * t) :
    ¬ HasElementaryIntegral E t

/-- `∫ exp x / x` is not elementary: t′ = t; RDE a′ + a = 1/x. -/
theorem exp_over_x_not_elementary (hdt : t′ = t) :
    ¬ HasElementaryIntegral E (t * algebraMap (RatFunc C) E RatFunc.X⁻¹)

/-- `∫ sin x / x` is not elementary, via t = exp(ix), t′ = i·t; RDEs
b₁′ + i·b₁ = 1/(2i·x) and b₋₁′ − i·b₋₁ = −1/(2i·x). -/
theorem sin_over_x_not_elementary (i : C) (hi : i ^ 2 = -1)
    (hdt : t′ = algebraMap (RatFunc C) E (RatFunc.C i) * t) :
    ¬ HasElementaryIntegral E
      ((t - t⁻¹) * algebraMap (RatFunc C) E (2 * RatFunc.C i * RatFunc.X)⁻¹)
```

Corollaries instantiate `C := AlgebraicClosure ℚ` and `C := ℂ`. Connecting
these to `Real.exp` is a separate, easier lemma about the standard model.
Sources and proofs: formal-spec §6.

---

## 5. Phases and exit criteria

### Phase 0 — Bootstrap (2–4 weeks)

Tasks:

- [x] Install `elan` + Lean 4, create the Lake package, pin Mathlib.
- [x] Add CI: `lake build`, `#print axioms` check, `sorry` grep.
- [ ] Add CI lint step (`lake exe lint`).
- [ ] Write `notes/formal-spec.md` with the exact definitions above (the Lean
  blocks are sketches and do not compile yet).
- [x] Write `notes/lemma-map.md`: paper lemma → Lean name → status.
- [ ] Read Rosenlicht (1972) and Churchill (2006) line by line.

Exit criteria: `lake build` is green; the spec has no `TODO` in the
definitions. (The smoke corpus moved to Phase 3 on 2026-10-29: the
rational corpus is Phase 1 task 11, the exp/log one needs Phase 3.)

Status (2026-10-29): `lake build` is green on Lean 4.35.0 / Mathlib v4.35.0;
`Risch/DifferentialAlgebra/Basic.lean` defines `Constants` on top of Mathlib's `Differential`
and proves the basic closure lemmas. The CI lint step is not yet enabled (no
`lake exe lint` target), so it has its own unchecked box.

### Phase 1 — Rational integration (18–30 weeks)

*Estimate revised 2026-10-29 (ADR 0003 §5); it was 2–4 months.*

*Order revised 2026-10-29; see `notes/decisions/0001-first-milestone.md`.*

Tasks:

- [x] Derivation on `RatFunc ℚ` with `x′ = 1` (the localization step missing
  from Mathlib): `Risch.ratDerivation`, `Risch.deriv_X`, `Risch.deriv_C`.
- [ ] Squarefree factorization and partial fractions (reuse Mathlib where
  possible).
- [x] Completeness of Yun's squarefree factorization (ADR 0003 task 4a,
  lemma-map RAT-1a); required before Phase 1 exit, due no later than task 9.
- [x] `integrateRational` never returns `internalError` on rational-residue
  inputs (ADR 0003 task 4b; Bronstein Thm 2.4.1(ii)); required before Phase 1
  exit, scheduled alongside 4a. Proved for all inputs:
  `integrateRational_ne_internalError`.
- [x] Hermite reduction, with correctness proof.
- [x] Residue criterion and the logarithmic part; detect the rational-residue
  case and report algebraic extensions otherwise.
- [x] Executable `integrateRational` returning `integral F` or
  `needsAlgebraicExtension`.
- [x] Positive certificate format: `F` plus `F′ = f`.
- [x] Corpus: 50 rational integrands, every `integral` certificate
  kernel-checked, SymPy cross-check (ADR 0003 task 11): `corpus/`,
  `Test/CorpusCertificates.lean`, `corpus/TRIAGE.md`.

Exit criteria (revised 2026-10-29, ADR 0003 §5): `integrateRational` is
executable, proved sound on all inputs, and returns `integral` exactly when
the resultant of the logarithmic part splits over `ℚ`
(`integrateRational_integral_iff`); the result is cross-checked against
SymPy; the checker verifies every positive answer.

Note: over an algebraically closed constant field every rational function is
elementary, so this phase produces **no non-elementarity results**. The first
"no" waits for Phase 2.

### Phase 2 — Differential algebra + Liouville (33–50 focused weeks)

Design, statements and exit criteria: ADR 0004 (accepted 2026-10-30). The
estimate there is 33–50 focused person-weeks (about 6,900 lines), beyond the
original 3–6 months; the AI-assisted guess is 2–4 weeks of calendar time.

Tasks (ADR 0004 "Ordered tasks"):

- [x] T0: sign-off; import `Mathlib.FieldTheory.Differential.Liouville`.
- [x] T1: `monomialDerivation`, `coeffDerivation`; uniqueness; consistency
  with `ratDerivation` (generalizes the Phase 1 construction).
- [x] T2: the model `MonomialExt K η` and its instances; diamond checks.
- [x] T3: H1 (every `K(t)` is the model); `IsLiouville` transfer.
- [x] T4: predicates `IsMonomial`, `IsLogarithmic`, `IsExponential`,
  `NoNewConstants`, `IsRegular`, `IsElementaryMonomial`, `IsLogDerivRadical`.
- [x] T5: monomial toolkit (Rosenlicht §4 Lemma, normal polynomials, pole
  orders, partial fractions in `K(t)`).
- [x] T6: H2a, H2b (no new constants).
- [x] T7, T8: H3, `IsLiouville` for elementary monomials (log, exp).
- [x] T9: `restrictDifferential`.
- [x] T10: `ElementaryTower`, `HasElementaryIntegral`; H4 `liouville`.
- [x] T11: H5 (Rosenlicht §6 criterion).
- [x] T12: H6, H6′: `∫ exp(−x²)` is not elementary (same constants), and
  the closed corollary at `AlgebraicClosure ℚ`.
- [x] **Milestone `v0.2`:** T0–T12. Reviewed and tagged `v0.2` (2026-10-30;
  `notes/reviews/2026-10-30-v0.2.md`).
- [x] T13: H8, the converse of Liouville (LIO-4).
- [x] T14: H7, Bronstein Thm 5.5.2 (new constants do not help).
- [x] T15: H6c, the plain-meaning README headline.
- [ ] T16 (optional): `exp(x)/x`, `sin x / x`; task 12 (moved from
  Phase 1, 2026-10-29: rational Liouville lemma and Bronstein
  Thm 2.4.1(i)/(iii), p.47).

Exit criteria: T0–T15 done (ADR 0004 "Exit criteria"): `liouville`, its
converse and Bronstein Thm 5.5.2 with no `sorry`; the Gaussian theorems H6,
H6′ and H6c proved; a paper draft exists.

### Phase 3 — Transcendental Risch (9–18 months)

Tasks:

- [x] Polynomial part in a monomial extension. *(2026-11-05: primitive `Risch.Rde.ipp_next`,
  `Risch.Rde.ipp_no` (Thm 5.8.1), loop `Risch.P11b.ippLoop3_spec`; hyperexponential
  `Risch.Exp.intExp_spec` (Thm 5.9.1).)*
- [x] Residue criterion and logarithmic part. *(`Risch.residue_criterion` (Thm 5.6.1(ii)),
  `Risch.rothsteinTrager_monomial`, `Risch.reduced_integral_form` (Thm 5.7.1).)*
- [x] Risch differential equation `y' + a y = b` (exponential case). *(`Risch.Exp.rdeExp_spec`,
  `Risch.Exp.specialDenomExp_sound`, `Risch.Exp.cancelExpStage_spec`; over log steps
  `Risch.P11b.rdeFromParam_sol`.)*
- [x] Limited integration / degree bounds. *(`Risch.Run.limitedIntegrateX_no`,
  `Risch.Rde.limIntBound_sound`, `Risch.Rde.boundBase_sound`.)*
- [x] Top-level algorithm with termination proof. *(`Risch.risch` is a Lean definition, so its
  termination is checked by Lean; `Risch.risch_ne_internal`: never `notYetImplemented` or
  `internalError` on a regular tower.)*
- [x] Three-way result: integral / not elementary / unknown. *(`RischResult`;
  `Risch.risch_sound`, `Risch.risch_correct` on every regular tower.)*
- [x] Prove `unknown` is impossible for the advertised class. *(Log towers:
  `Risch.risch_ne_unknown_of_logTower`. With exponentials the exit allows `unknown` only as the
  §7.3 heuristic's failure: `Risch.risch_unknown_sound`, `Risch.Exp.risch_unknown_iff`,
  `Risch.Exp.risch_cited_undecided`. Since ADR 0007's switch, only where both the heuristic and B1
  leave a question undecided: H-B9.)*
- [x] exp/log smoke corpus (SymPy, Rubi, Bronstein); moved from Phase 0. *(`corpus/explog.json`,
  168 entries; `scripts/run_expcorpus.py` ran it natively with a SymPy cross-check: no wrong
  definite answer, no `internalError`, the one `unknown` logged with its cited question (since
  ADR 0007's D3-branch change none: `H-unknown-T4` is `notElementary`), one
  timeout at 600 s; every issue triaged in `corpus/EXPLOG_TRIAGE.md`.)*

*Checks behind the ticks (2026-11-05, branch `phase3-exit`, ADR 0005 "Phase 3 exit status"):*
`scripts/fullsuite.sh` passed (build; no `sorry`; axiom audit, 5589 declarations, three axioms;
`tests fail=0`; the lemma map, re-run after
RISCH-80 was added: 136 `proved` rows, 22 headlines; 145 after the P11b rows RISCH-81–89 and the
signed-off statements check, exit review fixes), and every name above passes `#check` on the pinned
build.

Task estimates are in ADR 0005's task table. *P10 revised 2026-11-03 (lead):* the log-tower top
level (IntegratePrimitive, the run, `risch_correct_logTower`) is estimated at **7,200–12,250
lines and 24–39 weeks** (re-estimated after the P10b review); the earlier figure was ~1,200
lines and 4–6 weeks. It is split into:
- **P10a**: model lemmas and array-based elimination (done 2026-11-03);
- **P10b**: the executable run with its agreement lemmas, the composite chain, the spanning
  induction (row 7), and `risch_sound` (12–20 weeks), followed by the milestone tag `v0.4-sound`
  (implemented 2026-11-03, ADR 0005 "P10b status"; reviewed, `notes/reviews/2026-11-03-v04.md`;
  S17's `UnknownReason` payload changed per review M-1; tagged after the review's resolutions);
- **P10c**: totality and the root-sum producer (7–11 weeks). Acceptance test: `∫ log(log x)`
  answers `notElementary`; level-2 performance (v0.4 review I-6: 12 min 49 s for a level-2 batch).
  Done 2026-11-03: `risch_correct_logTower` proved (ADR 0005 "P10c status 10").

Each part has its own sign-off (ADR 0005 "P10 design", P10.10, P10.14). Phase 3's 9–18 months has not
been re-totaled.

*P11 (the exponential case), lead 2026-11-04 (ADR 0005 P11.13):* split into
- **P11a**: towers with no log step above an exp step (`IsLogBelowExp`); signed off, implementation
  next;
- **P11b**: log steps above exp steps; until then those towers answer `notYetImplemented`;
  *Done 2026-11-05 (ADR 0005 "P11b status 4"):* statements v4 proved, `risch` switched to the run
  on every regular tower (`risch_ne_internal`: never `notYetImplemented` or `internalError` there);
- **P11-iff**: the full `unknown` guarantee, i.e. `∫ f` is elementary iff the cited element-form
  instance (with its bound) is solvable. It is its own task, **required before the Phase 3 exit**
  (the exit criterion below is unchanged); P11a's implementation may proceed first.
  *Status (2026-11-05, ADR 0005 "P11-iff status 1–2"):* done: the global form
  (`risch_unknown_iff`), (a) the local corollary (`risch_unknown_local_iff`, `_imp`), (b)
  (`risch_cited_undecided`, `trueOracle_agree_of_decided`). P11a is complete.
- **Pre-exit decision (lead, 2026-11-04): close the exp-tower `unknown` gap?** The R1 literature
  search (`notes/research/r1-parametric-logderiv.md`) found complete procedures for the parametric
  logarithmic derivative problem, so `unknown` on exp towers is a design choice. Options:
  - (a) **Raab 2012, Thm 4.21** (PhD thesis, §4.3.1, p.81): complete on admissible towers. Needs
    verified irreducible factorization in `K[t]` (Lemma 4.23; the pipeline avoids factorization
    today). Also check the element form (`n = 1`, the project's statements) against Raab's radical
    form (Lemma 4.13, p.78), and fill in the proof of Thm 4.25, which is omitted (p.84).
  - (b) **Bronstein Ch. 9 structure theorems** (Thm 9.3.1 p.283, Thm 9.4.1 p.293), shared with
    P7's route R.
  - (c) **Keep `unknown`** (the current exit criterion, with P11-iff).
  - **Decided (lead, 2026-11-05): (c) for the Phase 3 exit.** The next major milestone after the
    exit is (b), Bronstein Ch. 9's structure theorems, shared with P7's route R; it also closes the
    irregular-tower caveat (`Test/IrregularTower.lean`). (a) is not pursued for now.
  - **Performance limit (P14):** inputs where the reference run is correct but too slow are listed
    in `notes/p14-slow-inputs.md` (P11a review M-2: C03, C28; P11a status 5's weak-normalization
    input).
  - **P11-iff (a), (b) (lead, 2026-11-05):** (a) the local corollary, with the cited RDE as data on
    the question (`PLDQ.inst`, A1): an iff for a single question at the top exp step's coefficient
    RDE, an implication elsewhere, tested on `∫ e^{b₀}`; (b) is `risch_cited_undecided` plus
    `trueOracle_agree_of_decided` (proved; the trace form B2 is not pursued). Since ADR 0007's
    switch, `risch_cited_undecided` says both the heuristic and B1 left each cited question
    undecided (H-B9).

Exit criteria (lead's decision 2026-10-30, ADR 0005 D7, Q1, Q3): `risch` is
sound on the full exp/log tower class, and total (never `unknown`) on log
towers; on towers with exponentials it may return `unknown` only when
Bronstein's §7.3 parametric logarithmic derivative heuristic fails; the test
corpus passes; the completeness theorem has explicit hypotheses (decidable
constants, regular tower). The tower check (ADR 0005 P7) is a separate
milestone after the exit.

*Status (2026-11-05, for the exit review; details in ADR 0005 "Phase 3 exit status"):*
- met: soundness on every regular exp/log tower (`risch_correct`, `risch_sound`); totality on log
  towers (`risch_ne_unknown_of_logTower`) and no `notYetImplemented`/`internalError` on any
  regular tower (`risch_ne_internal`); `unknown` only as the heuristic's failure
  (`risch_unknown_sound`, `risch_unknown_iff`, `risch_cited_undecided`; since ADR 0007's switch,
  only where both the heuristic and B1 leave a question undecided); the explicit hypotheses
  (`IsAlgClosed C`, `CharZero C`, `IsRegularTower T`); the per-example theorems
  (`Test/Kernel/ExitExamples.lean`, by kernel evaluation; not in CI); the exp/log corpus
  (`corpus/EXPLOG_TRIAGE.md`).
- **moved after the exit (lead, 2026-11-05):** "the practical tool" of ADR 0005's proposed exit
  list (P14's fast producer with the verified checker; P13's corpus run through it). The exit's
  corpus ran through the reference algorithm, compiled (`lake exe expcorpus`).
- the per-example kernel theorems run outside CI, in the local suite with a 20 GB cap (lead,
  2026-11-05: approved).
- not part of this exit: the paper draft (Phase 2's item), the tower check (P7), the Ch. 9
  structure theorems, P14.

*After the exit (2026-11-06): ADR 0006, the structure theorems.* **Part A, the tower check (ADR 0005
P7), is done on branch `structure-descent` and awaits its gating review (not merged).** Thm 9.3.1
by tower descent for constants `ℚ`, Cor. 9.3.1, and `checkTower` (exact ℚ-linear algebra) are
proved; `risch` now checks the tower first and answers `invalidTower` on an irregular one, so
regularity is no longer a hypothesis of `risch_sound`, `risch_ne_internal`,
`risch_ne_unknown_of_logTower`, `risch_unknown_sound` and `risch_unknown_iff`
(`risch_correct` and `risch_correct_logTower` keep it). Part B (deciding the `unknown` questions)
is a separate decision after a spike. Details: ADR 0006.

### Phase 4 — Certificates, examples, release (2–4 months)

Tasks:

- [ ] Certificate language and checker.
- [ ] Soundness theorem for the checker.
- [ ] Examples: Gaussian, `exp x / x`, `sin x / x`, `1/log x`.
- [ ] Benchmark against SymPy/FriCAS; document disagreements.
- [ ] Paper + artifact + README + tutorial.

Exit criteria: a tagged release; a reviewer can run `lake build` and check the
headline theorems; the paper's claims match the Lean statements.

### Phase 5 — Algebraic extensions (research)

Start with:

- [ ] Simple radical `√(p(x))` and genus 0.
- [ ] Trager resultant and the logarithmic part.
- [ ] Elliptic case with explicit hypotheses.

Do not promise a general algorithm until the divisor/torsion issues are
resolved. This phase is expected to produce papers, not a single release.

---

## 6. Testing and evaluation

### Correctness

- **Positive results:** differentiate the output and check equality in Lean.
  This is cheap and catches most bugs.
- **Negative results:** check the certificate with the trusted checker; do not
  trust the search procedure.
- **Cross-checks:** compare with SymPy `risch_integrate`, FriCAS, and Maple on
  a corpus. Disagreements are triaged by hand; a disagreement is a test case,
  not a bug report by itself.

### Corpus

Start with:

- Bronstein's examples (book + tutorial).
- SymPy's `test_risch.py` and the integration test suite.
- Rubi's rule-based test suite (positive cases).
- Hand-written edge cases: constants, zero, repeated poles, parameters,
  nested exp/log, `exp(x + log x)`, etc.

### Performance

Not a v1 goal. But record timings on the corpus so regressions are visible.
The certificate architecture means the producer can be optimized independently
of the checker.

### Axiom audit

```lean
#print axioms Risch.liouville
#print axioms Risch.gaussian_not_elementary
#print axioms Risch.risch_sound
```

CI fails on `sorryAx`, `Classical.choice` is acceptable where the mathematics
is classical, and any unexpected axiom is reviewed.

---

## 7. AI-assisted workflow

The project is a good fit for AI assistance because it has:

- a precise, machine-checkable objective (Lean);
- a large, well-indexed literature;
- many routine lemmas and test cases;
- a tight feedback loop (compiler errors).

### Division of labour

| Task | AI | Human |
|---|---|---|
| Literature search and summaries | Heavy | Verify claims |
| Theorem statements | Draft | Approve |
| Proof skeletons | Draft | Guide |
| Routine algebra / case splits | Heavy | Review |
| Mathlib search (`loogle`, `exact?`) | Heavy | — |
| Test corpus generation | Heavy | Curate |
| Architectural decisions | Suggest | Decide |
| "Is this the right definition?" | No | Yes |
| Open research (algebraic case) | Assist | Lead |

### Working rules

1. **No invented lemma names.** Every cited Mathlib lemma must be checked with
   `#check` or found by `loogle`.
2. **No `sorry` in `main`.** Use `sorry` only in a scratch branch; CI blocks it.
3. **Small PRs.** One theorem or one definition per PR; keep the diff
   reviewable.
4. **Spec first.** Change `notes/formal-spec.md` before changing the Lean
   statement of a headline theorem.
5. **Paper-to-Lean map.** Every paper lemma gets a row in `notes/lemma-map.md`
   with a Lean name and status.
6. **Reproduce before trusting.** If an AI says "this is standard", find the
   theorem in a source or prove it.

### Suggested agent workstreams

- **Literature agent:** maintain the bibliography, extract lemma statements,
  flag paywalled sources.
- **Formalization agent:** draft Lean definitions and proofs, run the
  compiler, report errors.
- **Test agent:** generate integrals, run the executable, cross-check with
  SymPy/FriCAS, minimize failures.
- **Review agent:** audit theorem statements against the informal spec, look
  for vacuous hypotheses and hidden assumptions.

---

## 8. Risks and mitigations

| Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|
| Definitions are subtly wrong | High | Very high | Write the spec first; test on small examples; have a mathematician review |
| Constant problem blocks totality | Certain | High | Restrict to decidable constants; document the frontier; three-way result |
| Algebraic case is open | Certain | High | Separate research track; do not promise it in v1 |
| Mathlib lacks a needed lemma | Medium | Medium | Build it; upstream when possible; budget time |
| CompPoly lags a Mathlib release (it pins Mathlib itself; ADR 0003 §2) | Medium | Medium | Bump Mathlib only to a version with a matching CompPoly commit; re-audit that commit (build, sorry grep, `check_axioms.sh`); fallback: fork the ~20 univariate modules (Apache 2.0) or replace `Risch.Poly` |
| Proof engineering takes longer than expected | High | High | Certificate architecture; incremental papers; avoid premature generality |
| AI hallucinated lemmas | High | Medium | Kernel + `#check` + human review |
| Performance is poor | Medium | Low in v1 | Producer/checker separation; optimize later |
| Scope creep | High | High | Milestones with exit criteria; explicit non-goals |

---

## 9. Immediate next steps (next two weeks)

1. ~~Bootstrap the repo.~~ Done: `elan`, `lakefile.toml`, Mathlib `v4.35.0`,
   CI, smoke test, axiom audit.
2. **Build the derivation on `ℚ(x)`.** Define `RatFunc ℚ → RatFunc ℚ` by the
   quotient rule, prove it is a `Derivation ℤ` (or package it as
   `Differential (RatFunc ℚ)`), and prove `x′ = 1` and `c′ = 0` for `c : ℚ`.
   This is the first missing Mathlib ingredient and blocks everything in
   Phase 1.
3. **State the rational specification.** `integrateRational`,
   `integrateRational_sound`, and the `needsAlgebraicExtension` branch.
4. **Assemble the rational test corpus.** 50 rational functions, with expected
   answers and a SymPy cross-check script. (The full 50-integral corpus across
   exp/log comes later.)
5. **Read and map.** Rosenlicht (1972) + Bronstein Ch. 4 → `notes/lemma-map.md`.
6. **Decide the residue representation.** Minimal polynomials vs a number
   field for the `needsAlgebraicExtension` branch.

A good first demo: in Lean, define `D` on `ℚ(x)`, prove
`∫ 2x/(x² - 2) = log(x² - 2)` by differentiation, and prove
`∫ 1/(x² - 2)` requires `√2` (or returns `needsAlgebraicExtension`). That is
small, end-to-end, and a forcing function for the rational infrastructure.
