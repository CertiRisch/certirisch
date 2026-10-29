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

```lean
/-- The three kinds of monomial step. -/
inductive MonomialKind
  | primitive   -- t' = a
  | exponential -- t' = a' * t
  | logarithmic -- t' = a' / a
  | algebraic   -- p(t) = 0

/-- `t` is a monomial over `K`: transcendental, with the prescribed derivative. -/
structure IsMonomial (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] (t : L) : Prop where
  transcendental : Transcendental K t
  kind : MonomialKind
  deriv_eq : ...
```

The exact formulation will use `IntermediateField` and `Algebra` towers rather
than a single ambient `L`, so that "the previous field" is explicit.

### 4.3 Elementary towers

```lean
/-- A finite tower of algebraic, logarithmic and exponential extensions. -/
structure ElementaryTower (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Differential K] [Differential L] : Prop where
  n : ℕ
  step : Fin n → IntermediateField K L
  -- each step is generated by one element of the appropriate kind
  -- the last step is ⊤
```

### 4.4 Elementary integrability

```lean
/-- `f` has an elementary integral over `K`. -/
def HasElementaryIntegral (K : Type*) [Field K] [Differential K]
    (f : K) : Prop :=
  ∃ (L : Type*) (_ : Field L) (_ : Algebra K L) (_ : Differential L)
    (_ : ElementaryTower K L), ∃ F : L,
    F′ = algebraMap K L f
```

The `∃` over a type with typeclass fields is awkward in Lean; the
implementation will use a bundled structure or a `Σ'` with explicit instance
arguments. The point is the mathematical shape.

### 4.5 Liouville's theorem

```lean
theorem liouville
    (f : K) (h : HasElementaryIntegral K f) :
    ∃ (v : K) (ι : Type) [Fintype ι] (c : ι → Constants K) (u : ι → K),
      (∀ i, u i ≠ 0) ∧
      f = v′ + ∑ i, (c i : K) * logDeriv (u i)
```

This is the first big theorem. It is the engine of every non-elementarity
proof.

### 4.6 Risch correctness

For a monomial extension `L = K(t)`:

```lean
/-- The transcendental Risch procedure. -/
def risch (f : L) : Sum {F : L // deriv F = f} (NonElementaryCertificate f)

theorem risch_sound (f : L) :
    (match risch f with
     | Sum.inl F => deriv F.val = f
     | Sum.inr c => ¬ HasElementaryIntegral L f) := ...
```

The exact return type will distinguish "not elementary" from "outside the
implemented class" (constant problem, algebraic extension, unimplemented
branch). A three-way result is more honest:

```lean
inductive RischResult (f : L)
  | integral (F : L) (proof : deriv F = f)
  | notElementary (cert : NonElementaryCertificate f)
  | unknown (reason : UnimplementedReason)
```

The `unknown` case must be impossible for the advertised class; that is a
theorem, not a comment.

### 4.7 Headline examples

```lean
/-- The Gaussian integral is not elementary. -/
-- L = ℚ(x)(t) with t′ = -2 * x * t; the integrand t lies in L, not in ℚ(x).
theorem gaussian_not_elementary :
    ¬ HasElementaryIntegral L t := ...

/-- `exp x / x` is not elementary. -/
theorem exp_over_x_not_elementary : ...

/-- `sin x / x` is not elementary (via `exp (i x)`). -/
theorem sin_over_x_not_elementary : ...
```

The first version can state these in the algebraic differential field
`ℚ(x, t)` with `t' = -2xt`; connecting to `Real.exp` is a separate, easier
lemma about the standard model.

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
- [ ] Build the 50-integral smoke corpus.
- [ ] Read Rosenlicht (1972) and Churchill (2006) line by line.

Exit criteria: `lake build` is green; the spec has no `TODO` in the
definitions; the smoke corpus is committed.

Status (2026-10-29): `lake build` is green on Lean 4.35.0 / Mathlib v4.35.0;
`Risch/DifferentialAlgebra/Basic.lean` defines `Constants` on top of Mathlib's `Differential`
and proves the basic closure lemmas. The CI lint step is not yet enabled (no
`lake exe lint` target), so it has its own unchecked box.

### Phase 1 — Rational integration (2–4 months)

*Order revised 2026-10-29; see `notes/decisions/0001-first-milestone.md`.*

Tasks:

- [x] Derivation on `RatFunc ℚ` with `x′ = 1` (the localization step missing
  from Mathlib): `Risch.ratDerivation`, `Risch.deriv_X`, `Risch.deriv_C`.
- [ ] Squarefree factorization and partial fractions (reuse Mathlib where
  possible).
- [ ] Hermite reduction, with correctness proof.
- [ ] Residue criterion and the logarithmic part; detect the rational-residue
  case and report algebraic extensions otherwise.
- [ ] Executable `integrateRational` returning `integral F` or
  `needsAlgebraicExtension`.
- [ ] Positive certificate format: `F` plus `F′ = f`.
- [ ] Rational Liouville lemma, proved from partial fractions.

Exit criteria: `integrateRational` is executable and proved correct on all
rational inputs with rational residues; the result is cross-checked against
SymPy; the checker verifies every positive answer.

Note: over an algebraically closed constant field every rational function is
elementary, so this phase produces **no non-elementarity results**. The first
"no" waits for Phase 2.

### Phase 2 — Differential algebra + Liouville (3–6 months)

Tasks:

- [ ] Generalize the RatFunc derivation to K(t) over a differential K with
  prescribed t′; derive the current construction as the special case.
- [ ] `IsMonomial`, `ElementaryTower`, regularity conditions.
- [ ] Constants of a regular transcendental tower.
- [ ] `IsLiouville` for logarithmic and exponential monomial extensions
  (the algebraic case is already in Mathlib).
- [ ] Liouville's theorem (Rosenlicht's proof), assembled from the tower
  instances.
- [ ] Corollary: the "Liouville form" criterion.
- [ ] First example: `∫ exp(-x²)` non-elementary.

Exit criteria: `liouville` compiles with no `sorry`; the Gaussian example is
proved; a paper draft exists.

### Phase 3 — Transcendental Risch (9–18 months)

Tasks:

- [ ] Polynomial part in a monomial extension.
- [ ] Residue criterion and logarithmic part.
- [ ] Risch differential equation `y' + a y = b` (exponential case).
- [ ] Limited integration / degree bounds.
- [ ] Top-level algorithm with termination proof.
- [ ] Three-way result: integral / not elementary / unknown.
- [ ] Prove `unknown` is impossible for the advertised class.

Exit criteria: `risch` handles the full exp/log tower class; the test corpus
passes; the completeness theorem has explicit hypotheses (decidable
constants, regular tower).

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
