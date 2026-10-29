# ADR 0001: first milestone and constant-field policy

**Date:** 2026-10-29
**Status:** accepted
**Deciders:** project lead

## Context

The project can aim at several first milestones:

1. Liouville's theorem and a headline non-elementarity result
   (`∫ exp(-x²)`), with no executable integrator;
2. a complete transcendental Risch procedure;
3. an end-to-end verified integrator for rational functions.

The literature work also produced two corrections that affect the choice:

- `Derivation K K K` is degenerate (it is `K`-linear and kills `K`), so the
  project must use Mathlib's `Differential` (a derivation over `ℤ`).
- Mathlib `v4.35.0` already has differential fields, `logDeriv`, the
  `IsLiouville` predicate, and the algebraic case of Liouville's theorem
  (`isLiouville_of_finiteDimensional`). The transcendental case is missing.

## Decision

**The first milestone is a verified rational integrator over `ℚ(x)`, with
rational residues only.**

Concretely:

- work in `RatFunc ℚ` (the field of rational functions);
- construct the standard derivation `x′ = 1` (Mathlib does not yet have the
  derivation on a rational function field; this is the first library task);
- implement Hermite reduction and the residue (logarithmic-part) criterion;
- return one of:
  - `integral F` with a proof `F′ = f`;
  - `needsAlgebraicExtension` with the minimal polynomial(s) of the offending
    residue(s);
- defer transcendental towers, the Risch differential equation, and the
  algebraic case.

The constant field is `ℚ`. Inputs whose residues are not rational are reported
as outside the class, not as non-integrable.

## Why

- It is the smallest genuinely end-to-end result: a real algorithm, a real
  correctness theorem, and a real executable, in months rather than years.
- Rational integration is the base case of every Risch recursion. Hermite
  reduction and the residue criterion are reused verbatim in the
  transcendental algorithm.
- It forces the two hardest infrastructural questions early: how to build the
  derivation on a fraction field, and how to represent the logarithmic part.
- It produces a useful artifact even if the transcendental case takes longer
  than planned.
- It keeps the trusted checker small: rational arithmetic, polynomial gcd, and
  differentiation.

## Consequences

### Positive

- A short, honest theorem: `integrateRational_sound`.
- A testable executable, which can be cross-checked against SymPy and FriCAS.
- The derivation-on-`RatFunc` construction is reusable for every later phase.

### Negative / accepted costs

- **No negative results at this milestone.** Over an algebraically closed
  constant field, every rational function has an elementary antiderivative
  (partial fractions). The only "no" is "outside the rational-residue class".
  Headline non-elementarity (`exp(-x²)`, `exp(x)/x`) waits for the
  transcendental phase.
- The residue criterion over `ℚ` needs care: residues live in the splitting
  field of the denominator, so the algorithm must either compute in a number
  field or detect the rational case. The first version detects and reports.
- The full Liouville theorem is deferred, but a rational-specific version
  (proved from partial fractions) is needed for the negative direction of the
  residue criterion.

## Revised phase order

| Phase | Content | Estimate |
|---|---|---|
| 1 | Derivation on `ℚ(x)`, partial fractions, Hermite reduction, residue criterion, executable + certificates | 2–4 months |
| 2 | Transcendental towers, `IsLiouville` for exp/log, Liouville's theorem, Gaussian example | 3–6 months |
| 3 | Full transcendental Risch (polynomial part, RDE, limited integration) | 9–18 months |
| 4 | Certificates, examples, release | 2–4 months |
| 5 | Algebraic extensions (research) | open |

## Open questions deferred by this decision

1. Exact representation of the "needs algebraic extension" result: a list of
   minimal polynomials, or a number field with a proof of containment?
2. Whether the rational integrator should normalize the log part to
   `Σ cᵢ log(gᵢ)` with `gᵢ ∈ ℚ[x]` squarefree, and how to canonicalize it.
3. Whether to prove the rational Liouville lemma directly or to instantiate
   Mathlib's `IsLiouville` for `ℚ(x)` (the latter may be shorter once the
   derivation exists).
