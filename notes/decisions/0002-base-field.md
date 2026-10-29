# ADR 0002: base field, Liouville form, and the `sin x / x` encoding

**Date:** 2026-10-29
**Status:** accepted
**Deciders:** project lead

## Context

The 2026-10-29 audit left four open issues that need a human decision
(`CLAUDE.md`, "Open issues"):

- the shape of Liouville's theorem: the strong form with algebraically closed
  constants (formal-spec §3.2 as drafted) or Rosenlicht's form, which Mathlib's
  `IsLiouville` follows;
- whether `HasElementaryIntegral` quantifies over all elementary extensions or
  only over transcendental exp/log towers;
- the base field of the headline theorems (formal-spec §7, questions 1–2);
- how `sin x / x` is encoded: a hypertangent monomial `tan(x/2)` over `ℚ(x)`
  (Bronstein tutorial Ex. 13, p.29) or `exp(ix)` over a field containing `i`.

Relevant facts, checked against the sources:

- Rosenlicht (1972) §5, p.968 states Liouville's theorem for elementary
  extensions *having the same subfield of constants*, with `cᵢ` constants of
  `F` and `uᵢ, v ∈ F`. Bronstein, *Symbolic Integration I*, 2nd ed., states
  the same as Thm 5.5.1 (p.142).
- Mathlib's `IsLiouville F K` (`Mathlib/FieldTheory/Differential/Liouville.lean`)
  is a descent property in exactly this form: `a = ∑ cᵢ * logDeriv uᵢ + v′`
  with `cᵢ ∈ F`, `cᵢ′ = 0`. `IsLiouville.trans` needs
  `Differential.ContainConstants F K`, i.e. no new constants.
- When the constant field is algebraically closed, the same-constants
  restriction loses nothing: Bronstein Thm 5.5.2 (p.144) shows that an
  elementary integral in any elementary extension gives the Liouville form
  over `K`.
- Over a non-closed constant field the restriction matters: Rosenlicht
  (p.968) shows that `1/(x² + 1)` over `ℝ(x)` has no Liouville form with real
  constants, although its integral is elementary once `i` is adjoined.

## Decision

1. **Base field and Liouville form.** Headline theorems are stated over
   `C(x)` for any algebraically closed field `C` of characteristic 0 with the
   trivial derivation. Liouville's theorem is used in Rosenlicht's form: an
   elementary extension `L/F` must satisfy `Const(L) = Const(F)`, and the
   conclusion is `f = v′ + Σ cᵢ · logDeriv uᵢ` with `cᵢ ∈ Const(F)` and
   `uᵢ, v ∈ F`. The Lean statement is aligned with Mathlib's `IsLiouville`.
   `AlgebraicClosure ℚ` and `ℂ` appear only as corollaries.
   `HasElementaryIntegral` quantifies over all elementary extensions,
   including algebraic steps. Only the algorithm's *inputs* are restricted to
   exp/log towers.
2. **`sin x / x`** is handled via `exp(ix)`: the integrand is
   `(t − t⁻¹)/(2i·x)` in `C(x)(t)` with `t′ = i·t`. There are no hypertangent
   monomials in v1.

## Consequences

- `notes/formal-spec.md` §3 and §6.1–6.3 are rewritten to match, and §7
  questions 1–2 are closed. §2.3 now names the restricted input class
  (exp/log towers); general elementary towers are defined in §3.1.
- `PLAN.md` §4.2–4.7 sketches are rewritten: `Type`-valued tower structures,
  `Differential.logDeriv`, no calculus `deriv`, examples over `C(x)`.
- The headline examples need `C(x)(t)` with a prescribed `t′`. This is the
  Phase 2 task "generalize the RatFunc derivation to `K(t)`" (`PLAN.md`
  Phase 2). Until it exists, the examples are stated for an abstract
  `E = C(x)(t)` given by hypotheses. Each one needs a non-vacuity lemma
  showing that such an `E` exists.
- The executable integrator still computes over `ℚ` (decidable equality).
  Its answers are about `C(x)` through the embedding `ℚ(x) → C(x)`. Rational
  residues give an integral that is checked over `ℚ(x)`. Algebraic residues
  give `needsAlgebraicExtension`, which is not a "no": every rational function
  has an elementary integral over `C(x)`. Representation details:
  `notes/decisions/0003-phase1-design.md`.
- The `i` needed for `sin x / x` exists because `C` is algebraically closed.
  No example is stated over `ℚ(x)` or `ℝ(x)`.
- Dropped: the hypertangent encoding (Bronstein tutorial Ex. 13, p.29) and
  the strong Liouville form with `cᵢ` in an algebraic extension of the
  constants (Bronstein Thm 5.5.3, p.145). Both can be revisited after v1.
