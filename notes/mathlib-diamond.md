# `Algebra ℤ (RatFunc K)` diamond (draft upstream report)

Mathlib v4.35.0, Lean 4.35.0. Found while defining `d/dX` on `RatFunc K`
(`Risch/Rational/Derivation.lean`).

## Summary

`RatFunc K` carries two `Algebra ℤ` instances:

- `Ring.toIntAlgebra (RatFunc K)`: the generic one. Mathlib's `Differential`
  class (`Mathlib/RingTheory/Derivation/DifferentialRing.lean`) bakes it into
  the type `Derivation ℤ R R` of its field.
- `RatFunc.instAlgebraOfPolynomial K ℤ`: what instance search actually finds
  on `RatFunc K`.

They are propositionally equal (`int_algebra_subsingleton`), but **not
definitionally equal**, not even with `with_unfolding_all`. As a result:

1. a `Derivation ℤ (RatFunc K) (RatFunc K)` written in the usual way cannot be
   used to build a `Differential (RatFunc K)` instance;
2. generic lemmas such as `Derivation.leibniz` and `Derivation.leibniz_inv`
   do not rewrite under `Differential (RatFunc K)`, because the instance
   they synthesize does not match the one in the term.

## Minimal example

```lean
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing

variable (K : Type) [Field K]

-- (1) fails, also with plain `rfl`
example : RatFunc.instAlgebraOfPolynomial K ℤ = Ring.toIntAlgebra (RatFunc K) := by
  with_unfolding_all rfl

-- (2) succeeds
example : RatFunc.instAlgebraOfPolynomial K ℤ = Ring.toIntAlgebra (RatFunc K) :=
  Subsingleton.elim _ _

-- (3) fails: application type mismatch
example (D : Derivation ℤ (RatFunc K) (RatFunc K)) : Differential (RatFunc K) := ⟨D⟩

-- (4) fails: synthesized instance not defeq to inferred one
example [Differential (RatFunc K)] (x y : RatFunc K) :
    Differential.deriv (x * y) = x * Differential.deriv y + y * Differential.deriv x := by
  rw [Derivation.leibniz]; simp only [smul_eq_mul]
```

The pointwise maps are not defeq by `rfl` either:
`@algebraMap ℤ (RatFunc K) _ _ (RatFunc.instAlgebraOfPolynomial K ℤ) n` and
`@algebraMap ℤ (RatFunc K) _ _ (Ring.toIntAlgebra (RatFunc K)) n`.

## Errors (verbatim)

(1):
```
error: Tactic `rfl` failed: The left-hand side
  RatFunc.instAlgebraOfPolynomial K ℤ
is not definitionally equal to the right-hand side
  Ring.toIntAlgebra (RatFunc K)
```

(3):
```
error: Application type mismatch: The argument
  D
has type
  @Derivation ℤ (RatFunc K) (RatFunc K) Int.instCommSemiring Field.toSemifield.toCommSemiring
    Field.toSemifield.toAddCommMonoid (RatFunc.instAlgebraOfPolynomial K ℤ) Semiring.toModule
    (AddCommGroup.toIntModule (RatFunc K))
but is expected to have type
  @Derivation ℤ (RatFunc K) (RatFunc K) Int.instCommSemiring CommRing.toCommSemiring
    CommRing.toCommSemiring.toAddCommMonoid (Ring.toIntAlgebra (RatFunc K)) Semiring.toModule
    (AddCommGroup.toIntModule (RatFunc K))
```

(4):
```
error: synthesized type class instance is not definitionally equal to expression inferred by typing rules, synthesized
  RatFunc.instAlgebraOfPolynomial K ℤ
inferred
  Ring.toIntAlgebra (RatFunc K)
```

## A second instance of the same problem: `Algebra ℚ (RatFunc ℚ)`

```lean
import Mathlib.FieldTheory.RatFunc.Basic

-- fails: `rfl` cannot close it, even with all definitions unfolded
example : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
    RatFunc.instAlgebraOfPolynomial ℚ ℚ := by
  with_unfolding_all rfl

-- succeeds
example : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
    RatFunc.instAlgebraOfPolynomial ℚ ℚ :=
  Subsingleton.elim _ _
```

Instance search on `Algebra ℚ (RatFunc ℚ)` returns `DivisionRing.toRatAlgebra`,
so a lemma proved for general `K` with the `RatFunc` algebra (for example
`Risch.differentialAlgebra_ratFunc`) does not apply at `K = ℚ` without naming
the instance. The project does not work around it; it is accepted by test
policy (ADR 0003 §4, and ADR 0004 for the Phase 2 model below).

## Both diamonds on the Phase 2 model `MonomialExt K η` (2026-10-30)

`Risch.MonomialExt K η` (ADR 0004 D2) is `RatFunc K` under a new name, with
`Algebra R (MonomialExt K η)` for every **field** `R` with `Algebra R K`
(needed for towers of models). It meets both diamonds above.

**`Algebra ℤ`.** With `[CommRing R]` instead of `[Field R]`, the instance
also fires at `R = ℤ`, and on the two-step tower
`L₂ = MonomialExt (MonomialExt (RatFunc ℚ) η₁) η₂`:

```
error: synthesized type class instance is not definitionally equal to
expression inferred by typing rules, synthesized
  instAlgebraMonomialExt (…)
inferred
  Ring.toIntAlgebra L₂
```

so `Derivation.leibniz` does not rewrite. Restricting to fields (`ℤ` is not
a field) avoids it: `Algebra ℤ L₂` is then `Ring.toIntAlgebra L₂`, checked at
instance transparency in `Test/MonomialExt.lean`.

**`Algebra ℚ`.** With `[CharZero K]`, `MonomialExt K η` has a `CharZero`
instance, so instance search finds `DivisionRing.toRatAlgebra` for
`Algebra ℚ (MonomialExt K η)`. It equals `MonomialExt.instAlgebra (R := ℚ)`
only propositionally (`Subsingleton.elim`), not even with
`with_unfolding_all rfl`, exactly as for `RatFunc K` above. Accepted, as in
ADR 0003 §4 (human decision 2026-10-30, option A): no Phase 2 statement
mentions `algebraMap ℚ`, and `Derivation.leibniz` rewrites either way
(it concerns `Algebra ℤ` only).

*Found in T4 (2026-10-30):* the diamond also bites at `R = K = ℚ`. Over the
base `ℚ`, `IsMonomial ℚ (t : MonomialExt ℚ η)` elaborated with
`DivisionRing.toRatAlgebra`, while `MonomialExt.deriv_t` is stated with
`instAlgebra`, and applying it failed ("synthesized type class instance is
not definitionally equal"). Fix: `instAlgebra` has `(priority := high)`, so
instance search finds it for every field `R`, including `ℚ`.
`DivisionRing.toRatAlgebra` still exists and is still only propositionally
equal; it appears only where a generic lemma names it. Checked in
`Test/MonomialExtDiamond.lean` (search result at instance transparency) and
`Test/Monomial.lean` (the base-`ℚ` controls).

*Revised in T10 (2026-10-30):* `(priority := high)` on the general instance
was too broad. It also answered `Algebra ↥⊥ (MonomialExt ℚ η)` for the
intermediate field `⊥` (Mathlib has `Algebra ↥⊥ ℚ`), shadowing Mathlib's
subfield instance and breaking `IsAlgebraic.restrictScalars` there. Final
layout: a direct `instAlgebraBase : Algebra K (MonomialExt K η)` with high
priority (it can only fire at `R = K`, and wins over
`DivisionRing.toRatAlgebra` at `K = ℚ`), and the general field-restricted
`instAlgebra` with **low** priority (towers of models; Mathlib's instances win
elsewhere). Both are `inferInstanceAs (Algebra _ (RatFunc K))`, so at `R = K`
they agree by `rfl`. Checked in `Test/MonomialExtDiamond.lean` (search
results at instance transparency, including `⊥`).

Separately, Mathlib's own `ℚ` diamond appears on subfields: at base `ℚ`,
`Algebra ℚ ↥⊥` is `DivisionRing.toRatAlgebra`, not the intermediate-field
algebra, so `FiniteDimensional ℚ ⊥`-based instances do not apply.
`Risch.isAlgebraic_of_isAlgebraic_bot` is stated for a general base to avoid
it.

**`R = K`.** `MonomialExt.instAlgebra (R := K)` equals
`RatFunc.instAlgebraOfPolynomial K K` by `rfl`, but not at instance
transparency (the synonym `MonomialExt` is a plain `def`). Standard lemmas
(`IsScalarTower.algebraMap_apply`, `Algebra.smul_def`) apply by `rw` and
`simp` on the model.

Regression tests: `Test/MonomialExtDiamond.lean` (the failing checks are
wrapped in `fail_if_success`) and `Test/MonomialExt.lean`.

A related hazard, not a diamond: `η` appears in the type `MonomialExt K η`,
so rewriting with a ring-hom lemma (say `map_mul` on `Polynomial.C (a * b)`)
can rewrite inside the type and leave an ill-typed goal. Name the `η` as a
definition and use `MonomialExt.deriv_t_of_eq_C` / `deriv_t_of_eq_C_mul_X`,
which take an equation and use `subst`.

## `Algebra ℚ` on the Phase 3 model `MO C n` (2026-10-31)

P3 (ADR 0005) adds a global instance
`Risch.instAlgebraMO : Algebra C (MO C n) := (algC C n).toAlgebra` for every field
`C` of characteristic 0: the constants inside the model `MO C n` (iterated
`RatFunc` over `C`). `MO` is opaque to instance search, so the instance does not
overlap `RatFunc`'s. At `C = ℚ`, however, it overlaps Mathlib's
`DivisionRing.toRatAlgebra`. The independent P2–P3 review found this (M-1), and it
affects `Model n := MO ℚ n`:

- instance search on `Algebra ℚ (MO ℚ n)` and `Algebra ℚ (Model n)` returns
  `instAlgebraMO ℚ n` (checked at instance transparency);
- `instAlgebraMO ℚ 0 = DivisionRing.toRatAlgebra` fails by `rfl` and by
  `with_reducible_and_instances rfl`, and so does agreement of the two `smul`s;
- they are equal propositionally (`Subsingleton.elim`), hence so are
  `algebraMap` and `smul`.

Accepted by the lead under ADR 0003 §4 (propositional equality, pinned by tests).
No statement in scope changes meaning, since a ring hom out of `ℚ` is unique. A
lemma on `Model n` that uses the ℚ-module structure (`Rat.smul_def`, ℚ-linear
independence, `IsScalarTower ℚ …`) gets `instAlgebraMO` and may need bridging by
`eq_ratCast`/`map_ratCast`. There is no `Algebra ℤ` overlap, because the instance
requires `[Field C]`.

Regression tests: `Test/ModelOverDiamond.lean`. It pins the search result, the two
failing `rfl`s (in `fail_if_success`), and the propositional agreement of
`algebraMap` and `smul` at every level.

## Workaround in this project

`Risch/Rational/Derivation.lean` declares

```lean
noncomputable scoped instance (priority := high) ratFuncIntAlgebra :
    Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _
```

in namespace `Risch`. Under `open scoped Risch`, instance search finds
`Ring.toIntAlgebra`, and (3) and (4) go through.

## Possible upstream fixes

- Define `RatFunc.instAlgebraOfPolynomial` (or its `ℤ` specialization) so that
  its `toRingHom`/`smul` agree definitionally with `Ring.toIntAlgebra`.
- Or have `Differential` not fix the `Algebra ℤ` instance in its field type.
