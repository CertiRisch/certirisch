# Formal specification (draft)

**Status:** draft for discussion, 2026-10-29
**Purpose:** pin down the mathematical objects and theorem statements before
writing Lean. Everything here is subject to revision; the Lean definitions
are the source of truth once they exist.

---

## 0. Conventions

- All fields are commutative, of characteristic 0.
- `K` is a differential field with derivation `D : K → K`.
- `C = ker D = {x ∈ K | D x = 0}` is the **constant field**. It is a subfield.
- `K[t]` is the polynomial ring in one variable over `K`.
- `K(t)` is the field of fractions.
- "Elementary" is used in the differential-algebraic sense of Risch (1969)
  and Rosenlicht (1972), not in the analytic sense of "built from exp, log,
  sin, ...". Risch (1969, Prop. 1.4) shows the two agree for regular
  extensions.

---

## 1. Differential fields

### 1.1 Definition

A **differential field** is a pair `(K, D)` where `K` is a field of
characteristic 0 and `D : K → K` satisfies:

```
D(0) = 0
D(x + y) = D(x) + D(y)
D(xy) = D(x)y + xD(y)
```

The last two imply `D(1) = 0` and `D(x⁻¹) = -D(x)/x²` for `x ≠ 0`.

In Lean we use Mathlib's `Differential` typeclass, which is a derivation over
`ℤ`:

```lean
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

-- the derivation is written `x′`
```

A custom `Derivation K K K` would be wrong: it is `K`-linear and the algebra
map `K → K` is the identity, so it kills every element.  The base ring must be
`ℤ` (equivalently `ℚ` in characteristic zero), which is what `Differential`
provides.  For an extension `L/K`, `DifferentialAlgebra K L` records that the
derivation on `L` extends the one on `K`.

### 1.2 Constants

```lean
def Constants (K : Type*) [Field K] [Differential K] : Subfield K
```

with carrier `{x | x′ = 0}`. The proof that it is a subfield uses:

- `D(x - y) = 0` if `D x = D y = 0`;
- `D(xy) = 0`;
- `D(x⁻¹) = -x⁻² D x = 0` for `x ≠ 0`.

### 1.3 Logarithmic and exponential elements

For `a ∈ K` with `a ≠ 0`:

- `t` is a **logarithm of `a`** if `D(t) = D(a)/a`.
- `t` is an **exponential of `a`** if `D(t)/t = D(a)` (equivalently
  `D(t) = D(a) · t`).

These are the only differential properties used by the theory; no analytic
branch is needed.

---

## 2. Monomial extensions

### 2.1 Definition

Let `L = K(t)` be a transcendental extension with a derivation extending `D`
on `K`. Then `t` is a **monomial** over `K` if either:

- **primitive:** `D(t) ∈ K`, or
- **hyperexponential:** `D(t)/t ∈ K`.

A **logarithmic** monomial is a primitive monomial with `D(t) = D(a)/a` for
some `a ∈ K`; an **exponential** monomial is a hyperexponential monomial with
`D(t)/t = D(a)` for some `a ∈ K`.

### 2.2 Regularity

Risch (1969) restricts to **regular** elementary extensions to avoid new
transcendental constants and the multiple-valued logarithm. The precise
conditions (following Bronstein, *Symbolic Integration I*, §3.4, and Risch
1969 §1) are:

- `t` is transcendental over `K`;
- for a primitive `t`, `D(t) ≠ 0` (otherwise `t` is a constant);
- for a hyperexponential `t`, `D(t)/t` is not of the form `D(u)/u` for
  `u ∈ K` (otherwise `t` is a constant multiple of an element of `K`);
- the constant field does not grow: `Constants(K(t)) = Constants(K)`.

The last condition is the important one for Liouville's theorem. It should be
a hypothesis (`IsRegularMonomial`), not a silent assumption.

### 2.3 Towers

An **elementary tower** over `K` is a finite sequence

```
K = K₀ ⊂ K₁ ⊂ ... ⊂ Kₙ = L
```

where each `K_{i+1} = K_i(t_i)` and `t_i` is either:

- algebraic over `K_i`;
- a regular logarithmic monomial over `K_i`;
- a regular exponential monomial over `K_i`.

For v1, restrict to the exp/log case (no algebraic steps). Call this a
**transcendental elementary tower**.

---

## 3. Elementary integrability

### 3.1 Definition

```lean
def HasElementaryIntegral (K : Type*) [Field K] [Differential K]
    (f : K) : Prop :=
  ∃ (L : Type*) (_ : Field L) (_ : Algebra K L) (_ : Differential L)
    (_ : DifferentialAlgebra K L) (_ : ElementaryTower K L), ∃ F : L,
    F′ = algebraMap K L f
```

For the transcendental v1, replace `ElementaryTower` by
`TranscendentalElementaryTower`.

### 3.2 Liouville's theorem

**Theorem (Liouville, Rosenlicht form).** Let `K` be a differential field with
algebraically closed constant field `C`. If `f ∈ K` has an elementary
integral over `K`, then there exist `v ∈ K`, `c_1,...,c_m ∈ C`, and
`u_1,...,u_m ∈ K \ {0}` such that

```
f = D(v) + Σ_{i=1}^m c_i · D(u_i)/u_i .
```

Conversely, any such expression is elementary (it is the derivative of
`v + Σ c_i log(u_i)`).

**Lean shape:**

```lean
theorem liouville
    [IsAlgClosed (Constants K)]
    (f : K) (h : HasElementaryIntegral K f) :
    ∃ (v : K) (ι : Type) [Fintype ι] (c : ι → Constants K) (u : ι → K),
      (∀ i, u i ≠ 0) ∧
      f = v′ + ∑ i, (c i : K) * logDeriv (u i)
```

### 3.3 The constant-field caveat

The hypothesis `IsAlgClosed C` is not cosmetic. The residues `c_i` can be
algebraic over the prime field even when `f` is defined over `ℚ`: for example

```
∫ dx/(x² - 2) = (1/(2√2)) log((x - √2)/(x + √2)).
```

So a computation over `ℚ` must either:

1. work in a finite algebraic extension of `ℚ` containing the residues, or
2. restrict to inputs whose residues are rational, or
3. work over an algebraically closed computable field (hard: `ℂ` has no
   computable zero test in general).

**Decision for v1:** the mathematical theorem is stated for algebraically
closed constants; the executable algorithm works over `ℚ` (or `ℚ(i)`) and
returns an explicit algebraic extension when residues require it. The
certificate records the extension and the minimal polynomial. The first
milestone restricts to rational residues to keep the trusted checker small.

This is one of the main design decisions to settle in Phase 0.

---

## 4. The Risch procedure

### 4.1 Specification

For a regular monomial extension `L = K(t)` and `f ∈ L`, the procedure returns
one of:

```lean
inductive RischResult (f : L)
  | integral (F : L) (proof : D F = f)
  | notElementary (cert : NonElementaryCertificate f)
  | unknown (reason : UnimplementedReason)
```

For the advertised class (regular exp/log towers over a field with decidable
constants), the `unknown` case is proved impossible:

```lean
theorem risch_total
    (f : L) : ¬ (risch f).isUnknown
```

### 4.2 Correctness

```lean
theorem risch_sound (f : L) :
    match risch f with
    | .integral F h => D F = f
    | .notElementary c => ¬ HasElementaryIntegral L f
    | .unknown _ => True
```

The `notElementary` case is the hard direction: it requires the completeness
of the Risch conditions (degree bounds, residue criterion, RDE solvability).

### 4.3 Algorithm outline

For `L = K(t)` with `t` a monomial:

1. **Hermite reduction** (or a variant): write `f = D(g) + h` with `h` having
   a squarefree denominator and no repeated poles.
2. **Polynomial part:** if `t` is exponential, reduce the degree using
   integration by parts; if `t` is primitive, solve a polynomial equation.
3. **Residue / logarithmic part:** compute the residues of `h`; each nonzero
   residue must be a constant, and the corresponding logarithm argument is
   found by solving `D(u) = r u` (or via the Rothstein–Trager resultant).
4. **Risch differential equation:** for the exponential case, solve
   `D(y) + a y = b` in `K`; this is the main recursive subproblem.
5. **Limited integration:** handle the case where the integral is a
   polynomial in `t` of bounded degree.
6. Recurse on the tower.

The exact order and the treatment of the primitive case follow Bronstein
(1990) and Bronstein, *Symbolic Integration I*, Chapters 5–6.

---

## 5. Certificates

### 5.1 Positive certificate

```lean
structure IntegralCertificate (f : L) where
  F : L
  proof : D F = f
```

Checking is `rfl`-level: differentiate `F` and compare.

### 5.2 Negative certificate

A negative certificate is a transcript of the Risch conditions, each of which
is locally checkable:

- a degree bound that is violated;
- a nonzero residue with no corresponding logarithm;
- an RDE with no solution (certified by a differential analogue of a
  Gröbner/linear-algebra certificate);
- a tower step that is not regular / not monomial.

The design of this language is part of Phase 4. The checker must be small
enough to audit; it may call a verified linear-algebra or polynomial
normalization routine, but not the whole search procedure.

### 5.3 Soundness

```lean
theorem check_sound {f : L} (c : Certificate f) :
    check c = true → (match c with
      | .integral F => D F = f
      | .notElementary _ => ¬ HasElementaryIntegral L f)
```

---

## 6. Worked examples

### 6.1 The Gaussian integral

Work in `K = ℚ(x)` and `L = K(t)` with `D(t) = -2xt`. Then `t` is an
exponential monomial (of `-x²`). The claim is:

```lean
theorem gaussian_not_elementary :
    ¬ HasElementaryIntegral L t
```

Sketch: suppose `t = D(v) + Σ c_i D(u_i)/u_i`. Compare the exponential
degree (or use the residue at infinity) to get a contradiction. The standard
proof is in Rosenlicht (1972) §5 and Conrad's notes; the formal version
should follow the algebraic argument, not analytic estimates.

### 6.2 `exp x / x`

Work in `K = ℚ(x)` and `L = K(t)` with `D(t) = t` (so `t = exp x`). The
integrand is `t/x`. The residue at `x = 0` is `1`, which would require a
logarithm `log x`; but `log x` is not in the tower and cannot be generated by
an exponential. The Risch residue criterion gives the contradiction.

### 6.3 `sin x / x`

Encode `sin x = (e^{ix} - e^{-ix})/(2i)` over `ℚ(i)(x)`. The integrand is a
sum of two exponentials divided by `x`; the same residue argument applies.
This example forces the constant field to contain `i`, which is a good test
of the algebraic-constant design.

---

## 7. Open design questions

1. **Base field.** `ℚ`, `ℚ(i)`, or an abstract `K` with `DecidableEq` and a
   computable zero test? The abstract version is more reusable but makes the
   examples harder.
2. **Algebraic constants.** Do we allow `AlgebraicClosure ℚ` in v1, or
   restrict to rational residues? The former is more complete; the latter is
   much easier to verify.
3. **Tower representation.** `IntermediateField` towers vs a bundled
   `DifferentialTower` structure. The former reuses Mathlib; the latter is
   easier to recursed on.
4. **Regularity.** Which exact regularity predicate? Risch 1969's "regular
   elementary" vs Bronstein's "monomial". The definitions must agree on the
   examples.
5. **Function vs field statement.** Do the headline theorems quantify over
   differential fields (clean) or over `ℝ → ℝ` functions (compelling)? Start
   with fields; add a bridge to `Real.exp` later.
6. **Certificate format.** How much of the Risch computation must be
   re-checked? A too-small certificate pushes work into the checker; a
   too-large one is hard to audit.

These questions should be resolved in Phase 0, before the first big proof.
