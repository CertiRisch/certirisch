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
  sin, ...". Risch (1969, Prop. 1.4, p.172) shows that restricting to
  regular extensions loses nothing: if `f` has an elementary integral, it has
  one in a regular elementary extension. The link to the analytic notion is
  Rosenlicht (1972) §1 (pp.963–965) and Risch (1969) Prop. 2.1 (p.175, via
  Seidenberg's embedding theorem).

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
transcendental constants and the multiple-valued logarithm. A monomial `t`
over `K` (§2.1) is **regular** if

- `t` is transcendental over `K` (Bronstein, *Symbolic Integration I*,
  2nd ed., Def. 3.4.1(i), p.91), and
- the constant field does not grow: `Constants(K(t)) = Constants(K)`
  (Risch 1969 §1, p.168; also part of Bronstein's *elementary monomial*,
  Def. 5.1.3, p.133).

The second condition is the important one for Liouville's theorem. It should
be a hypothesis (`IsRegularMonomial`), not a silent assumption.

**Lemma targets.** The derivative criteria are theorems about this
definition, not part of it (`notes/lemma-map.md` MON-6 to MON-8). Quoted from
Bronstein, *Symbolic Integration I*, 2nd ed., p.130 (`k` is a differential
field of characteristic 0):

- **Theorem 5.1.1.** "If t is a primitive over k and Dt is not the derivative
  of an element of k, then t is a monomial over k, Const(k(t)) = Const(k),
  and S = k (i.e. S^irr = S_1^irr = ∅). Conversely, if t is transcendental and
  primitive over k, and Const(k(t)) = Const(k), then Dt is not the derivative
  of an element of k."
- **Theorem 5.1.2.** "If t is an hyperexponential over k and Dt/t is not a
  logarithmic derivative of a k-radical, then t is a monomial over k,
  Const(k(t)) = Const(k), and S^irr = S_1^irr = {t}. Conversely, if t is
  transcendental and hyperexponential over k, and Const(k(t)) = Const(k), then
  Dt/t is not a logarithmic derivative of a k-radical."
- **Definition 3.4.3** (p.97). `u ∈ k` is a *logarithmic derivative of a
  k-radical* if there exist `v ∈ k*` and an integer `n ≠ 0` with
  `n u = D(v)/v`.

So, for a primitive or hyperexponential `t`, regularity is equivalent to
`D(t) ∉ D(K)`, respectively to `D(t)/t` not being a logarithmic derivative
of a `K`-radical. The `S`-statements (special polynomials, Bronstein §3.4)
are not needed here.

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

**Theorem (strong Liouville theorem; Risch 1969, p.171; Bronstein tutorial
Thm 4, p.16).** Let `K` be a differential field with
algebraically closed constant field `C`. If `f ∈ K` has an elementary
integral over `K`, then there exist `v ∈ K`, `c_1,...,c_m ∈ C`, and
`u_1,...,u_m ∈ K \ {0}` such that

```
f = D(v) + Σ_{i=1}^m c_i · D(u_i)/u_i .
```

Conversely, any such expression is elementary (it is the derivative of
`v + Σ c_i log(u_i)`; Rosenlicht 1972, p.968).

This is the special case `C` algebraically closed of Risch's strong theorem,
which in general has `c_i ∈ C̄`. Rosenlicht's form (1972 §5, p.968) is
different: it assumes instead that the elementary extension has the same
constants as `K`, and takes `c_i` among the constants of `K`. That is the
form Mathlib's `IsLiouville` follows.

**Lean shape:**

```lean
theorem liouville
    [IsAlgClosed (Constants K)]
    (f : K) (h : HasElementaryIntegral K f) :
    ∃ (v : K) (ι : Type) [Fintype ι] (c : ι → Constants K) (u : ι → K),
      (∀ i, u i ≠ 0) ∧
      f = v′ + ∑ i, (c i : K) * Differential.logDeriv (u i)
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
2. **Polynomial part:** if `t` is hyperexponential and `D(t)/t` is not a
   logarithmic derivative of a `K`-radical, write the polynomial part as
   `p = Σ_{i=m}^{M} a_i t^i ∈ K[t, t⁻¹]`. For each `i ≠ 0`, solve the Risch
   differential equation `D(v_i) + i (D(t)/t) v_i = a_i` for `v_i ∈ K`. If
   any of them has no solution, `p` has no elementary integral over `K(t)`;
   otherwise `q = Σ_{i≠0} v_i t^i` gives `p − D(q) = a_0 ∈ K`, which is
   integrated over `K` (Bronstein, *Symbolic Integration I*, 2nd ed.,
   Thm 5.9.1 and its proof, pp.160–161). If `t` is primitive, solve a
   polynomial equation.
3. **Residue / logarithmic part:** compute the residues of `h`; each nonzero
   residue must be a constant, and the corresponding logarithm argument is
   found by solving `D(u) = r u` (or via the Rothstein–Trager resultant).
4. **Risch differential equation:** for the exponential case, solve
   `D(y) + a y = b` in `K`; this is the main recursive subproblem.
5. **Limited integration:** handle the case where the integral is a
   polynomial in `t` of bounded degree.
6. Recurse on the tower.

The exact order and the treatment of the primitive case follow Bronstein
(1990; not in `sources/`, unverified) and Bronstein, *Symbolic Integration I*,
2nd ed.: Ch. 5 (pp.129–180; outline §5.2, p.134), Ch. 6 (Risch d.e.,
pp.181–216) and §7.2 (limited integration, p.245).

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
proof is in Rosenlicht (1972) §6, p.971 (for `e^{z²}`; the argument is the
same) and Conrad, Ex. 4.6 (p.9): both reduce to the Risch differential
equation `a′ − 2xa = 1`, which has no solution `a ∈ C(x)`. The formal version
should follow the algebraic argument, not analytic estimates.

### 6.2 `exp x / x`

Work in `K = ℚ(x)` and `L = K(t)` with `D(t) = t` (so `t = exp x`). The
integrand is `t/x`, a polynomial in `t`, so the residue criterion says
nothing here. By Liouville's theorem, `∫ t/x` is elementary iff there is
`a ∈ K` with `a′ + a = 1/x`, a Risch differential equation (Rosenlicht 1972
§6, p.971; Conrad Thm 4.4 and Ex. 4.7, p.10; Bronstein tutorial §3.6,
pp.27–28). It has no solution: `a` cannot be a polynomial, and a pole of `a`
of order `μ ≥ 1` gives a pole of order `μ + 1` in `a′` that nothing cancels
(at `x = 0` it would have to match the simple pole of `1/x`).

### 6.3 `sin x / x`

Two encodings are available, both ending in a Risch differential equation,
not a residue argument:

- **Exponential.** Rosenlicht (1972) §6, pp.971–972 substitutes `z ↦ √−1·z`,
  reducing to `∫ (e^z − e^{−z})/z` over `ℂ(z, e^z)`, and obtains
  `1/z = b₁′ + b₁`, impossible as in §6.2. Over `ℚ` this needs `i` in the
  constant field.
- **Tangent.** Bronstein tutorial Ex. 13 (p.29) works over `ℚ(x)` with
  `t = tan(x/2)` and the coupled system (19), which has no solution in
  `ℚ(x)`. No `i` is needed.

So the example does not force `i` into the constant field; that depends on
the chosen encoding.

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
4. **Regularity.** *Closed (2026-10-29).* A regular monomial is
   transcendental over `K` with `Constants(K(t)) = Constants(K)` (§2.2,
   Bronstein Def. 3.4.1 and Risch 1969 p.168); Bronstein's derivative
   criteria (Thms 5.1.1–5.1.2) are lemma targets, not part of the
   definition.
5. **Function vs field statement.** Do the headline theorems quantify over
   differential fields (clean) or over `ℝ → ℝ` functions (compelling)? Start
   with fields; add a bridge to `Real.exp` later.
6. **Certificate format.** How much of the Risch computation must be
   re-checked? A too-small certificate pushes work into the checker; a
   too-large one is hard to audit.

These questions should be resolved in Phase 0, before the first big proof.
