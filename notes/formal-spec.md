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

*Revised 2026-10-30 (ADR 0004, Terminology).* Let `L ⊇ K` be a differential
extension and `t ∈ L`. Then `t` is a **monomial** over `K` if it is
transcendental over `K` and `D(t) ∈ K[t]` (Bronstein Def. 3.4.1, p.91;
`Risch.IsMonomial`). A monomial may add new constants (`log 2` over `ℚ`,
Bronstein p.131).

- `t` is **primitive** if `D(t) ∈ K`, **hyperexponential** if `D(t)/t ∈ K`
  (Bronstein Def. 5.1.1, p.129). Both are monomials when transcendental.
- `t` is a **logarithm** over `K` if `D(t) = D(a)/a` for some `a ∈ K*`, an
  **exponential** if `D(t)/t = D(a)` for some `a ∈ K` (Bronstein Def. 5.1.3,
  p.133; `Risch.IsLogarithmic`, `Risch.IsExponential`). Neither says anything
  about transcendence or constants.
- An **elementary monomial** is a regular (§2.2) logarithm or exponential
  (Bronstein Def. 5.1.3; `Risch.IsElementaryMonomial`).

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

### 2.3 Exp/log towers (algorithm inputs)

An **exp/log tower** over `K` is a finite sequence

```
K = K₀ ⊂ K₁ ⊂ ... ⊂ Kₙ = L
```

where each `K_{i+1} = K_i(t_i)` and `t_i` is either:

- a regular logarithmic monomial over `K_i`;
- a regular exponential monomial over `K_i`.

This is the class of *inputs* the v1 algorithm accepts (§4). It is not the
class that `HasElementaryIntegral` quantifies over: that is all elementary
extensions, including algebraic steps (§3.1; `notes/decisions/0002-base-field.md`).

---

## 3. Elementary integrability

*Decisions: `notes/decisions/0002-base-field.md` (approved 2026-10-29).
The Lean blocks in §3 and §6 elaborate against Mathlib v4.35.0 with `sorry`
proofs. This was checked in a scratch file on 2026-10-29; the file is not in
the repository. They are not yet definitions in `Risch/`.*

### 3.1 Elementary extensions

Let `F` be a differential field of characteristic 0 and `L` a differential
field extension of `F` (`Algebra F L`, `DifferentialAlgebra F L`). Following
Bronstein, *Symbolic Integration I*, 2nd ed., Defs. 5.1.3–5.1.4 (p.133), and
Rosenlicht (1972) §5 (p.968), an element `t ∈ L` is **elementary over** an
intermediate field `K` if it is

- **algebraic** over `K`; or
- a **logarithm** over `K`: `D(t) = D(u)/u` for some `u ∈ K*`; or
- an **exponential** over `K`: `t ≠ 0` and `D(t)/t = D(u)` for some `u ∈ K`.

`L` is an **elementary extension** of `F` if `L = F(t₁, …, tₙ)` with each `tᵢ`
elementary over `F(t₁, …, tᵢ₋₁)`. No step has to be transcendental or
regular. This is the class Liouville's theorem quantifies over, not the
class the algorithm accepts (§2.3).

```lean
/-- `t` is elementary over the intermediate field `K` (Bronstein Def. 5.1.3). -/
def IsElementaryOver {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Differential L] (K : IntermediateField F L) (t : L) : Prop :=
  IsAlgebraic K t ∨
    (∃ u : K, u ≠ 0 ∧ t′ = Differential.logDeriv (u : L)) ∨
    (t ≠ 0 ∧ ∃ u : K, Differential.logDeriv t = (u : L)′)

/-- A finite elementary tower `F = K₀ ⊆ K₁ ⊆ ⋯ ⊆ Kₙ = L`. It carries data
(the generators), so it is a `Type`; existence is `Nonempty`. -/
structure ElementaryTower (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Differential L] where
  n : ℕ
  gen : Fin n → L
  elementary : ∀ i, IsElementaryOver
    (IntermediateField.adjoin F (gen '' Set.Iio i)) (gen i)
  top : IntermediateField.adjoin F (Set.range gen) = ⊤
```

Each intermediate field `F(t₁, …, tᵢ)` is closed under `D`. This is
automatic: a logarithm has `D(t) ∈ K`, an exponential has `D(t) = D(u)·t`,
and an algebraic element in characteristic 0 has `D(t) ∈ K(t)`. So the
structure does not need to record it.

### 3.2 Definition of `HasElementaryIntegral`

`f ∈ F` has an **elementary integral** if some elementary extension `L` with
the **same constants**, `Const(L) = Const(F)`, contains `g` with `D(g) = f`.
This is Rosenlicht's form (1972 §5, p.968; Bronstein Thm 5.5.1, p.142).

```lean
def HasElementaryIntegral (F : Type u) [Field F] [Differential F]
    (f : F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
    (_ : DifferentialAlgebra F L) (_ : Differential.ContainConstants F L),
    Nonempty (ElementaryTower F L) ∧ ∃ g : L, g′ = algebraMap F L f
```

- `Differential.ContainConstants F L` (Mathlib,
  `Mathlib/RingTheory/Derivation/DifferentialRing.lean`) says every constant
  of `L` lies in the image of `F`. Together with `DifferentialAlgebra F L`,
  this is `Const(L) = Const(F)`. It is also the hypothesis that
  `IsLiouville.trans` needs.
- The definition quantifies over **all** elementary extensions, including
  algebraic steps. Only the algorithm's inputs are restricted (§2.3, §4).
- `L` lives in the universe of `F`. Every elementary extension is generated
  over `F` by finitely many elements, so this should lose nothing. The Lean
  definition (ADR 0004, T10) keeps this choice; the claim that nothing is
  lost is not formalized (ADR 0004 D6).
- **Without the same-constants condition** (ADR 0004 S8; proved in Phase 2,
  2026-10-30). `HasElementaryIntegralAnyConstants` is the definition above
  without `ContainConstants` (Bronstein Def. 5.1.4, p.133). When `Const(F)`
  is algebraically closed (`ConstantsAlgClosed`, S9) the two are equivalent:
  `hasElementaryIntegral_iff_anyConstants`, from Bronstein Thm 5.5.2
  (pp.144–145; `liouville_anyConstants`, H7) and the converse of Liouville
  (`hasElementaryIntegral_of_liouville`, H8). The README headline
  `gaussian_not_elementary_algebraicClosure` (H6c) is stated with S8, so it
  has its plain meaning. `¬ HasElementaryIntegralAnyConstants ℚ 1` is proved
  from the definitions (`Test/Elementary.lean`).

### 3.3 Liouville's theorem (Rosenlicht form)

**Theorem** (Rosenlicht 1972 §5, p.968; Bronstein Thm 5.5.1, p.142). Let `F`
be a differential field of characteristic 0 and `f ∈ F`. Suppose `D(g) = f`
for some `g` in an elementary extension of `F` with the same constants. Then
there are constants `c₁, …, cₙ ∈ F` and elements `u₁, …, uₙ, v ∈ F` such that

```
f = Σ_{i=1}^n c_i · D(u_i)/u_i + D(v) .
```

**Lean shape.** The conclusion is Mathlib's `IsLiouville` conclusion verbatim
(`Mathlib/FieldTheory/Differential/Liouville.lean`, class `IsLiouville`):

```lean
theorem liouville {F : Type u} [Field F] [CharZero F] [Differential F]
    {f : F} (h : HasElementaryIntegral F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0)
      (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′
```

- The coefficients are elements of `F` with `cᵢ′ = 0`, not elements of a
  `Constants F` subtype, as in `IsLiouville`.
- There is no `uᵢ ≠ 0` hypothesis. `Differential.logDeriv a` is defined as
  `a′ / a`, so `logDeriv 0 = 0` and a zero `uᵢ` contributes nothing.
- **Proof route.**
  1. Prove `IsLiouville F L` for every `L` with an `ElementaryTower F L` and
     `ContainConstants F L`, by induction on the tower:
     - algebraic steps: `isLiouville_of_finiteDimensional` (needs
       `CharZero`);
     - composition: `IsLiouville.trans` (needs `ContainConstants` for the
       intermediate field, which follows from `ContainConstants F L`);
     - logarithmic and exponential steps with no new constants: new work
       (PLAN Phase 2; Rosenlicht pp.969–970; Bronstein's proof of
       Thm 5.5.1, Cases 1a–1b, pp.143–144).
  2. Apply `IsLiouville.isLiouville` with `a = f`, `ι = Empty`, `v = g`.
- **Over `C(x)`** (decision 0002): take `F = C(x)` with `C` algebraically
  closed of characteristic 0, the trivial derivation on `C`, and
  `Risch.instDifferentialRatFunc`. Then `Const(C(x)) = C` (lemma target;
  needs characteristic 0), so the `cᵢ` are elements of `C`.
- **Converse** (Rosenlicht p.968, "an easy converse"). If
  `f = Σ cᵢ · D(uᵢ)/uᵢ + D(v)` with all `uᵢ ≠ 0`, then `HasElementaryIntegral F f`.
  Adjoin the logarithms one at a time. Each one is either already in the
  current field, or it is a new primitive whose derivative is not a
  derivative there, and then it adds no new constants (Bronstein Thm 5.1.1,
  p.130). This is a lemma target. It needs the Phase 2 construction of
  `K(t)` with a prescribed `t′`.

### 3.4 The constant-field caveat

The same-constants condition in §3.2 is harmless only when the constants are
algebraically closed (Bronstein Thm 5.5.2, p.144). Over a smaller constant
field it changes the answer:

- Rosenlicht (p.968): over `ℝ(x)`, `1/(x² + 1)` has no Liouville form with
  real constants, although `∫ 1/(x² + 1)` is elementary once `i` is adjoined.
- Over `ℚ(x)`, `∫ dx/(x² − 2) = (1/(2√2)) log((x − √2)/(x + √2))` needs `√2`.
  So `HasElementaryIntegral (RatFunc ℚ) (1/(X² − 2))` is **false** under §3.2.

This is why the headline theorems are stated over `C(x)` with `C`
algebraically closed, and only instantiated at `AlgebraicClosure ℚ` and `ℂ`
as corollaries.

**Computation is a separate matter.** The executable integrator computes
over `ℚ`, where equality is decidable. Its answers are statements about
`C(x)` for any algebraically closed `C` of characteristic 0, through the
embedding `ℚ(x) → C(x)`:

- **Rational residues.** It returns an antiderivative over `ℚ(x)` (with
  logarithms of elements of `ℚ(x)`), checked by differentiation and then
  transported.
- **Algebraic residues.** It returns `needsAlgebraicExtension p`, where `p`
  is a nonconstant factor, with no rational root, of the resultant of the
  logarithmic part (`logResultant`); `p` need not be irreducible and is not a
  list of minimal polynomials. That the roots of this resultant are the
  residues (Bronstein Thm 2.4.1(i), p.47) is Phase 2. This is not a "no":
  every rational function has an elementary integral over `C(x)` (Bronstein
  Ch. 2, p.35).

The first milestone handles rational residues only (ADR 0001). The
representation is designed in `notes/decisions/0003-phase1-design.md`.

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

*Decisions: `notes/decisions/0002-base-field.md`.*

**Common setting.** `C` is an algebraically closed field of characteristic 0
with the trivial derivation. `F = C(x)` with `x′ = 1`
(`Risch.instDifferentialRatFunc`). `E = F(t)` with `t` transcendental over
`F` and `t′ = a·t` for a given `a ∈ F`. Building `E` is the Phase 2 task
"generalize the RatFunc derivation to `K(t)`". Until it exists, each example
is stated for an abstract `E` given by hypotheses. Each one also needs a
**non-vacuity lemma**: the construction satisfies the hypotheses.
`AlgebraicClosure ℚ` and `ℂ` appear only as corollaries.

**Shared lemma targets.**

- *Regularity.* `Const(E) = C`. By Bronstein Thm 5.1.2 (p.130) it is enough
  that `a` is not a logarithmic derivative of an `F`-radical. Over `C(x)`
  with `C` algebraically closed, `D(v)/v = Σ m_k/(x − α_k)` has only simple
  poles and vanishes at infinity. So it is never `n·a` for a nonzero
  polynomial `a`, and the three `a` below (`−2x`, `1`, `i`) qualify.
- *Reduction to a Risch differential equation.* Rosenlicht (1972) §6, p.971;
  Conrad, Thm 4.4 (p.8); Bronstein tutorial §3.6 (p.28). Suppose an integrand
  `Σ_j f_j t^j ∈ F[t, t⁻¹]` has an elementary integral. Liouville (§3.3) and
  partial fractions in `F[t]` force `v = Σ_j v_j t^j` with `v_j ∈ F`, and for
  every `j ≠ 0`:

  ```
  f_j = v_j′ + j·a·v_j        (tutorial p.28, with a = b′)
  ```

  Conversely, if these equations have solutions, `Σ_{j≠0} v_j t^j` integrates
  the non-constant part (Conrad Thm 4.4).
- *No solution in `C(x)`.* Every equation below is shown unsolvable by the
  same argument (Conrad pp.9–10):
  - **poles:** a pole of `v` of order `μ ≥ 1` at `z₀` gives a pole of order
    `μ + 1 ≥ 2` in `v′`. Since `a` is a polynomial, `j·a·v` has order at most
    `μ` there, so nothing cancels it. The right sides have at most simple
    poles, so `v` is a polynomial.
  - **polynomial part:** then the left side is a polynomial. For the
    Gaussian, its degree is `deg v + 1` (or it is `0` if `v = 0`), never
    the constant `1`. In the other examples, the right side is not a
    polynomial.

  The formal version follows this algebraic argument, using orders of poles
  in `C[x]` and not analytic estimates.

### 6.1 The Gaussian integral

`t = exp(−x²)`: `t′ = −2x·t`. Integrand `t`.

**Risch differential equation:** `a′ − 2x·a = 1`, no solution `a ∈ C(x)`.
Sources: Conrad Ex. 4.6 (p.9), which has this exact equation; Rosenlicht §6
(p.971), which treats `e^{z²}` and gets `1 = a′ + 2za`; Bronstein tutorial
p.28 with `b = −x²`, `j = 1`.

*Revised 2026-10-30 (ADR 0004 D7):* `[IsAlgClosed C]` is dropped; the proof
does not use it. The statement has the same-constants meaning (§3.2); the
plain-meaning headline is ADR 0004 H6c at `C = AlgebraicClosure ℚ`.

```lean
open scoped Risch
variable (C : Type u) [Field C] [CharZero C] [Differential C]
  [Fact (∀ c : C, c′ = 0)]

theorem gaussian_not_elementary
    {E : Type u} [Field E] [Differential E] [Algebra (RatFunc C) E]
    [DifferentialAlgebra (RatFunc C) E] (t : E)
    (ht : Transcendental (RatFunc C) t)
    (hgen : IntermediateField.adjoin (RatFunc C) {t} = ⊤)
    (hdt : t′ = algebraMap (RatFunc C) E (-2 * RatFunc.X) * t) :
    ¬ HasElementaryIntegral E t
```

### 6.2 `exp x / x`

`t = exp x`: `t′ = t`. Integrand `t/x`, a polynomial in `t`, so the residue
criterion says nothing.

**Risch differential equation:** `a′ + a = 1/x`, no solution `a ∈ C(x)`. The
only pole that could match is at `x = 0`, and there `a′` has order at least 2.
Sources: Rosenlicht §6 (p.971), `1/z = a′ + a`; Conrad Ex. 4.7 (p.10),
`R′ + R = 1/X`; Bronstein tutorial p.28 with `b = x`, `j = 1`.

Lean shape as in §6.1, with `hdt : t′ = t` and integrand
`t * algebraMap (RatFunc C) E RatFunc.X⁻¹`.

### 6.3 `sin x / x`

`i ∈ C` with `i² = −1`. It exists because `C` is algebraically closed
(`IsAlgClosed.exists_pow_nat_eq`). `t = exp(ix)`: `t′ = i·t`.

Integrand: `(t − t⁻¹)/(2i·x)`, which is `sin x / x`.

**Risch differential equations**, the pair for `t` and `t⁻¹` (tutorial p.28
with `b = ix`, `j = ±1`):

```
b₁′  + i·b₁  =  1/(2i·x)
b₋₁′ − i·b₋₁ = −1/(2i·x)
```

Neither has a solution in `C(x)`, and either one alone suffices. Rosenlicht
§6 (pp.971–972) proves the same thing after the substitution `z ↦ iz`, which
turns the problem into `∫ (e^z − e^{−z})/z`. He obtains `1/z = b₁′ + b₁`
(p.972), impossible as in §6.2. The proof uses the `t` equation. The `t⁻¹`
equation is its image under `i ↦ −i`; it is recorded because a negative
certificate (§5.2) should name both.

Lean shape as in §6.1, with `(i : C) (hi : i ^ 2 = -1)`,
`hdt : t′ = algebraMap (RatFunc C) E (RatFunc.C i) * t` and integrand
`(t - t⁻¹) * algebraMap (RatFunc C) E (2 * RatFunc.C i * RatFunc.X)⁻¹`.

Not in v1: the hypertangent encoding `t = tan(x/2)` over `ℚ(x)` (Bronstein
tutorial Ex. 13, p.29), which needs no `i` but needs tangent monomials.

---

## 7. Open design questions

1. **Base field.** *Closed (2026-10-29, ADR 0002).* Headline theorems are
   stated over `C(x)` for any algebraically closed `C` of characteristic 0
   with the trivial derivation. `AlgebraicClosure ℚ` and `ℂ` appear only as
   corollaries. The executable integrator computes over `ℚ` (§3.4).
2. **Algebraic constants.** *Closed (2026-10-29, ADR 0002).* The theorems
   allow any algebraically closed constant field. The algorithm reports
   algebraic residues as `needsAlgebraicExtension` and does not compute in
   number fields in the first milestone (ADR 0001). The representation is
   designed in ADR 0003.
3. **Tower representation.** *Closed (2026-10-30, ADR 0004 D6).*
   `IntermediateField` towers inside `L` (§3.1), with the derivation on an
   intermediate field given by `restrictDifferential`, a `def`, not an
   instance. A bundled `DifferentialTower` was rejected.
4. **Regularity.** *Closed (2026-10-29).* A regular monomial is
   transcendental over `K` with `Constants(K(t)) = Constants(K)` (§2.2,
   Bronstein Def. 3.4.1 and Risch 1969 p.168); Bronstein's derivative
   criteria (Thms 5.1.1–5.1.2) are lemma targets, not part of the
   definition.
5. **Function vs field statement.** Do the headline theorems quantify over
   differential fields (clean) or over `ℝ → ℝ` functions (compelling)? Start
   with fields; add a bridge to `Real.exp` later.
6. **Certificate format.** *Closed for rational integration (2026-10-29,
   task 7; ADR 0003 §6).* `Risch.IntegralCert` is a rational part
   `v : RatFn K` and a list of pairs `(cᵢ, Gᵢ)`, with `ℚ` coefficients in the
   executable instances. `Risch.checkIntegral` re-checks only the
   Liouville-form identity `f = v′ + Σ cᵢ·Gᵢ′/Gᵢ` (every `Gᵢ ≠ 0`), by
   cross-multiplication with no gcds; `checkIntegral_sound` and
   `checkIntegral_complete` prove it decides exactly that. The certificate
   claims nothing else (not reducedness, squarefreeness, or
   non-elementarity). Transcendental towers will need their own format
   (Phase 4).

These questions should be resolved in Phase 0, before the first big proof.
