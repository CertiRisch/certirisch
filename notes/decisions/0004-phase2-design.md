# ADR 0004: Phase 2 design: monomial extensions, Liouville, the Gaussian

**Date:** 2026-10-30 (revised the same day after independent review)
**Status:** accepted 2026-10-30, with the additions in "Sign-off" at the end
**Deciders:** project lead

## Context

Phase 1 is tagged `v0.1`. Phase 2 (`PLAN.md`) has to deliver Liouville's
theorem in Rosenlicht's form and the first "no": `∫ exp(−x²)` is not
elementary. ADR 0002 fixes the base field (`C(x)`, `C` algebraically closed of
characteristic 0, trivial derivation on `C`) and the Liouville form.
`notes/formal-spec.md` §2–§3 and §6 draft the definitions and the Gaussian
statement. This ADR proposes how to build them.

**What exists, checked on the pinned Mathlib v4.35.0** (every name `#check`ed
on 2026-10-30):

- `Differential.mapCoeffs : Derivation ℤ A[X] A[X]` (derive the
  coefficients) and `Differential.implicitDeriv (v : A[X])`, the derivation of
  `A[X]` with `X′ = v`, defined as `mapCoeffs + v • d/dX`.
  `Differential.deriv_aeval_eq_implicitDeriv` says that in any differential
  extension where `x′ = v(x)`, `(p(x))′ = (implicitDeriv v p)(x)`. So the
  polynomial ring `K[t]` with a prescribed `t′` is already in Mathlib.
- `IsLiouville F K` (`Mathlib/FieldTheory/Differential/Liouville.lean`):
  `a ∈ F` with `a = Σ cᵢ·logDeriv uᵢ + v′`, `uᵢ, v ∈ K`, `cᵢ ∈ F`
  constants, has such a form with `uᵢ, v ∈ F`. Also `IsLiouville.trans`
  (needs `Differential.ContainConstants F K`) and
  `isLiouville_of_finiteDimensional` (the algebraic case, char 0).
  `IsLiouville.equiv` transfers only to *algebraic* extensions, so it
  cannot be used for transcendental steps.
- `Differential.ContainConstants A B` needs `[Differential B]` but no
  derivation on `A`, so it can be stated for an intermediate field `A`
  without giving `A` a derivation.
- `Differential` instances on finite-dimensional intermediate fields
  (`Differential.differentialFiniteDimensional`,
  `Differential.differentialAlgebraFiniteDimensional`, unique by
  `Differential.uniqueDifferentialAlgebraFiniteDimensional`). There is
  nothing for infinite-dimensional ones.
- For Thm 5.5.2 (T14): the Nullstellensatz
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` (finitely many
  variables, algebraically closed `K`). Mathlib's `Polynomial.wronskian` is
  the two-polynomial Wronskian `a·b′ − a′·b` on `R[X]`, not the
  differential-field Wronskian of Bronstein Lemma 3.3.5, which is missing.
- **Missing:** a derivation on `RatFunc K` (or any fraction field) extending
  a nontrivial derivation of `K`, and the transcendental cases of
  Liouville's theorem. `Risch` does not yet import
  `Mathlib.FieldTheory.Differential.Liouville`.

**What Phase 1 gives:**
- `ratDerivation`, the quotient-rule derivation `d/dX` on `RatFunc K`, with
  the `Algebra ℤ` diamond workaround `ratFuncIntAlgebra`
  (`notes/mathlib-diamond.md`). `instDifferentialRatFunc` needs
  `[Fact (∀ c : K, c′ = 0)]`, so on `RatFunc C` it is always `d/dx` over
  constants;
- `exists_eq_algebraMap_of_deriv_mul`, which says that a pole of order
  `m ≥ 1` becomes order `m + 1` under `d/dx`. This is the `d/dx` case of
  Bronstein Thm 4.4.2(i), the key step below;
- `not_exists_deriv_eq_inv_X` (`1/x` is not a derivative in `K(x)`);
- the residue and Hermite machinery over `K(x)`.

**Sources** (checked against the PDFs on 2026-10-30, Bronstein through the
OCR text with printed page headers; formulas not re-checked against page
images unless stated):

- Bronstein, *Symbolic Integration I*, 2nd ed.:
  - Thm 3.2.2, p.81: for `t` transcendental over `F` and any
    `w ∈ F(t)`, there is a unique derivation `Δ` on `F(t)` extending `D`
    with `Δt = w`, namely `Δ = κ_D + w·d/dt`, where `κ_D` derives the
    coefficients;
  - Lemma 3.3.5, pp.88–89 (Wronskian test for linear dependence over the
    constants); Cor. 3.3.2, p.89; Lemma 3.3.6, pp.89–90 (a system solved by
    constants of an extension is solved by constants of the base, when those
    are algebraically closed; the proof uses the Nullstellensatz);
  - Def. 3.4.1, p.91: `t` is a *monomial* over `k` if it is transcendental
    and `Dt ∈ k[t]`;
  - Def. 3.4.3, p.97: logarithmic derivative of a `k`-radical;
  - Thms 5.1.1–5.1.2, p.130: a primitive (`Dt ∈ k`) whose derivative is not
    a derivative in `k`, or a hyperexponential (`Dt/t ∈ k`) whose
    logarithmic derivative is not that of a `k`-radical, is a monomial with
    no new constants, and conversely. Transcendence is a *conclusion* there;
  - Def. 5.1.2 and the remark after it, p.131: a monomial in the sense of
    Def. 3.4.1 may add constants (`log 2` over `ℚ`);
  - Defs. 5.1.3–5.1.4, p.133: logarithm, exponential, elementary monomial
    (transcendental, elementary, same constants), elementary extension, and
    "has an elementary integral" (no condition on constants);
  - Thm 5.5.1, p.142, proved on pp.143–144: Case 1a (logarithm) p.143,
    Case 1b (exponential) p.144, Case 2 (algebraic) p.144;
  - Thm 5.5.2, p.144, proved on pp.144–145: with algebraically closed
    constants, an elementary integral in *any* elementary extension gives
    the Liouville form over `K`;
  - Thm 4.4.2(i), p.120 (checked against the page image): for a normal
    irreducible `p` with `ν_p(f) ≠ 0`, `ν_p(Df) = ν_p(f) − 1`.
- Rosenlicht 1972, *Integration in finite terms*:
  - §3, pp.965–966: derivations extend uniquely to algebraic extensions;
  - §4 Lemma, pp.966–967: for `t′ ∈ F` or `t′/t ∈ F` with the same
    constants, the degree of `(f(t))′`, and `f(t) ∣ (f(t))′` only for
    monomials;
  - §5 Theorem, p.968, proved by induction on the tower, with the algebraic
    case on p.969, the log case on pp.969–970 and the exp case on p.970;
    "an easy converse", p.968;
  - §6, pp.970–971: `∫ f·e^g` is elementary iff `f = a′ + a·g′` has a
    solution in `C(z)`, and the Gaussian gives `1 = a′ + 2za`.

### Terminology

- **Monomial** always means Bronstein Def. 3.4.1: `t` transcendental over
  `K` with `t′ ∈ K[t]` (`IsMonomial`). A monomial may add constants.
- **Logarithm** and **exponential** over `K` are Bronstein Def. 5.1.3
  (`IsLogarithmic`, `IsExponential`). They say nothing about transcendence
  or constants.
- **Regular** is this project's word for "transcendental and no new
  constants" (`IsRegular`). It is not a Bronstein term.
- **Elementary monomial** is Bronstein Def. 5.1.3: a regular logarithm or
  exponential (`IsElementaryMonomial`).

The first draft said "regular logarithmic or exponential monomial"; that is
an elementary monomial.

## Decisions

### D1. The derivation of `K(t)`: Bronstein Thm 3.2.2 on `RatFunc K`

The derivation is `Δ = κ_D + w·d/dt` on `RatFunc K`:

- `κ_D` is Mathlib's `Differential.mapCoeffs`, extended from `K[X]` to
  `RatFunc K` by the quotient rule. This is Phase 1's `ratDerivAux`
  argument with `derivative` replaced by an arbitrary
  `Derivation ℤ K[X] K[X]` (Bronstein Thm 3.2.1).
- `d/dt` is Phase 1's `ratDerivation`, unchanged.
- `w ∈ RatFunc K`. Monomials use `w = η(t)` with `η ∈ K[X]`.

**Uniqueness** (`monomialDerivation_unique`, the uniqueness half of
Thm 3.2.2) is proved in T1: any derivation of `RatFunc K` that agrees with
`D` on `K` and sends `X` to `w` is `monomialDerivation w`. H1 uses it.

**Phase 1 is a special case, not rewritten.** When `K`'s derivation is zero,
`κ_D = 0`, so `Δ` with `w = 1` *is* `ratDerivation`; this is a consistency
lemma. `instDifferentialRatFunc` and every Phase 1 statement stay as they
are. No existing definition changes meaning.

### D2. A concrete model as a type synonym

```lean
def MonomialExt (K : Type*) [Field K] (_η : K[X]) : Type _ := RatFunc K
noncomputable instance : Field (MonomialExt K η) := inferInstanceAs (Field (RatFunc K))
noncomputable instance {R : Type*} [Field R] [Algebra R K] : Algebra R (MonomialExt K η) :=
  inferInstanceAs (Algebra R (RatFunc K))
instance {R : Type*} [Field R] [Algebra R K] : IsScalarTower R K (MonomialExt K η)
noncomputable instance : Differential (MonomialExt K η) :=
  ⟨monomialDerivation (algebraMap K[X] (RatFunc K) η)⟩
instance : DifferentialAlgebra K (MonomialExt K η)
instance {R : Type*} [Field R] [Differential R] [Algebra R K] [DifferentialAlgebra R K] :
    DifferentialAlgebra R (MonomialExt K η)
noncomputable def MonomialExt.t {η : K[X]} : MonomialExt K η := (RatFunc.X : RatFunc K)
```

- **Why a synonym:** the derivation depends on the value `η`, so it cannot
  be an instance on `RatFunc K`. On `RatFunc K` it would also clash with
  `instDifferentialRatFunc`, and CLAUDE.md warns that instances are global.
  On a new type, instances cannot change the meaning of anything existing.
- **Example:** the Gaussian field `C(x)(t)` with `t′ = −2x·t` is
  `MonomialExt (RatFunc C) (Polynomial.C (−2·x) * X)`, a `RatFunc` over a
  `RatFunc`.
- **`Algebra R` for every field `R` below `K`** (new in this revision). The
  two-step tower `ℚ(x)(log x)(log log x)` (T10) needs
  `Algebra (RatFunc ℚ) L₂` and `IsScalarTower (RatFunc ℚ) L₁ L₂`, which the
  first draft's `Algebra K` alone does not give. The instance is restricted
  to **fields** `R` on purpose. Scratch check, 2026-10-30:
  - with `[CommRing R]`, the instance also fires at `R = ℤ`, and
    `Derivation.leibniz` fails on `L₂` ("synthesized type class instance is
    not definitionally equal": `instAlgebraMonomialExt` against
    `Ring.toIntAlgebra L₂`). This is the `Algebra ℤ` diamond again;
  - with `[Field R]`, `#synth Algebra ℤ L₂` gives `Ring.toIntAlgebra L₂`,
    and `Derivation.leibniz` rewrites on `L₂` and on the Gaussian model.

  T2 starts by turning both checks into tests.

### D3. Statements are about an abstract `E`; the model is for existence

As in formal-spec §6, headline statements quantify over any differential
extension `E` of `K` with an element `t` satisfying hypotheses. The model
provides:

1. **non-vacuity:** a concrete `E` satisfying the hypotheses;
2. **a place to prove things:** `RatFunc K` has `num`, `denom`, partial
   fractions and Phase 1's API;
3. **a transfer:** every `E = K(t)` with `t` transcendental and
   `t′ = η(t)` is differentially isomorphic to the model (H1, from the
   uniqueness lemma of D1).

Mathlib's `IsLiouville.equiv` is limited to algebraic extensions, so the
project proves its own transfer of `IsLiouville` along a differential
`K`-algebra isomorphism. The proof is short (rewrite through `e.symm`).

### D4. Predicates on elements of `E` (lemma-map MON-3, MON-4, MON-8)

Constants are stated *inside `E`* (`NoNewConstants`). This needs no
`Differential` instance on the intermediate field `K⟮t⟯`. Primitive and
hyperexponential monomials in general (MON-1, MON-2) are not needed for the
exit and are deferred, except the primitive no-new-constants theorem (H2a),
which H8 (LIO-4) needs.

### D5. One transcendental step at a time, on the model

`IsLiouville K E` holds when `E` is generated by an elementary monomial `t`
(H3). It is proved on the model by Rosenlicht's partial-fraction argument
(pp.969–970; Bronstein's Cases 1a–1b, pp.143–144). That argument uses:

- **Rosenlicht's §4 Lemma** (pp.966–967), on degrees of derivatives in
  `K[t]`;
- **"an irreducible `p ≠ t` does not divide `p′`"**, the normal case;
- **"a pole of order `r` at `p` becomes order `r + 1`"** (Bronstein
  Thm 4.4.2(i), p.120). Phase 1's `exists_eq_algebraMap_of_deriv_mul` is
  the special case `K` constant and `t′ = 1`; it is generalized, not
  duplicated.

No general order-function theory (Bronstein Ch. 4) is built. Only what
these two cases need.

### D6. Towers: `ElementaryTower` inside `L`, Liouville by induction (closes formal-spec §7 Q3)

`ElementaryTower` and `HasElementaryIntegral` are as drafted in formal-spec
§3.1–§3.2: generators in `L`, intermediate fields
`IntermediateField.adjoin F (gen '' Set.Iio i)`. Liouville's theorem (H4)
follows Rosenlicht's induction (p.968): rebase at `F₁ = F⟮t₁⟯`, apply the
inductive hypothesis to `L` over `F₁`, then combine with
`IsLiouville.trans`.

- **Tail of a tower** (`ElementaryTower.tail`, T10). The generators
  `t₂, …, tₙ` form an `ElementaryTower F₁ L`. This is pure field
  bookkeeping: `ElementaryTower F₁ L` needs `Differential L` but no
  derivation on `F₁`, and `ContainConstants F₁ L` follows from
  `ContainConstants F L`, again with no derivation on `F₁`.
- **The step `F → F₁`** uses one of:
  - a trivial step, if `t₁ ∈ F`;
  - **algebraic `t₁`: only Mathlib's instances.** `F₁` is
    finite-dimensional over `F`, so it gets `Differential F₁` from
    `differentialFiniteDimensional` and `DifferentialAlgebra F F₁` from
    `differentialAlgebraFiniteDimensional`, and
    `isLiouville_of_finiteDimensional` applies. `restrictDifferential` is
    never used on such a field;
  - **transcendental logarithm or exponential `t₁`:** H3. Such a `t₁` is an
    elementary monomial over `F` automatically, because `ContainConstants F L`
    gives no new constants in `F₁`. Here `F₁` gets `restrictDifferential`
    (S6) through `letI`.
- **`restrictDifferential` is a `@[reducible] def`, not an instance.**
  Mathlib already has an instance on finite-dimensional intermediate fields,
  and two instances would make different elaborations disagree. It is
  reducible so that `x′` in `F₁` unfolds to `L`'s derivative at instance
  transparency. When both apply, an agreement lemma shows they are equal
  (Mathlib's uniqueness result makes this short). The algebraic case uses
  it to get `DifferentialAlgebra F₁ L` for Mathlib's instance.
- **The `letI` pitfall.** Inside `letI := restrictDifferential B hB`, the
  local instance wins over any global one for `Differential B`. If `B` is
  also finite-dimensional, terms elaborated inside and outside the `letI`
  carry different instances, and rewriting with Mathlib lemmas about the
  global instance fails with instance-mismatch errors. Rule: split into
  algebraic and transcendental cases *before* any `letI`, and never `letI`
  on a field where Mathlib's instance applies.
- **Universe of `L`.** `HasElementaryIntegral F` asks for `L : Type u`, the
  universe of `F` (formal-spec §3.2), and so does S8. Every "no elementary
  integral" statement is therefore about extensions in `F`'s universe. An
  elementary extension is finitely generated over `F`, so it has a copy in
  that universe; this is not formalized and no theorem needs it. For the
  README headline (H6c), `F` is in `Type`.

A bundled `DifferentialTower` type was considered and rejected. It
duplicates Mathlib's intermediate fields, and the induction only ever needs
the first step.

### D7. The Gaussian through Rosenlicht's §6 criterion; the plain meaning

H5 is the general criterion: for `t = e^g` regular over `F`,
`HasElementaryIntegral E (f·t) ↔ ∃ a ∈ F, f = a′ + a·g′` (Rosenlicht
pp.970–971). The Gaussian (H6) is then:

1. **Regularity:** `−2x` is not the logarithmic derivative of a
   `C(x)`-radical, because `n·(−2x) = v′/v` with `v′/v` a proper fraction
   (MON-8). Then H2b applies.
2. **Unsolvability:** `a′ − 2x·a = 1` has no solution in `C(x)`. By the
   pole lemma (T5), `a` is a polynomial; then the degrees disagree
   (Rosenlicht p.971, Conrad Ex. 4.6).

**`[IsAlgClosed C]` is dropped from H6** (approved). The proof does not use
it, and H6 holds over any `C` of characteristic 0. Its meaning is the
same-constants one: no elementary extension `L` of `E` with
`Const(L) = Const(E)` contains an antiderivative of `t`.

**The plain meaning** ("no elementary extension at all") needs two more
theorems, both now in the Phase 2 exit:

- H7, Bronstein Thm 5.5.2 (p.144): if `Const(F)` is algebraically closed,
  an antiderivative in *any* elementary extension gives the Liouville form
  over `F`;
- H8, the converse of Liouville (LIO-4; Rosenlicht p.968): the Liouville
  form gives `HasElementaryIntegral F f`.

With H6′, they give H6c at `C = AlgebraicClosure ℚ`: `exp(−x²)` has no
antiderivative in any elementary extension of `C(x)(e^{−x²})`, with or
without new constants. H6c is the README headline.

**Risk 4 of the first draft is closed.** Rosenlicht's argument on
pp.970–971 uses the Liouville form over `F(t)`, partial fractions in
`F[t]`, and the §4 Lemma, which needs `F(t)` to have `F`'s constants
(`IsRegular`). Nothing uses that `C` is algebraically closed or that
`F = C(z)`. H5 is stated for any `F` of characteristic 0.

## Definitions needing sign-off

All of these would live in `Risch/DifferentialAlgebra/` or be
`Differential` instances, so CLAUDE.md requires approval. Each comes with
the sanity tests listed, including negative controls. `ℚ(x)` below is
`RatFunc ℚ` with `x′ = 1` (the scoped Phase 1 instances).
`L₁ = ℚ(x)(t₁)` with `t₁′ = 1/x` (`t₁ = log x`), and
`L₂ = L₁(t₂)` with `t₂′ = 1/(x·t₁)` (`t₂ = log log x`), both as models.

| # | Definition | Sanity tests (in `Test/`) |
|---|---|---|
| S1 | `coeffDerivation` (κ_D on `RatFunc K`), `monomialDerivation w` | `monomialDerivation w X = w`; `c′` agrees with `K` for `c ∈ K`; **over `K = ℚ(x)`, so κ_D ≠ 0:** `(x·t)′ = t + x·w` and `(1/(x + t))′ = −(1 + w)/(x + t)²`; uniqueness lemma `monomialDerivation_unique`; for zero `D` on `K` and `w = 1`, equals `ratDerivation` (consistency); negative: `w = 0` and zero `D` gives the zero derivation, while `w = 1` does not |
| S2 | `MonomialExt K η`; its `Field`, `Algebra R` and `IsScalarTower R K` (fields `R`), `Differential`, `DifferentialAlgebra R` instances; `MonomialExt.t` | `t′ = η(t)`; Gaussian model: `t′ = −2x·t`, `x′ = 1`; `t` not a constant for `η ≠ 0`; `Derivation.leibniz` on the Gaussian model and on `L₂`; `Algebra ℤ L₂` is `Ring.toIntAlgebra` (diamond checks, D2) |
| S3 | `IsMonomial`, `IsLogarithmic`, `IsExponential` (Bronstein Defs. 3.4.1 and 5.1.3) | positive: `t₁` over `ℚ(x)` is logarithmic (`b = x`); `t` with `t′ = t` over `ℚ(x)` is exponential (`b = x`); the Gaussian `t` is exponential (`b = −x²`). Negative: the Gaussian `t` is not logarithmic; `t₁` is not exponential; over `ℚ(x)`, `t′ = t²` is a monomial but neither; over `ℚ`, `t′ = 1` is a monomial but neither (every logarithmic derivative in `ℚ` is 0); with `t′ = 1`, `t²` is transcendental but **not** a monomial (`(t²)′ = 2t ∉ K[t²]`) |
| S4 | `NoNewConstants`, `IsRegular`, `IsElementaryMonomial` (Def. 5.1.3, MON-4) | positive: `t₁` over `ℚ(x)` is regular (H2a with `not_exists_deriv_eq_inv_X`); the Gaussian model is regular (after T6). Negative, **transcendental and elementary but not regular**, over `L₁`: `t′ = 1/x` (logarithmic; `t − t₁` is a new constant) and `t′ = t/(2x)` (exponential with `b = t₁/2`; `t²/x` is a new constant). Also `η = 0` is not regular |
| S5 | `IsLogDerivRadical` (Def. 3.4.3, MON-8) | `2/x` is one (`v = x²`, `n = 1`); `1/(2x)` is one (`n = 2`, `v = x`); `0` is one (`v = 1`); negative: `−2x` is not; `1/x²` is not, although it is a derivative (`−(1/x)′`) |
| S6 | `restrictDifferential` on a `D`-stable intermediate field (a `@[reducible] def`) | agrees with `L` on elements; agreement lemma with Mathlib's instance on finite-dimensional fields; **on a proper subfield:** `B = ℚ(x)⟮t₁⟯ ⊊ L₂` (`B ≠ ⊤` proved), where the restricted derivation sends `t₁` to `1/x`, so it is not zero |
| S7 | `IsElementaryOver`, `ElementaryTower`, `HasElementaryIntegral` (formal-spec §3.1–§3.2, unchanged) | the empty tower; `f = v′` gives `HasElementaryIntegral` with `L = F`; the T10 and T12 controls below (`1/x` through a log step, the two-step tower, `IsEmpty`, `¬ HasElementaryIntegral ℚ 1`, the Gaussian field's own derivative) |
| S8 | `HasElementaryIntegralAnyConstants` (new; Bronstein Def. 5.1.4, p.133: S7 without `ContainConstants`) | S7 implies S8; the model `t′ = 0` over `ℚ(x)` is an elementary extension (a logarithm of `1`) with a new constant, so S8's extensions may add constants (`¬ ContainConstants`); with H7 and H8, S7 ↔ S8 when the constants are algebraically closed |
| S9 | `ConstantsAlgClosed F` (new): `IsAlgClosed (Risch.Constants F)` | holds for `RatFunc (AlgebraicClosure ℚ)`; negative: fails for `ℚ(x)` (`X² − 2`) |

## Headline statements (sign-off)

These elaborate against the pinned Mathlib with `sorry` proofs, checked in a
scratch file on 2026-10-30 that is not in the repository, together with the
S1 tests over `ℚ(x)`, the supporting statements, the fallback predicate and
the T10/T12 controls below. `E` is a differential field with
`[Algebra K E] [DifferentialAlgebra K E]`.

```lean
/-- H1 (Bronstein Thm 3.2.2, p.81, uniqueness half): every `K(t)` is the model. -/
theorem exists_monomialExt_equiv {η : K[X]} (t : E) (htr : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) (ht : t′ = aeval t η) :
    ∃ e : MonomialExt K η ≃ₐ[K] E, e MonomialExt.t = t ∧ ∀ x, e x′ = (e x)′

/-- H2a. Weakened forward direction of Bronstein Thm 5.1.1 (p.130): there,
transcendence is a conclusion; here it is a hypothesis. Primitive version. -/
theorem noNewConstants_of_primitive [CharZero K] (t : E) (a : K)
    (ht : t′ = algebraMap K E a) (htr : Transcendental K t)
    (h : ∀ v : K, v′ ≠ a) : NoNewConstants K t

/-- H2a, logarithm case: a corollary (`a = logDeriv b`). -/
theorem noNewConstants_of_logarithm [CharZero K] (t : E) (b : K)
    (ht : t′ = algebraMap K E (Differential.logDeriv b)) (htr : Transcendental K t)
    (h : ∀ v : K, v′ ≠ Differential.logDeriv b) : NoNewConstants K t

/-- H2b. Weakened forward direction of Bronstein Thm 5.1.2 (p.130): transcendence
assumed, and only the exponential case `t′/t = b′` of a hyperexponential. -/
theorem noNewConstants_of_exponential [CharZero K] (t : E) (b : K)
    (ht : t′ = algebraMap K E b′ * t) (htr : Transcendental K t)
    (h : ¬ IsLogDerivRadical b′) : NoNewConstants K t

/-- H3 (Rosenlicht 1972 §5, pp.969–970; Bronstein Thm 5.5.1, Cases 1a–1b, pp.143–144). -/
theorem isLiouville_of_isElementaryMonomial [CharZero K] (t : E)
    (ht : IsElementaryMonomial K t) (hgen : IntermediateField.adjoin K {t} = ⊤) :
    IsLiouville K E

/-- H4 Liouville (Rosenlicht 1972 §5, p.968; Bronstein Thm 5.5.1, p.142). -/
theorem liouville {F : Type u} [Field F] [CharZero F] [Differential F] {f : F}
    (h : HasElementaryIntegral F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- H5 (Rosenlicht 1972 §6, pp.970–971). Any `F` of characteristic 0 (D7). -/
theorem hasElementaryIntegral_mul_exp_iff {F : Type v} {E : Type u} [Field F] [CharZero F]
    [Differential F] [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E]
    (t : E) (g f : F) (ht : t′ = algebraMap F E g′ * t) (hreg : IsRegular F t)
    (hgen : IntermediateField.adjoin F {t} = ⊤) :
    HasElementaryIntegral E (algebraMap F E f * t) ↔ ∃ a : F, f = a′ + a * g′

/-- H6 (formal-spec §6.1 without `[IsAlgClosed C]`). Same-constants meaning: no
elementary extension of `E` with the constants of `E` contains an antiderivative
of `t`. For the plain meaning see H6c. -/
theorem gaussian_not_elementary (C : Type u) [Field C] [CharZero C]
    [Differential C] [Fact (∀ c : C, c′ = 0)]
    {E : Type u} [Field E] [Differential E] [Algebra (RatFunc C) E]
    [DifferentialAlgebra (RatFunc C) E] (t : E)
    (ht : Transcendental (RatFunc C) t)
    (hgen : IntermediateField.adjoin (RatFunc C) {t} = ⊤)
    (hdt : t′ = algebraMap (RatFunc C) E (-2 * RatFunc.X) * t) :
    ¬ HasElementaryIntegral E t

/-- H6′, non-vacuity: H6 applied to the model. -/
theorem gaussian_not_elementary_model (C : Type u) [Field C] [CharZero C]
    [Differential C] [Fact (∀ c : C, c′ = 0)] :
    ¬ HasElementaryIntegral (MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))
      (MonomialExt.t : MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))

/-- H7 (Bronstein Thm 5.5.2, p.144): new constants do not help when the
constants are algebraically closed. -/
theorem liouville_anyConstants {F : Type u} [Field F] [CharZero F] [Differential F] {f : F}
    (hC : ConstantsAlgClosed F) (h : HasElementaryIntegralAnyConstants F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- H8 (LIO-4; Rosenlicht p.968, "an easy converse"). -/
theorem hasElementaryIntegral_of_liouville {F : Type u} [Field F] [CharZero F] [Differential F]
    {f : F} (h : ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F)
      (v : F), f = ∑ i, c i * Differential.logDeriv (u i) + v′) :
    HasElementaryIntegral F f

/-- H6c, the README headline: closed, no hypotheses, plain meaning. -/
theorem gaussian_not_elementary_algebraicClosure :
    letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
    letI : Fact (∀ c : AlgebraicClosure ℚ, c′ = 0) := ⟨fun _ => rfl⟩
    ¬ HasElementaryIntegralAnyConstants
      (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (Polynomial.C (-2 * RatFunc.X) * X))
      MonomialExt.t
```

H6c uses statement-level `letI`, so it adds no `Differential` instance on
`AlgebraicClosure ℚ`.

Supporting statements (not headline; listed because they fix interfaces):

```lean
/-- D1, uniqueness half of Bronstein Thm 3.2.2 (p.81). -/
theorem monomialDerivation_unique (w : RatFunc K) (Δ : Derivation ℤ (RatFunc K) (RatFunc K))
    (hK : ∀ c : K, Δ (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c′)
    (hX : Δ RatFunc.X = w) : Δ = monomialDerivation w

/-- D6, tail of a tower. -/
theorem ElementaryTower.tail (T : ElementaryTower F L) (h0 : 0 < T.n) :
    ∃ T' : ElementaryTower (IntermediateField.adjoin F {T.gen ⟨0, h0⟩}) L,
      ∃ h : T'.n + 1 = T.n, ∀ i : Fin T'.n, T'.gen i = T.gen (Fin.cast h i.succ)
```

(`Derivation ℤ` here stands for the explicit `Ring.toIntAlgebra` form that
`ratDerivation` uses.)

The predicates (S3–S5, S8, S9):

```lean
def IsMonomial (t : E) : Prop := Transcendental K t ∧ ∃ η : K[X], t′ = aeval t η
def IsLogarithmic (t : E) : Prop :=
  ∃ b : K, b ≠ 0 ∧ t′ = algebraMap K E (Differential.logDeriv b)
def IsExponential (t : E) : Prop :=
  t ≠ 0 ∧ ∃ b : K, Differential.logDeriv t = algebraMap K E b′
def NoNewConstants (t : E) : Prop :=
  ∀ y ∈ IntermediateField.adjoin K {t}, y′ = 0 → y ∈ (algebraMap K E).range
def IsRegular (t : E) : Prop := Transcendental K t ∧ NoNewConstants K t
def IsElementaryMonomial (t : E) : Prop :=
  IsRegular K t ∧ (IsLogarithmic K t ∨ IsExponential K t)
def IsLogDerivRadical (a : K) : Prop :=
  ∃ (n : ℤ) (v : K), n ≠ 0 ∧ v ≠ 0 ∧ (n : K) * a = Differential.logDeriv v

def HasElementaryIntegralAnyConstants (F : Type u) [Field F] [Differential F]
    (f : F) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra F L)
    (_ : DifferentialAlgebra F L),
    Nonempty (ElementaryTower F L) ∧ ∃ g : L, g′ = algebraMap F L f
def ConstantsAlgClosed (F : Type*) [Field F] [Differential F] : Prop :=
  IsAlgClosed (Risch.Constants F)
```

Names follow the planned IDs in `notes/lemma-map.md`: MON-3
`IsLogarithmic`/`IsExponential`, MON-4 `IsRegular`, MON-8
`IsLogDerivRadical`, LIO-4 `hasElementaryIntegral_of_liouville`. The
converse directions of Thms 5.1.1–5.1.2 (MON-6, MON-7 as iff) are lemma
targets, not exit requirements.

## Exit criteria

**Milestone `v0.2`:** T0–T12 done: H4, H6, H6′ and the closed corollary
at `AlgebraicClosure ℚ` in the same-constants meaning (T12 (iv)).

**Phase 2 exit:** T0–T15 done (T16 is optional); T13–T14 (H8, H7) and T15
(the plain-meaning headline H6c) complete Phase 2 after `v0.2`. Concretely, with no
`sorry`, only the three allowed axioms, and all controls below proved:

1. `liouville` (H4) and its converse (H8);
2. `liouville_anyConstants` (H7, Bronstein Thm 5.5.2);
3. `gaussian_not_elementary` (H6), `gaussian_not_elementary_model` (H6′)
   and `gaussian_not_elementary_algebraicClosure` (H6c), with H6c the
   README headline.

The `PLAN.md` exit also asks for a paper draft, which is not a Lean task and
is not estimated here.

**T10 exit (towers and H4)**, in addition to H4 and `ElementaryTower.tail`:

- (i) positive control: `HasElementaryIntegral (RatFunc ℚ) X⁻¹` through a
  genuine log step, `L = L₁`, with `ContainConstants (RatFunc ℚ) L₁` proved
  (H2a with `not_exists_deriv_eq_inv_X`), not assumed;
- (ii) the two-step tower: `∃ T : ElementaryTower (RatFunc ℚ) L₂` with
  `T.gen = ![t₁, t₂]`, where `t₂`'s step is checked over `ℚ(x)⟮t₁⟯`. This
  pins the `Set.Iio` indexing: if every step were taken over `F`, (ii)
  would fail, since `t₂` is not elementary over `ℚ(x)`;
- (iii) negative controls:
  - `IsEmpty (ElementaryTower ℚ (MonomialExt ℚ 1))` (`t′ = 1` over `ℚ`).
    It is proved from the definitions: every generator would have to be a
    constant, hence in `ℚ`. It also catches `Set.Iic` indexing, under which
    every generator is algebraic over its own step;
  - `¬ HasElementaryIntegral ℚ 1`. A proof that avoids H4 would repeat H4
    for this case, so this one may use H4. It still shows that the
    definition is not trivially true.

**T12 exit (the Gaussian)**, in addition to H6 and H6′:

- (i) positive control in the same field:
  `HasElementaryIntegral E (−2x·t)` for the Gaussian model `E` over `ℚ`
  (`g = t`), so H6′ does not hold merely because `HasElementaryIntegral`
  is false everywhere in `E`;
- (iv) the closed same-constants corollary at `C = AlgebraicClosure ℚ`
  (H6′ instantiated with statement-level `letI`, as in H6c).

**T2 exit (diamond tests, added at sign-off).** The field-restricted
`Algebra R (MonomialExt K η)` instance is checked at `R = K` against the
direct `Algebra K (RatFunc K)` instance, and at `R = ℚ` against
`DivisionRing.toRatAlgebra`: the instances agree definitionally, and
`Derivation.leibniz` rewrites at each. If either fails, work stops and is
reported before going further.

**T15 exit:** H6c, from H6′, H7 and H8, with the README headline switched
to it.

## Ordered tasks

Size is the expected Lean size, library plus tests. "Weeks" means focused
person-weeks, as in ADR 0003. Each task ends with `lake build` green, the
axiom audit and the import check passing, sanity tests with negative
controls, and lemma-map rows.

| # | Task | Depends on | Exit criterion | Size | Weeks |
|---|---|---|---|---|---|
| T0 | Sign-off on S1–S9 and H1–H8 (this ADR); import `Mathlib.FieldTheory.Differential.Liouville` | — | approved; `#check IsLiouville` from `Risch` | — | — |
| T1 | `coeffDerivation`, `monomialDerivation` (D1); uniqueness; consistency with `ratDerivation` | T0 | S1 tests, including those over `ℚ(x)` | ~350 | 1.5–2.5 |
| T2 | `MonomialExt` and its instances (D2), `t′ = η(t)`, `Transcendental`, `adjoin = ⊤`; diamond checks first | T1 | S2 tests, including the diamond tests below | ~250 | 1–2 |
| T3 | H1; `IsLiouville` transfer along differential isomorphisms | T1, T2 | H1 proved | ~300 | 1–2 |
| T4 | Predicates S3–S5 | T2 | S3–S5 tests (those needing T6 move there) | ~250 | 1–1.5 |
| T5 | Monomial toolkit: Rosenlicht §4 Lemma; `p ∤ p′` for normal irreducible `p`; pole order `r → r + 1` (generalizing Phase 1's lemma); partial-fraction uniqueness in `K(t)` | T2 | lemmas proved | ~600 | 3–4 |
| T6 | H2a (primitive, and the logarithm corollary), H2b | T4, T5 | proved; S4 tests | ~400 | 2–3 |
| T7 | H3, logarithmic case | T5, T6 | proved | ~500 | 3–4 |
| T8 | H3, exponential case (reuses T7) | T7 | H3 proved | ~400 | 2–3 |
| T9 | `restrictDifferential` (S6, reducible), tower fields closed under `D`, agreement with Mathlib's finite-dimensional instance | T2 | S6 tests, including the proper subfield | ~450 | 2–4 |
| T10 | S7 definitions; `ElementaryTower.tail`; H4 by induction (D6) | T3, T8, T9 | H4 proved; T10 controls (i)–(iii) | ~800 | 4–5 |
| T11 | H5 (Rosenlicht §6) | T5, T10 | H5 proved | ~400 | 2–3 |
| T12 | H6, H6′: regularity of `exp(−x²)`, `a′ − 2x·a = 1` unsolvable | T5, T6, T11 | H6, H6′ proved; T12 controls (i), (iv) | ~350 | 2.5–3 |
| T13 | H8 (LIO-4): prepend a log step to a tower; adjoin the `log uᵢ` one at a time, skipping those already integrable | T6, T10 | H8 proved | ~600 | 3–4 |
| T14 | H7 (Bronstein Thm 5.5.2): Lemma 3.3.5 (Wronskian), Cor. 3.3.2, Lemma 3.3.6 (Nullstellensatz), the theorem; S8, S9 | T9, T10 | H7 proved; S8, S9 tests | ~1,100 | 5–8 |
| T15 | H6c; README headline | T12, T13, T14 | H6c proved | ~100 | 0.5 |
| T16 | *Optional, not an exit requirement:* `exp(x)/x`, `sin x / x` (formal-spec §6.2–6.3) via H5; task 12 (rational Liouville lemma, Thm 2.4.1(i)/(iii)) | T11 | as stated | ~500 | 2.5–4 |

T14's proof of Thm 5.5.2 rebases at `F = K(Const(E))`, an intermediate
field that is usually infinite-dimensional, so it uses T9's
`restrictDifferential`. It writes the finitely many `v`, `uᵢ`, `cᵢ` from H4
as rational functions of finitely many constants `a₁, …, aₘ`, instead of
relying on `Const(E)` being finitely generated, which Bronstein asserts
without proof.

## Estimates

- **Focused person-weeks** (T1–T15): about 33–50 weeks, roughly 6,900
  lines. The first draft said 22–34 weeks and 4,500 lines. The increase is
  T13 (3–4 weeks), T14 (5–8), T15 and the added controls. This is beyond
  `PLAN.md`'s 3–6 months for Phase 2.
- **Calibration against Phase 1:** ADR 0003 estimated 18–30 weeks for
  Phase 1. With AI assistance, it took about 20 hours of wall-clock time
  (2026-10-29 04:02 to 2026-10-30 00:08) and about 4,300 lines of library
  code. I do not expect the same ratio here:
  - the mathematics is less standard in Lean form (partial fractions in
    `K(t)` over a non-constant `K`, order arguments, specialization of
    constants in T14);
  - Mathlib support is thinner (no fraction-field derivations; no instance
    for infinite-dimensional intermediate fields; no differential-field
    Wronskian);
  - T9, T10 and T14 involve instance plumbing, which went slowest in
    Phase 1 (the `Algebra ℤ` diamond, which D2's scratch check has already
    met once in Phase 2).
- **AI-assisted guess:** 2–5× Phase 1's effort per line, so about 2–4 weeks
  of calendar time. Most of the uncertainty is in T5, T7, T9–T10 and T14,
  plus human review at the sign-off points. Treat this as a guess, not a
  commitment.

## Risks

1. **Instance plumbing (T2, T9, T10, T14).** Possible problems:
   - the `Algebra ℤ` diamond on iterated models (met once already; D2);
   - `IsScalarTower` instances between `F`, `F⟮t₁⟯` and `L`;
   - the `letI` pitfall (D6).

   *Mitigation:* T2 starts with the diamond checks; S6 states the agreement
   lemma first; D6 makes the case split before any `letI`.

   *Preferred fallback, if plumbing dominates:* a descent predicate on
   intermediate fields of `L` that uses `L`'s derivation directly, so no
   subfield needs a `Differential` instance (elaborated in the scratch
   file):

   ```lean
   def IsLiouvilleIn (A B : IntermediateField F L) : Prop :=
     ∀ a ∈ A, ∀ (ι : Type) [Fintype ι] (c : ι → L) (u : ι → L) (v : L),
       (∀ x, c x ∈ A ∧ (c x)′ = 0) → (∀ x, u x ∈ B) → v ∈ B →
       a = ∑ x, c x * Differential.logDeriv (u x) + v′ →
       ∃ (ι₀ : Type) (_ : Fintype ι₀) (c₀ : ι₀ → L) (u₀ : ι₀ → L) (v₀ : L),
         (∀ x, c₀ x ∈ A ∧ (c₀ x)′ = 0) ∧ (∀ x, u₀ x ∈ A) ∧ v₀ ∈ A ∧
         a = ∑ x, c₀ x * Differential.logDeriv (u₀ x) + v₀′
   ```

   H4 would then be proved by induction on `IsLiouvilleIn` along the tower,
   with `IsLiouville.trans` replaced by the (easy) transitivity of
   `IsLiouvilleIn`. The cost: Mathlib's `isLiouville_of_finiteDimensional`
   needs a `Differential` instance on its base, so algebraic steps would be
   reproved inside `L` by the trace argument (Bronstein Case 2, p.144),
   about 2–3 more weeks. `IsLiouvilleIn` is a definition, so it needs
   sign-off before use. The headline statements do not change.

   **Any restricted notion gets a new name.** If H4 can only be proved for
   restricted towers (for example, transcendental steps only), the
   restricted predicate is a new definition with its own name (for example
   `HasExpLogTowerIntegral`), `HasElementaryIntegral` keeps its meaning,
   and the Phase 2 exit is **not met**.
2. **Universe of `L`** (D6). The definitions quantify over extensions in
   `F`'s universe. H4, H7 and H8 are unaffected. H5 allows `F` and `E` in
   different universes; its converse builds `L` in `E`'s universe.
3. **T5 scope creep** toward Bronstein's general order theory (Ch. 4). Keep
   to what T7, T8 and T11 use.
4. *(Closed in this revision; see D7.)*
5. **T14 is the largest new item.** Lemma 3.3.5 (Wronskian over the
   constants) has no Mathlib counterpart, and Lemma 3.3.6 needs the
   Nullstellensatz over `Const(F)`, applied to polynomials over `F`
   decomposed along a `Const(F)`-basis of `F`. If T14 stalls, H6c could be
   stated with `HasElementaryIntegral` (same constants) instead of S8, but
   then the headline would not have its plain meaning; that change would
   need sign-off, and the exit as written would not be met.

## Consequences

- **formal-spec:** §7 Q3 (tower representation) is closed by D6. §2.1's
  "monomial = primitive or hyperexponential" is replaced by Bronstein's
  Def. 3.4.1 (`IsMonomial`), with logarithms and exponentials as the cases
  used. §6.1 loses `[IsAlgClosed C]` (D7). §3.2's note that the headline
  theorems do not need Thm 5.5.2 becomes out of date, since H6c does. The
  §3.3 citation of Bronstein's proof is corrected to pp.143–144 in this
  revision.
- **lemma map:** gains rows for S1–S9 and H1–H8. MON-1 and MON-2
  (primitive, hyperexponential in general) and TOW-2 are deferred.
- **PLAN.md:** Phase 2's task list is replaced by T0–T16, and its estimate
  by the one above.
- **Phase 1:** no Phase 1 definition or statement changes (D1).

## Review record (2026-10-30)

Independent review of the first draft (findings summarized by the human;
probe files in `~/scratch/review-adr0004/`, not in the repository).

| Finding | Change |
|---|---|
| H1 | Risk 1: restricted notions get a new name, and the exit is then not met; `IsLiouvilleIn` is the preferred fallback |
| H2 | T10 and T12 exits: positive controls, the two-step tower, negative controls, the closed corollary |
| M1 | `[IsAlgClosed C]` dropped from H6 (approved); H6 docstring; H7, H8 and H6c added to the exit and estimated (T13–T15) |
| M2 | S1 tests over `ℚ(x)`; `monomialDerivation_unique` |
| M3 | `ElementaryTower.tail`; `restrictDifferential` reducible; algebraic steps use only Mathlib's instances; the `letI` pitfall (D6) |
| L1 | `η` implicit in H1 |
| L2 | Thm 5.5.1 proof cited as pp.143–144, here and in formal-spec §3.3 |
| L3 | Terminology section; "elementary monomial" replaces "regular logarithmic or exponential monomial" |
| L4 | H2a/H2b docstrings say "weakened forward direction"; H2a is the primitive version, with the logarithm case a corollary |
| L5 | H5 with `IsRegular` and separate universes; Risk 4 closed |
| L6 | T12 depends on T5 (dependency column added) |
| L7 | S6 tested on the proper subfield `ℚ(x)⟮t₁⟯ ⊊ L₂` |
| L8 | Stronger S3/S4 controls (monomials that are neither; elementary but not regular) |
| L9 | Universe note for `L` (D6, Risk 2) |

Found while revising: `Algebra K (MonomialExt K η)` alone does not support
iterated towers, and the general `Algebra R` instance must be restricted to
fields to avoid the `Algebra ℤ` diamond (D2).

## Sign-off (2026-10-30)

Signed off by the human with these additions, applied above:

1. T2's exit includes the diamond tests at `R = K` and `R = ℚ`; if either
   fails, stop and report.
2. Interpretations confirmed: `¬ HasElementaryIntegral ℚ 1` may use H4;
   the S3/S4 controls are as listed. Names approved. `ConstantsAlgClosed F`
   is `IsAlgClosed (Risch.Constants F)` (the existing subfield in
   `Risch/DifferentialAlgebra/Basic.lean`), not the custom polynomial
   condition of the review draft.
3. Milestone `v0.2` after T0–T12; T13–T15 complete Phase 2.

## Implementation notes (T0–T12, 2026-10-30)

Where the code departs from the plan above; no signed-off statement or
definition changed.

- **Instances on `MonomialExt` (D2).** Final layout: a direct
  `instAlgebraBase : Algebra K (MonomialExt K η)` with high priority, and the
  general field-restricted `instAlgebra : Algebra R (MonomialExt K η)` with
  low priority. A single general instance at default priority lost to
  `DivisionRing.toRatAlgebra` at `K = ℚ` (T4); at high priority it shadowed
  Mathlib's `Algebra ↥⊥ (MonomialExt ℚ η)` (T10). Both diamonds and the
  checks are in `notes/mathlib-diamond.md` and `Test/MonomialExtDiamond.lean`.
- **T5 uses valuations, not partial fractions.** The toolkit works with
  Mathlib's `p`-adic valuation on `K(t)` (`Risch/Monomial/Valuation.lean`):
  pole orders, logarithmic derivatives, "no poles ⇒ polynomial". The
  partial-fraction uniqueness item is not needed.
- **Helper definitions** (not semantic, outside `DifferentialAlgebra/`
  except `restrictDifferential`): `valuationAt`, `heightOneOfIrreducible`,
  `ModelNoNewConstants` (the model's constants lie in `K`), `ratFuncLift`
  (`K(X) → E`, `X ↦ t`). `NoNewConstants K t ↔ ModelNoNewConstants η`
  (`noNewConstants_iff_model`) connects them to the signed-off predicates.
- **T7 and T8** were done on one branch (`phase2-t7-t8`); the exponential
  case reuses the logarithmic machinery.
- **H5's proof** compares the coefficient of `t^{k+1}` instead of
  Rosenlicht's degree argument, and does not need the `cᵢ` to be constants.
- **Moved tests.** The S4 positive controls are in T6
  (`Test/MonomialConstants.lean`); the S5 control "`1/x²` is not a
  logarithmic derivative of a radical" is in T5 (`Test/MonomialToolkit.lean`).
- **Parsing trap.** `Polynomial.C RatFunc.X⁻¹` parses as
  `(Polynomial.C RatFunc.X)⁻¹`; write `Polynomial.C (RatFunc.X⁻¹)`. The
  scratch file behind the first draft had this error in the definition of
  `L₁`; the ADR text was not affected.


## Implementation notes (T13–T15, 2026-10-30)

Where the code departs from the plan above (Phase 2 review L1). No
signed-off statement or definition changed.

- **H8 (T13) skips integrable logarithms.** `exists_logExtension` adjoins
  `log uᵢ` as a model step only when `uᵢ′/uᵢ` has no antiderivative in the
  field built so far; otherwise it uses that antiderivative. Each adjoined
  step then adds no constants by H2a. Every generator is a logarithm of an
  element of `F`, so the tower's order is irrelevant.
- **Cor. 3.3.2 without the Wronskian (T14).** The T14 row and Risk 5 list
  Bronstein Lemma 3.3.5 (the Wronskian, p.88). It is not formalized:
  `exists_const_dependence` proves Cor. 3.3.2 (p.89) by induction on the
  support of a dependence (normalize, differentiate, recurse).
- **Lemma 3.3.6 in the form used (T14).** `exists_const_specialization`
  proves it for one equation and one inequation, not an arbitrary set `S`;
  that is all Thm 5.5.2 needs. The polynomials are split along a basis of
  the `Const(F)`-span of their coefficients, and Mathlib's
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` is applied over
  `Const(F)`.
- **No finite generation of `Const(E)` (T14).** As planned, H7 rebases at
  `M = F⟮Const(L)⟯` and collects only the finitely many constants the
  Liouville data use. Bronstein's proof (p.145) uses
  `Const(E) = C(a₁, …, a_m)`; the claim is true for elementary `E` but is
  stated without proof there.
- **Helper definitions (T14)**, in `Risch/Monomial/Specialize.lean`, not
  `DifferentialAlgebra/`: `basisComponent` (the component of a polynomial
  along a basis vector), `mvCoeffDeriv` (`κ_D` on several variables),
  `liouvillePoly` (the polynomial whose vanishing is a Liouville identity).
  None appears in a headline statement or S-definition (Phase 2 review §4).
- **Added statements (not signed off as headlines):**
  `elementary_iff_liouville_form` (H4 and H8), `HasElementaryIntegral.anyConstants`
  (S7 ⇒ S8, in `Elementary.lean`), `hasElementaryIntegral_iff_anyConstants`
  (S7 ↔ S8 under S9), and, behind H6c,
  `gaussian_not_elementary_model_anyConstants` (any algebraically closed
  `C`) and `constantsAlgClosed_gaussianModel`.
- **Page citation.** Thm 5.5.2 is stated on p.144 and proved on p.145.
