# ADR 0004: Phase 2 design: monomial extensions, Liouville, the Gaussian

**Date:** 2026-10-30
**Status:** proposed (awaiting review; no code written)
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
- `Differential` instances on finite-dimensional intermediate fields
  (`Differential.differentialFiniteDimensional`, unique by
  `Differential.uniqueDifferentialAlgebraFiniteDimensional`). There is
  nothing for infinite-dimensional ones.
- **Missing:** a derivation on `RatFunc K` (or any fraction field) extending
  a nontrivial derivation of `K`, and the transcendental cases of
  Liouville's theorem. `Risch` does not yet import
  `Mathlib.FieldTheory.Differential.Liouville`.

**What Phase 1 gives:**
- `ratDerivation`, the quotient-rule derivation `d/dX` on `RatFunc K`, with
  the `Algebra ℤ` diamond workaround `ratFuncIntAlgebra`
  (`notes/mathlib-diamond.md`);
- `exists_eq_algebraMap_of_deriv_mul`, which says that a pole of order
  `m ≥ 1` becomes order `m + 1` under `d/dx`. This is the `d/dx` case of
  Bronstein Thm 4.4.2(i), the key step below;
- the residue and Hermite machinery over `K(x)`.

**Sources** (checked against the PDFs on 2026-10-30, Bronstein through the
OCR text with printed page headers; formulas not re-checked against page
images unless stated):

- Bronstein, *Symbolic Integration I*, 2nd ed.:
  - Thm 3.2.2, p.81: for `t` transcendental over `F` and any
    `w ∈ F(t)`, there is a unique derivation `Δ` on `F(t)` extending `D`
    with `Δt = w`, namely `Δ = κ_D + w·d/dt`, where `κ_D` derives the
    coefficients;
  - Def. 3.4.1, p.91: `t` is a *monomial* over `k` if it is transcendental
    and `Dt ∈ k[t]`;
  - Def. 3.4.3, p.97: logarithmic derivative of a `k`-radical;
  - Thms 5.1.1–5.1.2, p.130: no new constants for primitive and
    hyperexponential monomials;
  - Defs. 5.1.3–5.1.4, p.133: logarithm, exponential, elementary monomial,
    elementary extension;
  - Thm 5.5.1, p.142, with its transcendental cases on pp.142–143:
    Liouville;
  - Thm 4.4.2(i), p.120 (checked against the page image): for a normal
    irreducible `p` with `ν_p(f) ≠ 0`, `ν_p(Df) = ν_p(f) − 1`.
- Rosenlicht 1972, *Integration in finite terms*:
  - §3, pp.965–966: derivations extend uniquely to algebraic extensions;
  - §4 Lemma, pp.966–967: for `t′ ∈ F` or `t′/t ∈ F` with the same
    constants, the degree of `(f(t))′`, and `f(t) ∣ (f(t))′` only for
    monomials;
  - §5 Theorem, p.968, proved by induction on the tower, with the algebraic
    case on p.969, the log case on pp.969–970 and the exp case on p.970;
  - §6, p.971: `∫ f·e^g` is elementary iff `f = a′ + a·g′` has a solution
    in `C(z)`, and the Gaussian gives `1 = a′ + 2za`.

## Decisions

### D1. The derivation of `K(t)`: Bronstein Thm 3.2.2 on `RatFunc K`

The derivation is `Δ = κ_D + w·d/dt` on `RatFunc K`:

- `κ_D` is Mathlib's `Differential.mapCoeffs`, extended from `K[X]` to
  `RatFunc K` by the quotient rule. This is Phase 1's `ratDerivAux`
  argument with `derivative` replaced by an arbitrary
  `Derivation ℤ K[X] K[X]` (Bronstein Thm 3.2.1).
- `d/dt` is Phase 1's `ratDerivation`, unchanged.
- `w ∈ RatFunc K`. Monomials use `w = η(t)` with `η ∈ K[X]`.

**Phase 1 is a special case, not rewritten.** When `K`'s derivation is zero,
`κ_D = 0`, so `Δ` with `w = 1` *is* `ratDerivation`; this is a consistency
lemma. `instDifferentialRatFunc` and every Phase 1 statement stay as they
are. No existing definition changes meaning.

### D2. A concrete model as a type synonym

```lean
def MonomialExt (K : Type*) [Field K] (_η : K[X]) : Type _ := RatFunc K
noncomputable instance : Field (MonomialExt K η) := inferInstanceAs (Field (RatFunc K))
noncomputable instance : Algebra K (MonomialExt K η) := inferInstanceAs (Algebra K (RatFunc K))
noncomputable instance : Differential (MonomialExt K η) :=
  ⟨monomialDerivation (algebraMap K[X] (RatFunc K) η)⟩
instance : DifferentialAlgebra K (MonomialExt K η)
noncomputable def MonomialExt.t : MonomialExt K η := (RatFunc.X : RatFunc K)
```

- **Why a synonym:** the derivation depends on the value `η`, so it cannot
  be an instance on `RatFunc K`. On `RatFunc K` it would also clash with
  `instDifferentialRatFunc`, and CLAUDE.md warns that instances are global.
  On a new type, instances cannot change the meaning of anything existing.
- **Example:** the Gaussian field `C(x)(t)` with `t′ = −2x·t` is
  `MonomialExt (RatFunc C) (Polynomial.C (−2·x) * X)`, a `RatFunc` over a
  `RatFunc`.
- **Risk:** the `Algebra ℤ` diamond of `notes/mathlib-diamond.md` may
  reappear. The synonym declares only `Field` and `Algebra K`, so it may
  avoid it: the instance above elaborated in a scratch check. Whether
  `Derivation.leibniz` applies is task T2's first check.

### D3. Statements are about an abstract `E`; the model is for existence

As in formal-spec §6, headline statements quantify over any differential
extension `E` of `K` with an element `t` satisfying hypotheses. The model
provides:

1. **non-vacuity:** a concrete `E` satisfying the hypotheses;
2. **a place to prove things:** `RatFunc K` has `num`, `denom`, partial
   fractions and Phase 1's API;
3. **a transfer:** every `E = K(t)` with `t` transcendental and
   `t′ = η(t)` is differentially isomorphic to the model (H1, the uniqueness
   half of Bronstein Thm 3.2.2).

Mathlib's `IsLiouville.equiv` is limited to algebraic extensions, so the
project proves its own transfer of `IsLiouville` along a differential
`K`-algebra isomorphism. The proof is short (rewrite through `e.symm`).

### D4. Predicates on elements of `E` (lemma-map MON-3, MON-4, MON-8)

Constants are stated *inside `E`* (`NoNewConstants`). This needs no
`Differential` instance on the intermediate field `K⟮t⟯`. Primitive and
hyperexponential monomials in general (MON-1, MON-2) are not needed for the
exit and are deferred.

### D5. One transcendental step at a time, on the model

`IsLiouville K E` holds for a regular logarithmic or exponential monomial
`t` generating `E` (H3). It is proved on the model by Rosenlicht's
partial-fraction argument (pp.969–970). That argument uses:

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
follows Rosenlicht's induction (p.968): rebase at `F₁ = F(t₁)`, apply the
inductive hypothesis to `L` over `F₁`, then combine with
`IsLiouville.trans`. The step `F → F₁` uses one of:

- `isLiouville_of_finiteDimensional`, if `t₁` is algebraic;
- H3, if `t₁` is a transcendental logarithm or exponential. Such a `t₁` is
  regular automatically: `ContainConstants F L` gives no new constants in
  `F₁`;
- a trivial step, if `t₁ ∈ F`.

This needs a `Differential` structure on `F₁ = F⟮t₁⟯ ⊆ L`, which is closed
under `D` (formal-spec §3.1). It is a **`def`** (restriction of `L`'s
derivation), used through `letI`, **not an instance**. Mathlib already has
an instance on finite-dimensional intermediate fields, and two instances
would make different elaborations disagree. When both apply, a lemma shows
they are equal; Mathlib's uniqueness result makes this short.

A bundled `DifferentialTower` type was considered and rejected. It
duplicates Mathlib's intermediate fields, and the induction only ever needs
the first step.

### D7. The Gaussian through Rosenlicht's §6 criterion

H5 is the general criterion: for a regular exponential `t = e^g` over `F`,
`HasElementaryIntegral E (f·t) ↔ ∃ a ∈ F, f = a′ + a·g′` (Rosenlicht p.971,
whose argument uses only partial fractions in `F[t]` and the §4 Lemma). The
Gaussian (H6) is then:

1. **Regularity:** `−2x` is not the logarithmic derivative of a
   `C(x)`-radical, because `n·(−2x) = v′/v` with `v′/v` a proper fraction
   (MON-8). Then H2b applies.
2. **Unsolvability:** `a′ − 2x·a = 1` has no solution in `C(x)`. By the
   Phase 1 pole lemma, `a` is a polynomial; then the degrees disagree
   (Rosenlicht p.971, Conrad Ex. 4.6).

**Question for the reviewer:** this proof does not use `[IsAlgClosed C]`,
which formal-spec §6.1 puts in the statement. ADR 0002 wants headline
theorems over algebraically closed `C`, so it is kept below. Dropping it
gives a strictly stronger theorem, the same kind of fix as review finding
L5. I recommend dropping it.

## Definitions needing sign-off

All of these would live in `Risch/DifferentialAlgebra/` or be
`Differential` instances, so CLAUDE.md requires approval. Each comes with
the sanity tests listed, including negative controls.

| # | Definition | Sanity tests (in `Test/`) |
|---|---|---|
| S1 | `coeffDerivation` (κ_D on `RatFunc K`), `monomialDerivation w` | `monomialDerivation w X = w`; `c′` agrees with `K` for `c ∈ K`; for zero `D` on `K` and `w = 1`, equals `ratDerivation` (consistency); negative: `w = 0` and zero `D` gives the zero derivation, while `w = 1` does not |
| S2 | `MonomialExt K η` and its `Field`, `Algebra K`, `Differential`, `DifferentialAlgebra K` instances; `MonomialExt.t` | `t′ = η(t)`; for the Gaussian model, `t′ = −2x·t` and `x′ = 1`; `t` is not a constant (`t′ ≠ 0` for `η ≠ 0`); `(t²)′ = 2t·t′` through `Derivation.leibniz` (diamond check) |
| S3 | `IsMonomial`, `IsLogarithmic`, `IsExponential` (Bronstein Defs. 3.4.1 and 5.1.3) | model with `η = 1/x` over `C(x)` is logarithmic (`b = x`); model with `η = t` is exponential (`b = x`); negative: `η = t` is not logarithmic |
| S4 | `NoNewConstants`, `IsRegular`, `IsElementaryMonomial` (Def. 5.1.3, MON-4) | Gaussian model is regular (after T6); negative: `η = 0` (`t′ = 0`) is **not** regular, since `t` is a new constant |
| S5 | `IsLogDerivRadical` (Def. 3.4.3, MON-8) | `2/x` is one (`v = x²`, `n = 1`); `1/(2x)` is one (`n = 2`, `v = x`); negative: `−2x` is not |
| S6 | `restrictDifferential` on a `D`-stable intermediate field (a `def`) | agrees with `L` on elements; equals Mathlib's instance on a finite-dimensional field; negative: on `C(x)⟮t⟯` inside the Gaussian model it is not the zero derivation (`t′ ≠ 0`) |
| S7 | `IsElementaryOver`, `ElementaryTower`, `HasElementaryIntegral` (formal-spec §3.1–§3.2, unchanged) | the empty tower; `f = v′` gives `HasElementaryIntegral` with `L = F`; `1/x` over `C(x)` with `L` = model with `t′ = 1/x` (a log step) |

## Headline statements (sign-off)

These elaborate against the pinned Mathlib with `sorry` proofs, checked in a
scratch file on 2026-10-30 that is not in the repository. `E` is a
differential field with `[Algebra K E] [DifferentialAlgebra K E]`.

```lean
/-- H1 (uniqueness half of Bronstein Thm 3.2.2, p.81). -/
theorem exists_monomialExt_equiv (t : E) (htr : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) (ht : t′ = aeval t η) :
    ∃ e : MonomialExt K η ≃ₐ[K] E, e MonomialExt.t = t ∧ ∀ x, e x′ = (e x)′

/-- H2a (Bronstein Thm 5.1.1, p.130, forward direction). -/
theorem noNewConstants_of_logarithm [CharZero K] (t : E) (b : K) (hb : b ≠ 0)
    (ht : t′ = algebraMap K E (Differential.logDeriv b)) (htr : Transcendental K t)
    (h : ∀ v : K, v′ ≠ Differential.logDeriv b) : NoNewConstants K t

/-- H2b (Bronstein Thm 5.1.2, p.130, forward direction). -/
theorem noNewConstants_of_exponential [CharZero K] (t : E) (b : K)
    (ht : t′ = algebraMap K E b′ * t) (htr : Transcendental K t)
    (h : ¬ IsLogDerivRadical b′) : NoNewConstants K t

/-- H3 (Rosenlicht 1972 §5, pp.969–970; Bronstein Thm 5.5.1, pp.142–143). -/
theorem isLiouville_of_isElementaryMonomial [CharZero K] (t : E)
    (ht : IsElementaryMonomial K t) (hgen : IntermediateField.adjoin K {t} = ⊤) :
    IsLiouville K E

/-- H4 Liouville (Rosenlicht 1972 §5, p.968; Bronstein Thm 5.5.1, p.142). -/
theorem liouville {F : Type u} [Field F] [CharZero F] [Differential F] {f : F}
    (h : HasElementaryIntegral F f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- H5 (Rosenlicht 1972 §6, p.971). -/
theorem hasElementaryIntegral_mul_exp_iff {F E : Type u} [Field F] [CharZero F]
    [Differential F] [Field E] [Differential E] [Algebra F E] [DifferentialAlgebra F E]
    (t : E) (g f : F) (ht : t′ = algebraMap F E g′ * t) (hmono : IsElementaryMonomial F t)
    (hgen : IntermediateField.adjoin F {t} = ⊤) :
    HasElementaryIntegral E (algebraMap F E f * t) ↔ ∃ a : F, f = a′ + a * g′

/-- H6 = formal-spec §6.1 verbatim (see D7 on `[IsAlgClosed C]`). -/
theorem gaussian_not_elementary (C : Type u) [Field C] [CharZero C] [IsAlgClosed C]
    [Differential C] [Fact (∀ c : C, c′ = 0)]
    {E : Type u} [Field E] [Differential E] [Algebra (RatFunc C) E]
    [DifferentialAlgebra (RatFunc C) E] (t : E)
    (ht : Transcendental (RatFunc C) t)
    (hgen : IntermediateField.adjoin (RatFunc C) {t} = ⊤)
    (hdt : t′ = algebraMap (RatFunc C) E (-2 * RatFunc.X) * t) :
    ¬ HasElementaryIntegral E t

/-- H6′, non-vacuity: H6 applied to the model. -/
theorem gaussian_not_elementary_model (C : Type u) [Field C] [CharZero C] [IsAlgClosed C]
    [Differential C] [Fact (∀ c : C, c′ = 0)] :
    ¬ HasElementaryIntegral (MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))
      (MonomialExt.t : MonomialExt (RatFunc C) (Polynomial.C (-2 * RatFunc.X) * X))
```

The predicates used above (S3–S5):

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
```

Names follow the planned IDs in `notes/lemma-map.md`: MON-3
`IsLogarithmic`/`IsExponential`, MON-4 `IsRegular`, MON-8
`IsLogDerivRadical`. The converse directions of Thms 5.1.1–5.1.2 (MON-6,
MON-7 as iff) and the converse of Liouville (LIO-4) are lemma targets, not
exit requirements.

## Ordered tasks

Size is the expected Lean size, library plus tests. "Weeks" means focused
person-weeks, as in ADR 0003. Each task ends with `lake build` green, the
axiom audit and the import check passing, sanity tests with negative
controls, and lemma-map rows.

| # | Task | Exit criterion | Size | Weeks |
|---|---|---|---|---|
| T0 | Sign-off on S1–S7 and H1–H6 (this ADR); import `Mathlib.FieldTheory.Differential.Liouville` | approved; `#check IsLiouville` from `Risch` | — | — |
| T1 | `coeffDerivation`, `monomialDerivation` (D1); consistency with `ratDerivation` | S1 tests | ~250 | 1–2 |
| T2 | `MonomialExt` and its instances, `t′ = η(t)`, `Transcendental`, `adjoin = ⊤` (D2); diamond check first | S2 tests | ~250 | 1–2 |
| T3 | H1: every `K(t)` is the model; `IsLiouville` transfer along differential isomorphisms | H1 proved | ~300 | 1–2 |
| T4 | Predicates S3–S5 | S3–S5 tests (except those needing T6) | ~150 | 0.5–1 |
| T5 | Monomial toolkit: Rosenlicht §4 Lemma; `p ∤ p′` for normal irreducible `p`; pole order `r → r + 1` (generalizing Phase 1's lemma); partial-fraction uniqueness in `K(t)` | lemmas proved | ~600 | 3–4 |
| T6 | H2a, H2b (no new constants) | H2a, H2b proved; S4 Gaussian test | ~400 | 2–3 |
| T7 | H3, logarithmic case | proved | ~500 | 3–4 |
| T8 | H3, exponential case (reuses T7) | H3 proved | ~400 | 2–3 |
| T9 | `restrictDifferential` (S6), tower fields closed under `D`, agreement with Mathlib's finite-dimensional instance | S6 tests | ~400 | 2–4 |
| T10 | S7 definitions; H4 by induction (D6) | H4 proved | ~500 | 3–4 |
| T11 | H5 (Rosenlicht §6) | H5 proved | ~400 | 2–3 |
| T12 | H6 and H6′: regularity of `exp(−x²)`, `a′ − 2x·a = 1` unsolvable | H6, H6′ proved | ~300 | 2 |
| T13 | *Optional, not an exit requirement:* `exp(x)/x`, `sin x / x` (formal-spec §6.2–6.3) via H5; the Liouville converse (LIO-4); task 12 (rational Liouville lemma, Thm 2.4.1(i)/(iii)) | as stated | ~600 | 3–5 |

**Phase 2 exit:** T0–T12 done. That means `liouville` (H4) and
`gaussian_not_elementary` (H6), with the non-vacuity corollary H6′, have no
`sorry` and depend only on the three allowed axioms. The `PLAN.md` exit
also asks for a paper draft, which is not a Lean task and is not estimated
here.

## Estimates

- **Focused person-weeks** (T1–T12): about 22–34 weeks, roughly 4,500
  lines. That fits `PLAN.md`'s 3–6 months only at its upper end.
- **Calibration against Phase 1:** ADR 0003 estimated 18–30 weeks for
  Phase 1. With AI assistance, it took about 20 hours of wall-clock time
  (2026-10-29 04:02 to 2026-10-30 00:08) and about 4,300 lines of library
  code. I do not expect the same ratio here:
  - the mathematics is less standard in Lean form (partial fractions in
    `K(t)` over a non-constant `K`, order arguments);
  - Mathlib support is thinner (no fraction-field derivations; no instance
    for infinite-dimensional intermediate fields);
  - T9 and T10 are instance plumbing, which went slowest in Phase 1 (the
    `Algebra ℤ` diamond).
- **AI-assisted guess:** 2–5× Phase 1's effort per line, so about 1–3 weeks
  of calendar time. Most of the uncertainty is in T5, T7 and T9–T10, plus
  human review at the sign-off points. Treat this as a guess, not a
  commitment.

## Risks

1. **Instance plumbing (T2, T9, T10).** Possible problems:
   - the `Algebra ℤ` diamond on `MonomialExt (RatFunc C) η`;
   - `IsScalarTower` instances between `F`, `F⟮t₁⟯` and `L`;
   - disagreement between our restricted derivation and Mathlib's on
     finite-dimensional fields.

   *Mitigation:* T2 starts with the diamond check; S6 states the agreement
   lemma first. If plumbing dominates, the fallback is to prove H4 only for
   towers whose steps are all transcendental. H5 and H6 quantify over all
   elementary extensions, so they need H4 in full. The fallback would
   restrict `HasElementaryIntegral` to transcendental towers, a statement
   change that needs sign-off.
2. **Universe of `L` in `HasElementaryIntegral`** (formal-spec §3.2 note).
   H4 is unaffected. H5's converse builds `L` inside `E`'s universe, which
   is fine.
3. **T5 scope creep** toward Bronstein's general order theory (Ch. 4). Keep
   to what T7, T8 and T11 use.
4. **Statement of H5:** Rosenlicht proves it for `F = C(z)` with `C`
   algebraically closed; the argument is general, but checking that is part
   of T11. If it is not general, H5 is restated over `C(x)`, and H6 is
   unaffected.

## Consequences

- **formal-spec:** §7 Q3 (tower representation) is closed by D6. §2.1's
  "monomial = primitive or hyperexponential" is replaced by Bronstein's
  Def. 3.4.1 (`IsMonomial`), with logarithms and exponentials as the cases
  used. §6.1 may lose `[IsAlgClosed C]` (D7).
- **lemma map:** gains rows for S1–S7 and H1–H6. MON-1 and MON-2
  (primitive, hyperexponential in general) and TOW-2 are deferred.
- **PLAN.md:** Phase 2's task list is replaced by T0–T13.
- **Phase 1:** no Phase 1 definition or statement changes (D1).
