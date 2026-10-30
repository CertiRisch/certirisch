import Risch.DifferentialAlgebra.Basic
import Risch.Rational.Derivation
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# The derivation of `K(t)` with a prescribed `t′` (ADR 0004, D1)

For a differential field `K` and `w ∈ K(t)`, Bronstein's Thm 3.2.2 (SI-I,
p.81) gives a unique derivation `Δ` of `K(t)` that extends the derivation of
`K` and sends `t` to `w`, namely `Δ = κ_D + w·d/dt`, where `κ_D` derives the
coefficients. This file constructs it on `RatFunc K` by the quotient rule,
as `Risch.ratDerivation` (Phase 1) does for `d/dt`:

* `monomialDerivation w`: the derivation `Δ` with `Δ t = w`;
* `coeffDerivation`: `κ_D`, the case `w = 0`.

On polynomials, `Δ p = κ_D p + w·p′`, where `κ_D` is Mathlib's
`Differential.mapCoeffs`.

Phase 1 is the special case `K` with the zero derivation and `w = 1`
(`monomialDerivation_one`); nothing in Phase 1 changes.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] [Differential K]

/-- `Δ` on polynomials, with values in `K(t)`: `κ_D p + w·p′`. -/
noncomputable def monomialPolyDeriv (w : RatFunc K) (p : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (Differential.mapCoeffs p) +
    w * algebraMap K[X] (RatFunc K) (derivative p)

lemma monomialPolyDeriv_add (w : RatFunc K) (p q : K[X]) :
    monomialPolyDeriv w (p + q) = monomialPolyDeriv w p + monomialPolyDeriv w q := by
  simp only [monomialPolyDeriv, map_add]
  ring

lemma monomialPolyDeriv_mul (w : RatFunc K) (p q : K[X]) :
    monomialPolyDeriv w (p * q) =
      monomialPolyDeriv w p * algebraMap K[X] (RatFunc K) q +
        algebraMap K[X] (RatFunc K) p * monomialPolyDeriv w q := by
  simp only [monomialPolyDeriv, Derivation.leibniz, smul_eq_mul, derivative_mul, map_add,
    map_mul]
  ring

@[simp]
lemma monomialPolyDeriv_zero (w : RatFunc K) : monomialPolyDeriv w 0 = 0 := by
  simp [monomialPolyDeriv]

/-- The quotient-rule formula on a representative `p / q`. It depends only on
`p / q` (`monomialDerivAux_wellDefined`). -/
noncomputable def monomialDerivAux (w : RatFunc K) (p q : K[X]) : RatFunc K :=
  (monomialPolyDeriv w p * algebraMap K[X] (RatFunc K) q -
      algebraMap K[X] (RatFunc K) p * monomialPolyDeriv w q) /
    (algebraMap K[X] (RatFunc K) q) ^ 2

lemma monomialDerivAux_wellDefined (w : RatFunc K) {p q a : K[X]} (hq : q ≠ 0) (ha : a ≠ 0) :
    monomialDerivAux w (a * p) (a * q) = monomialDerivAux w p q := by
  unfold monomialDerivAux
  rw [monomialPolyDeriv_mul, monomialPolyDeriv_mul]
  simp only [map_mul]
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have ha' : algebraMap K[X] (RatFunc K) a ≠ 0 := RatFunc.algebraMap_ne_zero ha
  field_simp
  ring

/-- `Δ` as a function on `K(t)`. -/
noncomputable def monomialDeriv (w : RatFunc K) (f : RatFunc K) : RatFunc K :=
  f.liftOn' (monomialDerivAux w) (monomialDerivAux_wellDefined w)

lemma monomialDeriv_mk (w : RatFunc K) (p q : K[X]) :
    monomialDeriv w (RatFunc.mk p q) = monomialDerivAux w p q := by
  rw [monomialDeriv, RatFunc.mk_eq_div]
  exact RatFunc.liftOn'_div p q (monomialDerivAux w) (by simp [monomialDerivAux])
    (monomialDerivAux_wellDefined w)

lemma monomialDeriv_algebraMap (w : RatFunc K) (p : K[X]) :
    monomialDeriv w (algebraMap K[X] (RatFunc K) p) = monomialPolyDeriv w p := by
  have h : algebraMap K[X] (RatFunc K) p = RatFunc.mk p 1 := by
    rw [RatFunc.mk_eq_div]
    simp
  rw [h, monomialDeriv_mk]
  simp [monomialDerivAux, monomialPolyDeriv]

lemma monomialDeriv_add (w f g : RatFunc K) :
    monomialDeriv w (f + g) = monomialDeriv w f + monomialDeriv w g := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    induction g using RatFunc.induction_on' with
    | _ r s hs =>
      have hpq : RatFunc.mk p q + RatFunc.mk r s = RatFunc.mk (p * s + r * q) (q * s) := by
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div]
        simp only [map_mul, map_add]
        field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      rw [hpq, monomialDeriv_mk, monomialDeriv_mk, monomialDeriv_mk]
      simp only [monomialDerivAux, monomialPolyDeriv_add, monomialPolyDeriv_mul, map_add,
        map_mul]
      field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      ring

lemma monomialDeriv_one (w : RatFunc K) : monomialDeriv w 1 = 0 := by
  rw [← map_one (algebraMap K[X] (RatFunc K)), monomialDeriv_algebraMap]
  simp only [monomialPolyDeriv, Derivation.map_one_eq_zero, derivative_one, map_zero, mul_zero,
    add_zero]

lemma monomialDeriv_zero (w : RatFunc K) : monomialDeriv w 0 = 0 := by
  simpa using monomialDeriv_algebraMap w 0

lemma monomialDeriv_mul (w f g : RatFunc K) :
    monomialDeriv w (f * g) = monomialDeriv w f * g + f * monomialDeriv w g := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    induction g using RatFunc.induction_on' with
    | _ r s hs =>
      have hpq : RatFunc.mk p q * RatFunc.mk r s = RatFunc.mk (p * r) (q * s) := by
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div]
        simp only [map_mul]
        field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      rw [hpq, monomialDeriv_mk, monomialDeriv_mk, monomialDeriv_mk]
      simp only [monomialDerivAux, RatFunc.mk_eq_div, monomialPolyDeriv_mul, map_mul]
      field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      ring

/-- `Δ` as an additive homomorphism. -/
noncomputable def monomialDerivAddHom (w : RatFunc K) : RatFunc K →+ RatFunc K where
  toFun := monomialDeriv w
  map_zero' := monomialDeriv_zero w
  map_add' := monomialDeriv_add w

/-- **The derivation of `K(t)` with `t′ = w`** extending the derivation of `K`
(Bronstein SI-I Thm 3.2.2, p.81): `κ_D + w·d/dt`.

As for `ratDerivation`, the explicit instance arguments pin
`Ring.toIntAlgebra`, the `Algebra ℤ` structure that `Differential` uses. -/
noncomputable def monomialDerivation (w : RatFunc K) :
    @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)) :=
  @Derivation.mk ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K))
      (monomialDerivAddHom w).toIntLinearMap (monomialDeriv_one w) (by
        intro f g
        change monomialDeriv w (f * g) = f • monomialDeriv w g + g • monomialDeriv w f
        rw [monomialDeriv_mul]
        simp only [smul_eq_mul]
        ring)

lemma monomialDerivation_apply (w f : RatFunc K) :
    monomialDerivation w f = monomialDeriv w f := rfl

/-- On polynomials, `Δ p = κ_D p + w·p′`. -/
lemma monomialDerivation_algebraMap_polynomial (w : RatFunc K) (p : K[X]) :
    monomialDerivation w (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Differential.mapCoeffs p) +
        w * algebraMap K[X] (RatFunc K) (derivative p) :=
  monomialDeriv_algebraMap w p

/-- `Δ t = w`. -/
@[simp]
lemma monomialDerivation_X (w : RatFunc K) : monomialDerivation w RatFunc.X = w := by
  rw [← RatFunc.algebraMap_X, monomialDerivation_algebraMap_polynomial]
  simp

/-- `Δ` extends the derivation of `K`. -/
@[simp]
lemma monomialDerivation_algebraMap (w : RatFunc K) (c : K) :
    monomialDerivation w (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c′ := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, monomialDerivation_algebraMap_polynomial]
  simp [RatFunc.algebraMap_C]

/-- **`κ_D`**: the derivation of `K(t)` that derives the coefficients and
kills `t` (Bronstein SI-I, p.81), i.e. `monomialDerivation 0`. -/
noncomputable def coeffDerivation :
    @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)) :=
  monomialDerivation 0

/-- **`Δ = κ_D + w·d/dt`** (Bronstein SI-I Thm 3.2.2, p.81), with `d/dt` the
Phase 1 `ratDerivation`. -/
theorem monomialDerivation_eq_coeffDerivation_add (w f : RatFunc K) :
    monomialDerivation w f = coeffDerivation f + w * ratDerivation f := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    change monomialDeriv w _ = monomialDeriv 0 _ + w * ratDeriv _
    rw [monomialDeriv_mk, monomialDeriv_mk, ratDeriv_mk p q hq]
    simp only [monomialDerivAux, monomialPolyDeriv, ratDerivAux]
    field_simp [RatFunc.algebraMap_ne_zero hq]
    ring

/-- A derivation of `K(t)` that extends `K`'s and sends `t` to `w` is
`κ_D p + w·p′` on polynomials (Mathlib's `Differential.deriv_aeval_eq`). -/
lemma apply_algebraMap_polynomial_of_extends (w : RatFunc K)
    (Δ : @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)))
    (hK : ∀ c : K, Δ (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c′)
    (hX : Δ RatFunc.X = w) (p : K[X]) :
    Δ (algebraMap K[X] (RatFunc K) p) = monomialPolyDeriv w p := by
  let : Differential (RatFunc K) := ⟨Δ⟩
  have : DifferentialAlgebra K (RatFunc K) := ⟨hK⟩
  have ha : ∀ q : K[X], aeval (RatFunc.X : RatFunc K) q = algebraMap K[X] (RatFunc K) q := by
    intro q
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have h := Differential.deriv_aeval_eq (A := K) (RatFunc.X : RatFunc K) p
  rw [ha, ha, ha] at h
  change Δ _ = _ + _ * Δ RatFunc.X at h
  rw [h, hX, monomialPolyDeriv]
  ring

/-- **Uniqueness** (Bronstein SI-I Thm 3.2.2, p.81): a derivation of `K(t)`
that extends the derivation of `K` and sends `t` to `w` is
`monomialDerivation w`. -/
theorem monomialDerivation_unique (w : RatFunc K)
    (Δ : @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)))
    (hK : ∀ c : K, Δ (algebraMap K (RatFunc K) c) = algebraMap K (RatFunc K) c′)
    (hX : Δ RatFunc.X = w) : Δ = monomialDerivation w := by
  ext f
  induction f using RatFunc.induction_on' with
  | _ p q _ =>
    rw [RatFunc.mk_eq_div, Derivation.leibniz_div, Derivation.leibniz_div,
      apply_algebraMap_polynomial_of_extends w Δ hK hX,
      apply_algebraMap_polynomial_of_extends w Δ hK hX,
      monomialDerivation_algebraMap_polynomial, monomialDerivation_algebraMap_polynomial]
    rfl

/-- **Consistency with Phase 1**: over `K` with the zero derivation,
`monomialDerivation 1` is `ratDerivation`, i.e. `d/dt`. -/
theorem monomialDerivation_one [Fact (∀ c : K, c′ = 0)] :
    monomialDerivation (1 : RatFunc K) = ratDerivation := by
  refine (monomialDerivation_unique 1 ratDerivation (fun c => ?_) ?_).symm
  · change ratDeriv _ = _
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratDeriv_algebraMap,
      (Fact.out : ∀ c : K, c′ = 0) c]
    simp
  · change ratDeriv _ = _
    rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]
    simp

end Risch
