import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.DifferentialRing
import Risch.Lint.DroppedHyp

/-!
# The standard derivation on `K(X)`

Mathlib has derivations on polynomial rings but not on fraction fields.  This
file constructs the derivation `d/dX` on `RatFunc K` by the quotient rule and
proves that it is a derivation.

The construction is the first missing ingredient for the rational integrator:
it lets us state `F′ = f` for `F, f : K(X)`.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K]

/-- The quotient-rule formula on a representative `p / q`:
`(p' q - p q') / q²`.  This is a function of `p / q` alone; see
`ratDerivAux_wellDefined`. -/
noncomputable def ratDerivAux (p q : K[X]) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative p) * algebraMap K[X] (RatFunc K) q -
      algebraMap K[X] (RatFunc K) p * algebraMap K[X] (RatFunc K) (derivative q)) /
    (algebraMap K[X] (RatFunc K) q) ^ 2

lemma ratDerivAux_wellDefined {p q a : K[X]} (hq : q ≠ 0) (ha : a ≠ 0) :
    ratDerivAux (a * p) (a * q) = ratDerivAux p q := by
  unfold ratDerivAux
  rw [derivative_mul, derivative_mul]
  simp only [map_add, map_mul]
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have ha' : algebraMap K[X] (RatFunc K) a ≠ 0 := RatFunc.algebraMap_ne_zero ha
  field_simp
  ring

/-- The standard derivation on `K(X)`, characterised by `X′ = 1` and
`c′ = 0` for `c : K`. -/
noncomputable def ratDeriv (f : RatFunc K) : RatFunc K :=
  f.liftOn' ratDerivAux ratDerivAux_wellDefined

lemma ratDeriv_mk (p q : K[X]) (_hq : q ≠ 0) :
    ratDeriv (RatFunc.mk p q) = ratDerivAux p q := by
  rw [ratDeriv, RatFunc.mk_eq_div]
  exact RatFunc.liftOn'_div p q ratDerivAux (by simp [ratDerivAux]) ratDerivAux_wellDefined

lemma ratDeriv_add (f g : RatFunc K) :
    ratDeriv (f + g) = ratDeriv f + ratDeriv g := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    induction g using RatFunc.induction_on' with
    | _ r s hs =>
      have hpq : RatFunc.mk p q + RatFunc.mk r s = RatFunc.mk (p * s + r * q) (q * s) := by
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div]
        simp only [map_mul, map_add]
        field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      rw [hpq, ratDeriv_mk _ _ (mul_ne_zero hq hs), ratDeriv_mk p q hq,
        ratDeriv_mk r s hs]
      simp only [ratDerivAux, derivative_mul, map_add, map_mul]
      field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      ring

lemma ratDeriv_zero : ratDeriv (0 : RatFunc K) = 0 := by
  have h : (0 : RatFunc K) = RatFunc.mk 0 1 := by
    rw [RatFunc.mk_eq_div]
    simp
  rw [h, ratDeriv_mk 0 1 one_ne_zero]
  simp [ratDerivAux]

lemma ratDeriv_one : ratDeriv (1 : RatFunc K) = 0 := by
  have h : (1 : RatFunc K) = RatFunc.mk 1 1 := by
    rw [RatFunc.mk_eq_div]
    simp
  rw [h, ratDeriv_mk 1 1 one_ne_zero]
  simp [ratDerivAux]

lemma ratDeriv_mul (f g : RatFunc K) :
    ratDeriv (f * g) = ratDeriv f * g + f * ratDeriv g := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    induction g using RatFunc.induction_on' with
    | _ r s hs =>
      have hpq : RatFunc.mk p q * RatFunc.mk r s = RatFunc.mk (p * r) (q * s) := by
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div]
        simp only [map_mul]
        field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      rw [hpq, ratDeriv_mk _ _ (mul_ne_zero hq hs), ratDeriv_mk p q hq,
        ratDeriv_mk r s hs]
      simp only [ratDerivAux, RatFunc.mk_eq_div, derivative_mul, map_add, map_mul]
      field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hs]
      ring

/-- The derivation on `K(X)` packaged as an additive homomorphism. -/
noncomputable def ratDerivAddHom : RatFunc K →+ RatFunc K where
  toFun := ratDeriv
  map_zero' := ratDeriv_zero
  map_add' := ratDeriv_add

/-- `Ring.toIntAlgebra` as the preferred `Algebra ℤ` instance on `K(X)`.

`RatFunc K` carries two `Algebra ℤ` structures: `RatFunc.instAlgebraOfPolynomial
K ℤ`, which instance search finds, and `Ring.toIntAlgebra`, which `Differential`
uses.  They are equal (`int_algebra_subsingleton`) but not definitionally
equal, even with `with_unfolding_all`, so without this instance generic lemmas
such as `Derivation.leibniz` do not apply to `Differential (RatFunc K)`.
Minimal example and errors: `notes/mathlib-diamond.md`. -/
noncomputable scoped instance (priority := high) ratFuncIntAlgebra :
    Algebra ℤ (RatFunc K) :=
  Ring.toIntAlgebra _

/-- The standard derivation `d/dX` on the rational function field.

The explicit instance arguments pin `Ring.toIntAlgebra`, the `Algebra ℤ`
structure that `Differential` uses; see `ratFuncIntAlgebra`. -/
noncomputable def ratDerivation :
    @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)) :=
  @Derivation.mk ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K))
      ratDerivAddHom.toIntLinearMap ratDeriv_one (by
        intro f g
        change ratDeriv (f * g) = f • ratDeriv g + g • ratDeriv f
        rw [ratDeriv_mul]
        simp only [smul_eq_mul]
        ring)

/-- `K(X)` with `d/dX` is a differential field with `X′ = 1` and `c′ = 0` for
`c : K`.

Scoped (`open scoped Risch`), not global, and only for `K` with the trivial
derivation (the `Fact` argument): over a differential field `K`, the
derivation of `K(t)` must extend the one on `K`, which `ratDerivation` does
not. -/
noncomputable scoped instance instDifferentialRatFunc [Differential K]
    [Fact (∀ c : K, c′ = 0)] : Differential (RatFunc K) :=
  ⟨ratDerivation⟩

/-- `ℚ` with the zero derivation, the only derivation it has
(`rat_deriv_eq_zero`). Scoped (`open scoped Risch`), with
`instFactRatDerivZero`, so that statements about `ℚ(x)` need no
`[Differential ℚ] [Fact …]` arguments. -/
noncomputable scoped instance instDifferentialRat : Differential ℚ := ⟨0⟩

/-- Every derivation of `ℚ` is zero: `d·c = n` with `n, d ∈ ℤ`, so `d·c′ = n′ = 0`. -/
theorem rat_deriv_eq_zero [Differential ℚ] (c : ℚ) : c′ = 0 := by
  have hd : ((c.den : ℚ) * c)′ = 0 := by
    rw [Rat.den_mul_eq_num]; exact Derivation.map_intCast _ _
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by exact_mod_cast c.den_nz)

/-- The `Fact` that `instDifferentialRatFunc` needs, for any `Differential ℚ`. -/
scoped instance instFactRatDerivZero [Differential ℚ] : Fact (∀ c : ℚ, c′ = 0) :=
  ⟨rat_deriv_eq_zero⟩

lemma ratDeriv_algebraMap (p : K[X]) :
    ratDeriv (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (derivative p) := by
  have h : algebraMap K[X] (RatFunc K) p = RatFunc.mk p 1 := by
    rw [RatFunc.mk_eq_div]
    simp
  rw [h, ratDeriv_mk p 1 one_ne_zero]
  simp [ratDerivAux]

section Instance

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `X′ = 1` in `K(X)`. -/
@[simp]
lemma deriv_X : (RatFunc.X : RatFunc K)′ = 1 := by
  change ratDeriv RatFunc.X = 1
  rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap]
  simp

/-- `c′ = 0` in `K(X)` for every `c : K`. -/
@[simp]
lemma deriv_C (c : K) : (RatFunc.C c : RatFunc K)′ = 0 := by
  change ratDeriv (RatFunc.C c) = 0
  rw [← RatFunc.algebraMap_C, ratDeriv_algebraMap]
  simp

/-- For `K` with the trivial derivation, `d/dX` on `K(X)` extends it. -/
theorem differentialAlgebra_ratFunc : DifferentialAlgebra K (RatFunc K) where
  deriv_algebraMap a := by
    rw [RatFunc.algebraMap_eq_C, deriv_C, (Fact.out : ∀ c : K, c′ = 0) a, map_zero]

end Instance

end Risch
