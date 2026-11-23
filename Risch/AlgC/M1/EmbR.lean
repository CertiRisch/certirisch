import Risch.AlgC.M1.PlaceOfVal
import Risch.GCInt.Real

/-!
# ADR 0054 stage M1e: **M1-D21**, the embedding `embR R : FF C → L` of a realization

`x ↦ R.x`, `y ↦ R.y` (`embR_x`, `embR_y`; amendment C's review L-1, pinned in the statement check).
As GCInt's `GReal.toFF` (ADR 0032 GI1), for an `AlgReal`: `x` is transcendental over `ℚ` (a root of
its minimal polynomial `q` would give `q′(x)·x′ = 0` with `x′ = 1`, against separability), so
`x ↦ R.x` lifts to `ℚ(x)` (`RatFunc.liftRingHom`), and `f(R.x, R.y) = 0` lifts it to
`FF C = ℚ(x)[Y]/(f)` (`AdjoinRoot.lift`).
-/

universe u

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.GCInt
open scoped Differential

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]

lemma algReal_deriv_aeval_x (R : AlgReal inp Ck L) (p : ℚ[X]) :
    (aeval R.x p)′ = aeval R.x (derivative p) := by
  rw [← DQ_apply, Derivation.map_aeval, DQ_apply, R.x_deriv, smul_eq_mul, mul_one]

lemma algReal_aeval_x_ne_zero (R : AlgReal inp Ck L) {p : ℚ[X]} (hp : p ≠ 0) : aeval R.x p ≠ 0 := by
  intro h0
  have hint : IsIntegral ℚ R.x := (show IsAlgebraic ℚ R.x from ⟨p, hp, h0⟩).isIntegral
  have hsep := (minpoly.irreducible hint).separable
  have hq := minpoly.aeval ℚ R.x
  have h1 := congrArg (fun z : L => z′) hq
  simp only [algReal_deriv_aeval_x, Derivation.map_zero] at h1
  exact hsep.aeval_derivative_ne_zero hq h1

/-- `ℚ(x) → L`, `x ↦ R.x`. -/
noncomputable def algΦ₀ (R : AlgReal inp Ck L) : RatFunc ℚ →+* L :=
  RatFunc.liftRingHom (aeval R.x).toRingHom fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (algReal_aeval_x_ne_zero R (nonZeroDivisors.ne_zero hp))

lemma algΦ₀_algebraMap (R : AlgReal inp Ck L) (p : ℚ[X]) :
    algΦ₀ R (algebraMap ℚ[X] (RatFunc ℚ) p) = aeval R.x p := by
  have := RatFunc.liftRingHom_apply_div (aeval R.x).toRingHom (fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (algReal_aeval_x_ne_zero R (nonZeroDivisors.ne_zero hp))) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma algΦ₀_comp (R : AlgReal inp Ck L) :
    (algΦ₀ R).comp (algebraMap ℚ[X] (RatFunc ℚ)) = Polynomial.eval₂RingHom (algebraMap ℚ L) R.x :=
  RingHom.ext fun p => (algΦ₀_algebraMap R p).trans (aeval_def _ _)

lemma algΦ₀_eval₂_toPolyK (R : AlgReal inp Ck L) : (inp.C.toPolyK).eval₂ (algΦ₀ R) R.y = 0 := by
  rw [Curve.toPolyK, eval₂_map, algΦ₀_comp]; exact R.curve

/-- **M1-D21. The embedding** `embR R : FF C → L` of a realization (`x ↦ R.x`, `y ↦ R.y`). -/
noncomputable def embR [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) : FF inp.C →+* L :=
  AdjoinRoot.lift (algΦ₀ R) R.y (algΦ₀_eval₂_toPolyK R)

variable [Fact (Irreducible inp.C.toPolyK)]

/-- `embR R x = R.x` (amendment C's review L-1). -/
theorem embR_x (R : AlgReal inp Ck L) : embR R (xF inp.C) = R.x := by
  rw [embR, xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  rw [show (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X from RatFunc.algebraMap_X.symm,
    algΦ₀_algebraMap, aeval_X]

/-- `embR R y = R.y` (amendment C's review L-1). -/
theorem embR_y (R : AlgReal inp Ck L) : embR R (yF inp.C) = R.y := by
  rw [embR, yF, AdjoinRoot.lift_root]

end Risch.AlgC.M1
