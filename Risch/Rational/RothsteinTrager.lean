import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import CompPoly.Univariate.Lagrange
import Risch.Rational.Resultant

/-!
# The Rothstein–Trager resultant by interpolation (task 8)

For `A/D` with `D` squarefree and `deg A < deg D`, the residues are the roots
of `R(z) = res_x(D, A − z·D′)` (Bronstein, *Symbolic Integration I*, 2nd ed.,
Thm 2.4.1, p.47; ADR 0003 §3). `rtResultant A D` computes `R` without
bivariate arithmetic: it evaluates `res(D, A − j·D′)` at `j = 0, …, 2d − 1`
(`d = deg D`) with the executable resultant and interpolates.

`toPoly_rtResultant`: the result is Mathlib's
`Polynomial.resultant (D.map C) (A.map C − C X · D′.map C) d (d − 1)`, the
resultant in `x` over `K[z]` at sizes `(d, d − 1)`. The proof: evaluation
commutes with the resultant (`resultant_map_map`); the Sylvester matrix is
`z • M₁ + M₀`, so `deg_z R ≤ 2d − 1` (`natDegree_det_X_add_C_le`); and an
interpolant through `2d` distinct points is unique
(`Lagrange.eq_interpolate_of_eval_eq`).
-/

namespace Risch

open Polynomial

variable {K : Type*} [Field K]

/-- `R(z) = res_x(D, A − z·D′)` in `K[z]`, at sizes `(deg D, deg D − 1)`. The
inner `Polynomial K` is `K[z]`; `C X` is `z` as a constant in `x`. -/
noncomputable def rtResultantMath (A D : K[X]) : K[X] :=
  resultant (D.map C) (A.map C - C X * (derivative D).map C) D.natDegree (D.natDegree - 1)

/-- Evaluating `R` at `z₀` gives `res(D, A − z₀·D′)`. -/
lemma eval_rtResultantMath (A D : K[X]) (z₀ : K) :
    (rtResultantMath A D).eval z₀ =
      resultant D (A - C z₀ * derivative D) D.natDegree (D.natDegree - 1) := by
  have hid : (evalRingHom z₀).comp (C : K →+* K[X]) = RingHom.id K := by
    ext; simp
  rw [rtResultantMath, ← coe_evalRingHom, ← resultant_map_map, Polynomial.map_map, hid,
    Polynomial.map_id, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, hid,
    Polynomial.map_id, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_C,
    coe_evalRingHom, eval_X]

/-- The Sylvester matrix of `(D, A − z·D′)` is affine in `z`. -/
lemma sylvester_rt (A D : K[X]) (m n : ℕ) :
    sylvester (D.map C) (A.map C - C X * (derivative D).map C) m n =
      (X : K[X]) • (sylvester 0 (-derivative D) m n).map C + (sylvester D A m n).map C := by
  ext i j
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp [coeff_map, coeff_C_mul, sub_eq_neg_add]
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp [coeff_map]

/-- `deg_z R ≤ 2d − 1`. -/
lemma natDegree_rtResultantMath_le (A D : K[X]) :
    (rtResultantMath A D).natDegree ≤ D.natDegree + (D.natDegree - 1) := by
  rw [rtResultantMath, resultant, sylvester_rt]
  simpa using natDegree_det_X_add_C_le (sylvester 0 (-derivative D) _ _) (sylvester D A _ _)

/-- `R(0) = res(D, A) ≠ 0` when `gcd(A, D) = 1`, so `0` is never a residue and
never a root candidate. -/
lemma rtResultantMath_eval_zero_ne_zero {A D : K[X]} (hD : D ≠ 0)
    (hA : A.natDegree ≤ D.natDegree - 1) (hcop : IsCoprime A D) :
    (rtResultantMath A D).eval 0 ≠ 0 := by
  rw [eval_rtResultantMath, map_zero, zero_mul, sub_zero]
  have hk : D.natDegree - 1 = A.natDegree + (D.natDegree - 1 - A.natDegree) := by omega
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl]
  refine mul_ne_zero (pow_ne_zero _ ?_) (resultant_ne_zero D A hcop.symm)
  rw [← leadingCoeff]
  exact leadingCoeff_ne_zero.mpr hD

/-- `R ≠ 0` when `D ≠ 0`, `deg A < deg D` and `gcd(A, D) = 1`: by `R(0) ≠ 0`.
Squarefreeness of `D` is not needed. -/
lemma rtResultantMath_ne_zero {A D : K[X]} (hD : D ≠ 0) (hA : A.degree < D.degree)
    (hcop : IsCoprime A D) : rtResultantMath A D ≠ 0 := by
  have hA' : A.natDegree ≤ D.natDegree - 1 := by
    rcases eq_or_ne A 0 with rfl | hA0
    · simp
    · have := natDegree_lt_natDegree hA0 hA; omega
  intro h
  exact rtResultantMath_eval_zero_ne_zero hD hA' hcop (by rw [h, eval_zero])

end Risch

namespace Risch.Poly

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- `R(z) = res_x(D, A − z·D′)` by interpolation through `z = 0, …, 2d − 1`. -/
def rtResultant (A D : Poly K) : Poly K :=
  CLagrange.interpolate (Finset.range (2 * D.natDegree)) (fun i : ℕ => (i : K))
    (fun i : ℕ => resultantMN D (A - C (i : K) * derivative D) D.natDegree (D.natDegree - 1))

/-- **`rtResultant` is the Rothstein–Trager resultant**, for `deg A < deg D` in
characteristic 0. -/
theorem toPoly_rtResultant [CharZero K] (A D : Poly K)
    (hA : (toPoly A).natDegree < (toPoly D).natDegree) :
    toPoly (rtResultant A D) = rtResultantMath (toPoly A) (toPoly D) := by
  set d := (toPoly D).natDegree
  have hd : D.natDegree = d := natDegree_toPoly D
  have hvals : ∀ i : ℕ, resultantMN D (A - C (i : K) * derivative D) D.natDegree
      (D.natDegree - 1) = (rtResultantMath (toPoly A) (toPoly D)).eval (i : K) := by
    intro i
    have hdeg : (A - CPolynomial.C (i : K) * derivative D : Poly K).natDegree ≤
        D.natDegree - 1 := by
      rw [natDegree_toPoly (A - CPolynomial.C (i : K) * derivative D), toPoly_sub, toPoly_mul,
        C_toPoly, derivative_toPoly, hd]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_derivative_le _).trans (by omega))
    rw [eval_rtResultantMath, toPoly_resultantMN _ _ le_rfl hdeg, toPoly_sub, toPoly_mul,
      C_toPoly, derivative_toPoly, hd]
  rw [rtResultant, CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun i : ℕ => (i : K)) ↑(Finset.range (2 * D.natDegree)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun i _ => (hvals i).symm
  rw [Finset.card_range]
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  have := natDegree_rtResultantMath_le (toPoly A) (toPoly D)
  exact_mod_cast (show (rtResultantMath (toPoly A) (toPoly D)).natDegree < 2 * D.natDegree by
    omega)

end Risch.Poly
