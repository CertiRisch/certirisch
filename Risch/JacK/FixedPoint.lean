import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Risch.Lint.DroppedHyp

/-!
# ADR 0027 K2/K3: fixed points of `X`-adic contractions of power series

If `Φ : R⟦X⟧ → R⟦X⟧` improves `X`-adic agreement by one order (`Xⁿ ∣ F − G ⇒ X^{n+1} ∣ Φ F − Φ G`),
it has a fixed point (`exists_fixed`): the coefficientwise limit of `Φⁿ(0)`. This gives the
expansions at Weierstrass discs and at `∞` (`x − r̃ = S(s²)` with `S = w·G(S)`), where Hensel's lemma
does not apply directly (the defining polynomial is not monic).
-/

namespace Risch.JacK

variable {R : Type*} [CommRing R]

open PowerSeries

/-- **Fixed points of `X`-adic contractions.** -/
theorem exists_fixed (Φ : PowerSeries R → PowerSeries R)
    (hΦ : ∀ (n : ℕ) (F G : PowerSeries R), X ^ n ∣ F - G → X ^ (n + 1) ∣ Φ F - Φ G) :
    ∃ Z, Φ Z = Z := by
  set It : ℕ → PowerSeries R := fun n => Φ^[n] 0 with hIt
  -- consecutive iterates agree to order `n`
  have hstep : ∀ n, X ^ n ∣ It (n + 1) - It n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hΦ n _ _ ih
      simpa [hIt, Function.iterate_succ_apply'] using this
  -- iterates agree to order `n` from `n` on
  have hmono : ∀ n k, X ^ n ∣ It (n + k) - It n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : X ^ n ∣ It (n + k + 1) - It (n + k) :=
        (pow_dvd_pow X (by omega)).trans (hstep (n + k))
      have : It (n + (k + 1)) - It n = (It (n + k + 1) - It (n + k)) + (It (n + k) - It n) := by
        rw [← add_assoc]; ring
      rw [this]; exact dvd_add h1 ih
  set Z := mk fun n => coeff n (It (n + 1)) with hZ
  -- `Z` agrees with `It (n + 1)` to order `n + 1`
  have hZn : ∀ n, X ^ (n + 1) ∣ Z - It (n + 1) := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hZ, coeff_mk, sub_eq_zero]
    have h := hmono (m + 1) (n - m)
    rw [show m + 1 + (n - m) = n + 1 by omega, X_pow_dvd_iff] at h
    have := h m (by omega)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  refine ⟨Z, ?_⟩
  ext n
  have h1 := hΦ (n + 1) _ _ (hZn n)
  -- `Φ (It (n + 1)) = It (n + 2)`
  have h2 : Φ (It (n + 1)) = It (n + 2) := by
    simp [hIt, Function.iterate_succ_apply']
  rw [h2, X_pow_dvd_iff] at h1
  have := h1 n (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this, hZ, coeff_mk]
  have h3 := hmono (n + 1) 1
  rw [X_pow_dvd_iff] at h3
  have := h3 n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

end Risch.JacK

/-! ## The Weierstrass-disc expansion -/

namespace Risch.JacK

open PowerSeries

variable {R : Type*} [CommRing R]

lemma X_pow_dvd_aeval_sub {n : ℕ} {F G : PowerSeries R} (h : X ^ n ∣ F - G)
    (q : Polynomial (PowerSeries R)) : X ^ n ∣ q.eval F - q.eval G :=
  h.trans (Polynomial.sub_dvd_eval_sub F G q)

/-- **The expansion at a Weierstrass centre**: if `f(r) = 0` and `f′(r)` is a unit, there is
`S ∈ R⟦w⟧` with `S = w·U` and `f(r + S) = w` (so `s = y`, `s² = f(x)`, gives `x = r + S(s²)`). -/
theorem exists_wexp {f : Polynomial R} {r : R} (hr : f.eval r = 0)
    (hu : IsUnit (f.derivative.eval r)) :
    ∃ U : PowerSeries R, constantCoeff U * f.derivative.eval r = 1 ∧
      (f.map (C : R →+* PowerSeries R)).eval (C r + X * U) = X := by
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  -- `f(r + T) = f′(r) T + T² q(T)`
  set tf := (Polynomial.taylor r f).map (C : R →+* PowerSeries R) with htf
  set q := (tf.divX).divX
  have htay : ∀ T : PowerSeries R, (f.map C).eval (C r + T) =
      C (f.derivative.eval r) * T + T ^ 2 * q.eval T := by
    intro T
    have h1 : (f.map C).eval (C r + T) = tf.eval T := by
      rw [htf, Polynomial.eval_map, Polynomial.eval_map, Polynomial.taylor_apply,
        Polynomial.eval₂_comp]
      simp [add_comm]
    rw [h1]
    have h2 : tf = Polynomial.C (tf.coeff 0) + Polynomial.X * (Polynomial.C (tf.divX.coeff 0) +
        Polynomial.X * q) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add tf, ← Polynomial.divX_mul_X_add tf.divX]
      ring
    have h0 : tf.coeff 0 = 0 := by
      rw [htf, Polynomial.coeff_map, Polynomial.taylor_coeff_zero, hr, map_zero]
    have h1' : tf.divX.coeff 0 = C (f.derivative.eval r) := by
      rw [Polynomial.coeff_divX, htf, Polynomial.coeff_map, Polynomial.taylor_coeff_one]
    rw [h2, h0, h1']
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      map_zero, zero_add]
    ring
  -- the contraction `U ↦ c·(1 − w·U²·q(w·U))`
  set Φ : PowerSeries R → PowerSeries R := fun U => C c * (1 - X * (U ^ 2 * q.eval (X * U)))
  have hΦ : ∀ (n : ℕ) (F G : PowerSeries R), X ^ n ∣ F - G → X ^ (n + 1) ∣ Φ F - Φ G := by
    intro n F G h
    have hXFG : X ^ n ∣ X * F - X * G := by rw [← mul_sub]; exact h.mul_left _
    have hq := X_pow_dvd_aeval_sub hXFG q
    have hsq : X ^ n ∣ F ^ 2 - G ^ 2 := by
      rw [sq_sub_sq]; exact dvd_mul_of_dvd_right h _
    have : Φ F - Φ G = C c * X * -(F ^ 2 * q.eval (X * F) - G ^ 2 * q.eval (X * G)) := by
      simp only [Φ]; ring
    rw [this, pow_succ, mul_comm (X ^ n) X]
    refine mul_dvd_mul (dvd_mul_left X _) (dvd_neg.2 ?_)
    have : F ^ 2 * q.eval (X * F) - G ^ 2 * q.eval (X * G) =
        (F ^ 2 - G ^ 2) * q.eval (X * F) + G ^ 2 * (q.eval (X * F) - q.eval (X * G)) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hsq _) (dvd_mul_of_dvd_right hq _)
  obtain ⟨U, hU⟩ := exists_fixed Φ hΦ
  refine ⟨U, ?_, ?_⟩
  · have := congrArg constantCoeff hU
    simp only [Φ, map_mul, map_sub, map_one, constantCoeff_C, constantCoeff_X, zero_mul,
      sub_zero, mul_one] at this
    rw [← this, hc]
  · rw [htay]
    -- `f′(r)·w·U + w²U²q(wU) = w` from `U = c(1 − wU²q(wU))`
    have hfix : C (f.derivative.eval r) * U = 1 - X * (U ^ 2 * q.eval (X * U)) := by
      conv_lhs => rw [← hU]
      simp only [Φ]
      rw [← mul_assoc, ← map_mul, mul_comm (f.derivative.eval r), hc, map_one, one_mul]
    linear_combination X * hfix
