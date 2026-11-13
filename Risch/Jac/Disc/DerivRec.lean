import Risch.Jac.Disc.Bridge

/-!
# Derivatives along a branch, by a recursion independent of the centre (ADR 0023 J5d)

Over a commutative ring `R`: let `Y ∈ R⟦t⟧` with `Y² = f(x₀ + t)` and `H = A(x₀ + t) + B(x₀ + t)·Y`.
With `D = d/dt`, `W_k = 2ᵏ f(x₀ + t)ᵏ Dᵏ H` is `a_k(x₀ + t) + b_k(x₀ + t)·Y`, where `(a_k, b_k)` are
polynomials given by `dstep` from `(A, B)` and do not depend on `x₀` or `Y`:
`W_{k+1} = 2f·D W_k − 2k f′·W_k`, and `2f·DY = f′·Y`.

So the value of `Dᵏ H` at a point of a disc is computed by the same polynomials at every centre:
this transports derivative values between the p-adic disc series (`evz` at `τ`) and the expansion
at a place over an algebraically closed field (the constant coefficient).
-/

open Polynomial

namespace Risch.Jac.Padic

section Rec

variable {R : Type*} [CommRing R]

/-- One step of the recursion: `(a, b) ↦ (2f·a′ − 2k f′·a, 2f·b′ + f′·b − 2k f′·b)`. -/
noncomputable def dstep (f : R[X]) (k : ℕ) (ab : R[X] × R[X]) : R[X] × R[X] :=
  (C 2 * f * derivative ab.1 - C (2 * k : R) * derivative f * ab.1,
    C 2 * f * derivative ab.2 + derivative f * ab.2 - C (2 * k : R) * derivative f * ab.2)

/-- `(a_k, b_k)`. -/
noncomputable def dpair (f A B : R[X]) : ℕ → R[X] × R[X]
  | 0 => (A, B)
  | k + 1 => dstep f k (dpair f A B k)

/-- The shift `q ↦ q(x₀ + t)` as a power series. -/
noncomputable def sh (x₀ : R) (q : R[X]) : PowerSeries R := ((q.comp (X + C x₀) : R[X]) : PowerSeries R)

local notation "dd" => (PowerSeries.derivative (R := R))

lemma sh_add (x₀ : R) (p q : R[X]) : sh x₀ (p + q) = sh x₀ p + sh x₀ q := by
  simp [sh, add_comp]

lemma sh_sub (x₀ : R) (p q : R[X]) : sh x₀ (p - q) = sh x₀ p - sh x₀ q := by
  simp [sh, sub_comp]

lemma sh_mul (x₀ : R) (p q : R[X]) : sh x₀ (p * q) = sh x₀ p * sh x₀ q := by
  simp [sh, mul_comp]

lemma sh_C (x₀ c : R) : sh x₀ (C c) = PowerSeries.C c := by
  simp [sh]

lemma dd_sh (x₀ : R) (q : R[X]) : dd (sh x₀ q) = sh x₀ (derivative q) := by
  rw [sh, PowerSeries.derivative_coe, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul]; rfl

/-- `2f·DY = f′·Y`. -/
lemma two_f_dY {f : R[X]} {x₀ : R} {Y : PowerSeries R} (hY : Y ^ 2 = sh x₀ f) :
    2 * sh x₀ f * dd Y = sh x₀ (derivative f) * Y := by
  have h1 : 2 * Y * dd Y = dd (sh x₀ f) := by
    rw [← hY, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [dd_sh] at h1
  rw [← hY, ← h1]; ring

lemma C_two : (PowerSeries.C (2 : R)) = 2 := map_ofNat _ 2

lemma C_two_mul_nat (k : ℕ) : PowerSeries.C (2 * k : R) = 2 * (k : PowerSeries R) := by
  rw [map_mul, C_two, map_natCast]

lemma dd_two_mul (W : PowerSeries R) : dd (2 * W) = 2 * dd W := by
  rw [Derivation.leibniz, ← C_two, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]

/-- **The recursion.** `(2f(x₀ + t))ᵏ Dᵏ H = a_k(x₀ + t) + b_k(x₀ + t)·Y`. -/
theorem iterate_formula {f : R[X]} {x₀ : R} {Y : PowerSeries R} (hY : Y ^ 2 = sh x₀ f) (A B : R[X])
    (k : ℕ) :
    (2 * sh x₀ f) ^ k * dd^[k] (sh x₀ A + sh x₀ B * Y) =
      sh x₀ (dpair f A B k).1 + sh x₀ (dpair f A B k).2 * Y := by
  have hdY := two_f_dY hY
  induction k with
  | zero => simp [dpair]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set G := dd^[k] (sh x₀ A + sh x₀ B * Y)
    set U := (2 * sh x₀ f) ^ k
    have hU : 2 * sh x₀ f * dd U = (PowerSeries.C (2 * k : R)) * sh x₀ (derivative f) * U := by
      rcases k with _ | k
      · simp [U]
      · simp only [U]
        rw [Derivation.leibniz_pow, dd_two_mul, dd_sh]
        simp only [nsmul_eq_mul, smul_eq_mul, C_two_mul_nat]
        push_cast; ring
    have key : (2 * sh x₀ f) ^ (k + 1) * dd G =
        2 * sh x₀ f * dd (U * G) - PowerSeries.C (2 * k : R) * sh x₀ (derivative f) * (U * G) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc _ G, mul_comm _ G,
        mul_assoc G, hU]
      simp only [U]; ring
    rw [key, C_two_mul_nat, ih, map_add, Derivation.leibniz, dd_sh, dd_sh]
    simp only [smul_eq_mul, dpair, dstep, sh_add, sh_sub, sh_mul, sh_C, C_two, C_two_mul_nat]
    linear_combination (sh x₀ (dpair f A B k).2) * hdY

end Rec

end Risch.Jac.Padic
