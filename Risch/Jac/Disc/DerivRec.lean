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


section Transport

variable {R S : Type*} [CommRing R] [CommRing S]

lemma dpair_map (ψ : R →+* S) (f A B : R[X]) (k : ℕ) :
    dpair (f.map ψ) (A.map ψ) (B.map ψ) k = ((dpair f A B k).1.map ψ, (dpair f A B k).2.map ψ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dpair, dstep, ih, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      derivative_map, map_ofNat, map_mul, map_natCast]
    simp

lemma constantCoeff_sh (x₀ : S) (q : S[X]) : PowerSeries.constantCoeff (sh x₀ q) = q.eval x₀ := by
  rw [sh, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  simp [eval_comp]

end Transport

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "dd" => (PowerSeries.derivative (R := ℤ_[p]))

lemma evz_sh {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (x₀ : ℤ_[p]) (q : ℤ_[p][X]) :
    evz τ hτ (sh x₀ q) = q.eval (x₀ + τ) := by
  rw [sh, evz_coe, eval_comp, eval_add, eval_X, eval_C, add_comm]

/-- **Transport of vanishing order.** A branch `Y` over `ℤ_p` at `x₀`, and a branch `G` over a field
`K` of characteristic `0` at `e = ψ(x₀ + τ)` with `G(0) = ψ(Y(τ))`: if `A + B·G` vanishes to order
`N` at `0`, and `f(x₀ + τ) ≠ 0`, then `(t − τ)^N ∣ A + B·Y` in `ℤ_p⟦t⟧`. -/
theorem transport {K : Type*} [Field K] [CharZero K] (ψ : ℤ_[p] →+* K) (hψ : Function.Injective ψ)
    {f A B : ℤ_[p][X]} {x₀ τ : ℤ_[p]} (hτ : τ ∈ Ip p) {Y : PowerSeries ℤ_[p]} (hY : Y ^ 2 = sh x₀ f)
    {G : PowerSeries K} (hG : G ^ 2 = sh (ψ (x₀ + τ)) (f.map ψ))
    (hG0 : PowerSeries.constantCoeff G = ψ (evz τ hτ Y)) (hf : f.eval (x₀ + τ) ≠ 0) (N : ℕ)
    (hN : PowerSeries.X ^ N ∣ sh (ψ (x₀ + τ)) (A.map ψ) + sh (ψ (x₀ + τ)) (B.map ψ) * G) :
    ((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) ^ N ∣ sh x₀ A + sh x₀ B * Y := by
  refine dvd_of_derivs hτ N _ fun k hk => ?_
  set z := x₀ + τ with hz
  have hK := (X_pow_dvd_iff_derivs _ N).1 hN k hk
  have eK := congrArg PowerSeries.constantCoeff (iterate_formula hG (A.map ψ) (B.map ψ) k)
  rw [map_mul, hK, mul_zero, map_add, map_mul, constantCoeff_sh, constantCoeff_sh, hG0,
    dpair_map, eval_map_apply, eval_map_apply, ← map_mul, ← map_add] at eK
  have eP := congrArg (evz τ hτ) (iterate_formula hY A B k)
  rw [map_mul, map_add, map_mul, evz_sh, evz_sh, map_pow, map_mul, evz_sh] at eP
  have h1 := hψ (eK.symm.trans (map_zero ψ).symm)
  rw [← eP] at h1
  have h2 : evz τ hτ 2 * f.eval z ≠ 0 := by
    rw [map_ofNat]; exact mul_ne_zero two_ne_zero hf
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h2)

end Padic

end Risch.Jac.Padic
