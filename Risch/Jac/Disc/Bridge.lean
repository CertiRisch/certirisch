import Risch.Jac.Disc.Branch
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The p-adic layer of the divisor facts (ADR 0023 J5c–J5e)

For `τ ∈ pℤ_p`:
* `evz τ : ℤ_p⟦t⟧ →+* ℤ_p`, `G ↦ ∑ Gₙ τⁿ` (norm-summable; multiplicative by Mathlib's Cauchy
  product);
* `factor`: `G(τ) = 0 ⇒ (t − τ) ∣ G` in `ℤ_p⟦t⟧` (Mathlib's Weierstrass division by `t − τ`);
* `dvd_of_derivs`: if `(d/dt)^k G (τ) = 0` for all `k < M`, then `(t − τ)^M ∣ G`;
* `branch_deriv`: a branch satisfies `2 Y Y′ = f′`;
* `X_pow_dvd_iff_derivs`: over a domain of characteristic 0, `Tᴹ ∣ G` iff the constant
  coefficients of `(d/dT)^k G` vanish for `k < M`.

Ported from the spike (`spike/jacobian`, `lean/TinyAbel/DivisorBridge.lean`); `mem_Ip_of_toZMod`
added.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

lemma mem_Ip_of_toZMod {τ : ℤ_[p]} (h : PadicInt.toZMod τ = 0) : τ ∈ Ip p := by
  show τ ∈ Ideal.span {(p : ℤ_[p])}
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact h

lemma norm_le_inv_p {τ : ℤ_[p]} (hτ : τ ∈ Ip p) : ‖τ‖ ≤ (p : ℝ)⁻¹ := by
  have := (PadicInt.norm_le_pow_iff_mem_span_pow τ 1).2 (by simpa using hτ)
  simpa using this

lemma norm_lt_one_of_mem {τ : ℤ_[p]} (hτ : τ ∈ Ip p) : ‖τ‖ < 1 :=
  (norm_le_inv_p hτ).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

lemma summable_norm_term {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (G : PowerSeries ℤ_[p]) :
    Summable fun n => ‖PowerSeries.coeff n G * τ ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg τ) (norm_lt_one_of_mem hτ))
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

/-- Evaluation at `τ ∈ pℤ_p`, as a ring hom. -/
noncomputable def evz (τ : ℤ_[p]) (hτ : τ ∈ Ip p) : PowerSeries ℤ_[p] →+* ℤ_[p] where
  toFun G := ∑' n, PowerSeries.coeff n G * τ ^ n
  map_one' := by
    rw [tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, ite_eq_right_iff.2 (fun h => absurd h hn), zero_mul])]
    simp
  map_mul' F G := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_term hτ F)
      (summable_norm_term hτ G)]
    refine tsum_congr (fun n => ?_)
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun kl hkl => ?_)
    have : kl.1 + kl.2 = n := by simpa using hkl
    rw [← this, pow_add]; ring
  map_zero' := by simp
  map_add' F G := by
    simp only [map_add, add_mul]
    exact Summable.tsum_add (summable_norm_term hτ F).of_norm (summable_norm_term hτ G).of_norm

lemma evz_apply {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (G : PowerSeries ℤ_[p]) :
    evz τ hτ G = ∑' n, PowerSeries.coeff n G * τ ^ n := rfl

lemma evz_coe {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (P : ℤ_[p][X]) :
    evz τ hτ (P : PowerSeries ℤ_[p]) = P.eval τ := by
  rw [evz_apply, eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · simp [Polynomial.coeff_coe]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- **The factor theorem** in `ℤ_p⟦t⟧` at `τ ∈ pℤ_p` (Mathlib's Weierstrass division). -/
theorem factor {τ : ℤ_[p]} (hτ : τ ∈ Ip p) {G : PowerSeries ℤ_[p]} (h : evz τ hτ G = 0) :
    ∃ H, G = ((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) * H := by
  set g : PowerSeries ℤ_[p] := ((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p])
  have hτm : τ ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact hτ
  have hg : PowerSeries.map (IsLocalRing.residue ℤ_[p]) g ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 1) h0
    simp [g] at this
  have hdiv := PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod (f := G) hg
  have hdeg := PowerSeries.degree_weierstrassMod_lt (f := G) (g := g)
  have hmap : PowerSeries.map (IsLocalRing.residue ℤ_[p]) g = PowerSeries.X := by
    ext n
    simp only [g, PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_sub, coeff_X, coeff_C,
      PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp [(IsLocalRing.residue_eq_zero_iff τ).2 hτm]
    · simp
    · simp
  rw [hmap, PowerSeries.order_X] at hdeg
  set r := G %ʷ g
  have hr : r = C (r.coeff 0) := eq_C_of_degree_le_zero (by
    have : r.degree < 1 := by exact_mod_cast hdeg
    exact Nat.WithBot.lt_one_iff_le_zero.mp this)
  have hev := congrArg (evz τ hτ) hdiv
  rw [map_add, map_mul, hr, evz_coe, evz_coe, eval_C, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, zero_add, h] at hev
  refine ⟨G /ʷ g, ?_⟩
  conv_lhs => rw [hdiv, hr, ← hev, map_zero, Polynomial.coe_zero, add_zero]

local notation "dd" => (PowerSeries.derivative (R := ℤ_[p]))

lemma iterate_deriv_mul_lin (τ : ℤ_[p]) (H : PowerSeries ℤ_[p]) (n : ℕ) :
    dd^[n + 1] (((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) * H) =
      ((n + 1 : ℕ) : PowerSeries ℤ_[p]) * dd^[n] H +
        ((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) * dd^[n + 1] H := by
  have hg : dd ((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) = 1 := by
    rw [PowerSeries.derivative_coe, derivative_sub, derivative_X, derivative_C, sub_zero,
      Polynomial.coe_one]
  induction n with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one,
      one_mul, Derivation.leibniz, hg, smul_eq_mul, mul_one]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Derivation.leibniz, Derivation.leibniz, hg,
      Function.iterate_succ_apply' (n := n + 1)]
    have h0 : dd ((((n + 1 : ℕ)) : PowerSeries ℤ_[p])) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.derivative_C]
    rw [h0, Function.iterate_succ_apply']
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    push_cast; ring

/-- **Orders from derivative values**: if `(d/dt)^k G` vanishes at `τ` for all `k < M`, then
`(t - τ)^M ∣ G` in `ℤ_p⟦t⟧`. -/
theorem dvd_of_derivs {τ : ℤ_[p]} (hτ : τ ∈ Ip p) (M : ℕ) :
    ∀ G : PowerSeries ℤ_[p], (∀ k < M, evz τ hτ (dd^[k] G) = 0) →
      (((X - C τ : ℤ_[p][X]) : PowerSeries ℤ_[p]) ^ M ∣ G) := by
  induction M with
  | zero => intro G _; simp
  | succ M ih =>
    intro G hG
    obtain ⟨H, rfl⟩ := factor hτ (hG 0 (Nat.succ_pos _))
    have hH : ∀ k < M, evz τ hτ (dd^[k] H) = 0 := by
      intro k hk
      have := hG (k + 1) (by omega)
      rw [iterate_deriv_mul_lin, map_add, map_mul, map_mul, evz_coe, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, add_zero, map_natCast] at this
      have hk0 : ((k + 1 : ℕ) : ℤ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact (mul_eq_zero.1 this).resolve_left hk0
    obtain ⟨Q, hQ⟩ := ih H hH
    exact ⟨Q, by rw [hQ, pow_succ]; ring⟩

/-- The chain rule for the branch: `2 Y Y' = f'`. -/
lemma branch_deriv {F Y : PowerSeries ℤ_[p]} (h : Y ^ 2 = F) : 2 * Y * dd Y = dd F := by
  rw [← h, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The branch at `P` has the right value: `Y(τ)² = f(xᵢ + τ)`. -/
lemma evz_branch {τ : ℤ_[p]} (hτ : τ ∈ Ip p) {f : ℤ_[p][X]} {x₀ : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (h : Y ^ 2 = ((f.comp (X + C x₀) : ℤ_[p][X]) : PowerSeries ℤ_[p])) :
    evz τ hτ Y ^ 2 = f.eval (x₀ + τ) := by
  rw [← map_pow, h, evz_coe, eval_comp, eval_add, eval_X, eval_C, add_comm]

/-! ### The algebraic side, generically: orders at a place from derivative values -/

/-- **Taylor coefficients**: over a ring of characteristic 0 without zero divisors, `Tᴹ ∣ G` iff the
constant coefficients of `(d/dT)^k G` vanish for `k < M`. At a place `P` with expansion
`φ_P : (function field) → C⟦T⟧` commuting with `D = d/dx` (`x ↦ x_P + T`), this reads:
`ord_P F ≥ M ⇔ (Dᵏ F)(P) = 0` for `k < M`. -/
theorem X_pow_dvd_iff_derivs {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (G : PowerSeries R) (M : ℕ) :
    PowerSeries.X ^ M ∣ G ↔
      ∀ k < M, PowerSeries.constantCoeff ((⇑PowerSeries.derivative)^[k] G) = 0 := by
  rw [PowerSeries.X_pow_dvd_iff]
  refine forall_congr' (fun k => imp_congr_right (fun _ => ?_))
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_iterate_derivative,
    zero_add, zero_add]
  have : (((1 : ℕ).ascFactorial k : ℕ) : R) ≠ 0 := by
    rw [Nat.one_ascFactorial]; exact_mod_cast Nat.factorial_ne_zero k
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left this

end Risch.Jac.Padic
