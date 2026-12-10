import Risch.AlgC.M4.P5.Orders

/-!
# ADR 0062 P5 (d′), P5-L2: the pole order at infinity and the degree bound

- `nn_rL_inf`: at a place with `φ(x) = t⁻¹`, `t^{B−D}·φ(r)` is regular (`ord φ(r) ≥ D − B`).
- `nn_anti_inf`: an antiderivative `w` of `r` has `t^K·φ(w)` regular, `K = B + 1 − D` (truncated): the pole order of `w`
  is `ρ + 1 ≤ B − D + 1` (§2.25 (d′)).
- `deg_bound_P` (P5-L2): `Σ bₖ(x)yᵏ` with `t^K·φ` regular at the `n` places over `∞` has `deg bₖ + k ≤ K`.
-/

open Polynomial

namespace Risch.AlgC.M4.P5

open Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4
open scoped Differential

section Inf

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

local notation "tp" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

/-- The run's `r` in a realization. -/
noncomputable def rL (inp : AlgInput) (R : AlgReal inp Ck L) : L :=
  (∑ k ∈ Finset.range inp.C.n, R.ψ (ι ((tp (lget (hermP inp.C (gP inp)).r.c k)).map (algebraMap ℚ Ck))) * R.y ^ k) /
    R.ψ (ι ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)))

/-- **`ord φ(r) ≥ D − B`** at a place with `φ(x) = t⁻¹`. -/
theorem nn_rL_inf (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (q : DPlace Ck L)
    (hqx : q.φ R.x = T⁻¹) :
    NN ((T : LaurentSeries Ck) ^ ((bndG inp.C.n (hermP inp.C (gP inp)).r.c : ℤ) -
      ((hermP inp.C (gP inp)).r.d.natDegree : ℤ)) * q.φ (rL inp R)) := by
  obtain ⟨Z, hZ, -, -⟩ := branch_of_place R hC q hqx
  set r := (hermP inp.C (gP inp)).r
  set B := bndG inp.C.n r.c
  set D := r.d.natDegree
  have hy : q.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹ := by
    rw [hZ, mul_assoc, mul_inv_cancel₀ T_ne_zero, mul_one]
  have hφψ : ∀ p : ℚ[X], q.φ (R.ψ (ι (p.map (algebraMap ℚ Ck)))) = p.eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ :=
    fun p => by
      rw [R.ψ_algebraMap, DPlace.φ_aeval, hqx, aeval_def, eval₂_map]
      congr 1
      exact Subsingleton.elim _ _
  set rev : ℕ → ℚ[X] := fun k => revPoly (tp (lget r.c k)) (B - k)
  set Vt : PowerSeries Ck := ψQ (revPoly (tp r.d) D)
  set S : PowerSeries Ck := ∑ k ∈ Finset.range inp.C.n, ψQ (rev k) * Z ^ k
  have hVm : (tp r.d).Monic := hermV_monic inp.C hC inp.den hd
  have hDd : (tp r.d).natDegree = D := (CompPoly.CPolynomial.natDegree_toPoly _).symm
  have hVt0 : PowerSeries.constantCoeff Vt = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ψQ, revPoly, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.succ_pos _)), Nat.sub_zero, ← hDd,
      Polynomial.coeff_natDegree, hVm.leadingCoeff, map_one]
  have hnum : (∑ k ∈ Finset.range inp.C.n, eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ (tp (lget r.c k)) *
      (HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹) ^ k) = (T ^ B)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck S := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [term_inf _ k B (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact bndG_ge _ _ k (Finset.mem_range.1 hk)),
      map_mul, map_pow, ofPS_ψQ]
  have hden : eval₂ (algebraMap ℚ (LaurentSeries Ck)) T⁻¹ (tp r.d) = (T ^ D)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck Vt := by
    have := term_inf (Ck := Ck) (tp r.d) 0 D (by rw [hDd, add_zero]) 1
    rw [pow_zero, mul_one, pow_zero, mul_one, Nat.sub_zero] at this
    rw [this, ofPS_ψQ]
  have hinvV : HahnSeries.ofPowerSeries ℤ Ck Vt⁻¹ = (HahnSeries.ofPowerSeries ℤ Ck Vt)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel Vt (by rw [hVt0]; exact one_ne_zero), map_one]
  have hφr : q.φ (rL inp R) = (T ^ B)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck S /
      ((T ^ D)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck Vt) := by
    rw [rL, map_div₀, map_sum]
    simp only [map_mul, map_pow, hφψ, hy]
    rw [hnum, hden]
  have hform : (T : LaurentSeries Ck) ^ ((B : ℤ) - D) * q.φ (rL inp R) = HahnSeries.ofPowerSeries ℤ Ck (S * Vt⁻¹) := by
    rw [hφr, map_mul, hinvV, zpow_sub₀ T_ne_zero, zpow_natCast, zpow_natCast]
    field_simp
    rw [mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ T_ne_zero) (pow_ne_zero _ T_ne_zero))]
  rw [hform]
  by_cases h0 : HahnSeries.ofPowerSeries ℤ Ck (S * Vt⁻¹) = 0
  · exact Or.inl h0
  · exact Or.inr (Risch.Hyp.order_ofPowerSeries_nonneg _)

theorem order_Tz_mul (z : ℤ) {f : LaurentSeries Ck} (hf : f ≠ 0) :
    ((T : LaurentSeries Ck) ^ z * f).order = z + f.order := by
  rw [← single_eq_zpow, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hf,
    HahnSeries.order_single one_ne_zero]

/-- **(d′): an antiderivative's pole order at infinity is at most `K = B + 1 − D`.** -/
theorem nn_anti_inf (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0) (w : L)
    (hw : w′ = rL inp R) (q : DPlace Ck L) (hqx : q.φ R.x = T⁻¹) :
    NN ((T : LaurentSeries Ck) ^ ((bndG inp.C.n (hermP inp.C (gP inp)).r.c + 1 -
      (hermP inp.C (gP inp)).r.d.natDegree : ℕ) : ℤ) * q.φ w) := by
  set B := bndG inp.C.n (hermP inp.C (gP inp)).r.c
  set D := (hermP inp.C (gP inp)).r.d.natDegree
  set f := q.φ w
  by_cases hf : f = 0
  · left; rw [hf, mul_zero]
  by_cases h0 : 0 ≤ f.order
  · right; rw [order_Tz_mul _ hf]; omega
  push Not at h0
  obtain ⟨hld, hldo⟩ := order_ld hf (by omega)
  have hder : ld f = q.φ (rL inp R) * -(T ^ 2)⁻¹ := by
    rw [q.deriv, hw, DPlace.w_eq R q, hqx, ld_inv T_ne_zero, ld_T, neg_div, one_div]
  have hT2 : -((T : LaurentSeries Ck) ^ 2)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ T_ne_zero))
  have hr0 : q.φ (rL inp R) ≠ 0 := fun h => hld (by rw [hder, h, zero_mul])
  have hT2o : (-((T : LaurentSeries Ck) ^ 2)⁻¹).order = -2 := by
    rw [HahnSeries.order_neg, order_inv (pow_ne_zero _ T_ne_zero), T_pow_eq, HahnSeries.order_single one_ne_zero]
    rfl
  have hro : (q.φ (rL inp R)).order = f.order + 1 := by
    have := hldo; rw [hder, HahnSeries.order_mul hr0 hT2, hT2o] at this; omega
  have hnn := nn_rL_inf R hC hd q hqx
  rcases hnn with h | h
  · exact absurd ((mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ T_ne_zero)) hr0
  · rw [order_Tz_mul _ hr0, hro] at h
    right
    rw [order_Tz_mul _ hf]
    omega

end Inf

section Deg

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `Σ_{j ≤ m} a_{m−j} Xʲ` over `Ck`. -/
noncomputable def revCk (a : Ck[X]) (m : ℕ) : Ck[X] := ∑ j ∈ Finset.range (m + 1), C (a.coeff (m - j)) * X ^ j

theorem recip_evalCk (a : Ck[X]) (m : ℕ) (ha : a.natDegree ≤ m) :
    aeval (T⁻¹ : LaurentSeries Ck) a =
      ((T : LaurentSeries Ck) ^ m)⁻¹ * aeval (T : LaurentSeries Ck) (revCk a m) := by
  rw [aeval_eq_sum_range' (n := m + 1) (by omega), revCk, map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [map_mul, map_pow, aeval_X, aeval_C, show m + 1 - 1 - j = m - j by omega, inv_pow, Algebra.smul_def]
  have hT : (T : LaurentSeries Ck) ^ (m - j) = T ^ m * (T ^ j)⁻¹ := by
    rw [pow_sub₀ _ T_ne_zero (by omega)]
  rw [hT]
  field_simp

theorem aeval_T_eq_ofPS (p : Ck[X]) : aeval (T : LaurentSeries Ck) p = HahnSeries.ofPowerSeries ℤ Ck (p : PowerSeries Ck) := by
  have : ((HahnSeries.ofPowerSeries ℤ Ck).comp (Polynomial.coeToPowerSeries.ringHom)) =
      (aeval (T : LaurentSeries Ck) : Ck[X] →ₐ[Ck] LaurentSeries Ck).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Polynomial.coeToPowerSeries.ringHom_apply, HahnSeries.ofPowerSeries_C]
      rw [← HahnSeries.C_apply]; exact Risch.GCInt.C_eq_algebraMap c
    · simp [Polynomial.coeToPowerSeries.ringHom_apply, T, HahnSeries.ofPowerSeries_X]
  exact (RingHom.congr_fun this p).symm

end Deg

section L2

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- The top-degree step of P5-L2: if no coefficient lies above `i + k = N > K`, none lies on it either. -/
theorem deg_step (hC : ClassP inp.C) (b : Fin inp.C.n → Ck[X]) (K N : ℕ) (hKN : K < N)
    (hz : ∀ q : DPlace Ck L, q.φ R.x = T⁻¹ →
      NN ((T : LaurentSeries Ck) ^ (K : ℤ) * q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ))))
    (hN : ∀ (k : Fin inp.C.n) (i : ℕ), N < i + (k : ℕ) → (b k).coeff i = 0) :
    ∀ (k : Fin inp.C.n) (i : ℕ), N - 1 < i + (k : ℕ) → (b k).coeff i = 0 := by
  classical
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  set τ := (topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)
  have hsep : τ.Separable := hC.2.1.map
  set Rt := τ.roots.toFinset
  have hRc : Rt.card = inp.C.n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, topF_natDegree inp.C hv]
  set P : Ck[X] := ∑ k : Fin inp.C.n, Polynomial.C ((b k).coeff (N - k)) * X ^ (k : ℕ)
  have hdeg : ∀ k : Fin inp.C.n, (k : ℕ) ≤ N → (b k).natDegree ≤ N - k := fun k hk =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => hN k i (by
      have : N - k < i := by exact_mod_cast hi
      omega)
  have hzero : ∀ k : Fin inp.C.n, N < (k : ℕ) → b k = 0 := fun k hk =>
    Polynomial.ext fun i => by rw [hN k i (by omega), coeff_zero]
  have hroot : ∀ β ∈ Rt, P.eval β = 0 := by
    intro β hβ
    have hβ' : τ.IsRoot β := (mem_roots (hsep.ne_zero)).1 (Multiset.mem_toFinset.1 hβ)
    obtain ⟨q, hqx, hqy⟩ := exists_place_inf (toGP R hC) hC β hβ'
    have hqx' : q.φ R.x = T⁻¹ := hqx
    obtain ⟨Z, hZ, -, hZ0⟩ := branch_of_place R hC q hqx'
    have hy : q.φ R.y = HahnSeries.ofPowerSeries ℤ Ck Z * T⁻¹ := by
      rw [hZ, mul_assoc, mul_inv_cancel₀ T_ne_zero, mul_one]
    set S : PowerSeries Ck := ∑ k : Fin inp.C.n, ((revCk (b k) (N - k) : Ck[X]) : PowerSeries Ck) * Z ^ (k : ℕ)
    have hterm : ∀ k : Fin inp.C.n, q.φ (aeval R.x (b k) * R.y ^ (k : ℕ)) =
        ((T : LaurentSeries Ck) ^ N)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck
          (((revCk (b k) (N - k) : Ck[X]) : PowerSeries Ck) * Z ^ (k : ℕ)) := by
      intro k
      rw [map_mul, map_pow, DPlace.φ_aeval, hqx', hy, map_mul, map_pow, ← aeval_T_eq_ofPS]
      by_cases hk : (k : ℕ) ≤ N
      · rw [recip_evalCk (b k) (N - k) (hdeg k hk)]
        have hT : (T : LaurentSeries Ck) ^ N = T ^ (N - k) * T ^ (k : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [hT, mul_pow, inv_pow]
        field_simp [T_ne_zero]
      · rw [hzero k (by omega), revCk]
        simp
    have hφ : q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ)) =
        ((T : LaurentSeries Ck) ^ N)⁻¹ * HahnSeries.ofPowerSeries ℤ Ck S := by
      rw [map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hterm k
    have hS0 : PowerSeries.constantCoeff S = P.eval β := by
      simp only [S, P, map_sum, map_mul, map_pow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hZ0, show (q.φ R.y).coeff (-1) = β from hqy, Polynomial.constantCoeff_coe, revCk, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.succ_pos _)), Nat.sub_zero]
    by_contra hne
    rw [← hS0] at hne
    have hc0 : (HahnSeries.ofPowerSeries ℤ Ck S).coeff 0 = PowerSeries.constantCoeff S := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hSne : HahnSeries.ofPowerSeries ℤ Ck S ≠ 0 := fun h0 => hne (by rw [← hc0, h0]; rfl)
    have hSo : (HahnSeries.ofPowerSeries ℤ Ck S).order = 0 :=
      le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hc0]; exact hne))
        (Risch.Hyp.order_ofPowerSeries_nonneg _)
    have hform : (T : LaurentSeries Ck) ^ (K : ℤ) * q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ)) =
        (T : LaurentSeries Ck) ^ ((K : ℤ) - N) * HahnSeries.ofPowerSeries ℤ Ck S := by
      rw [hφ, zpow_sub₀ T_ne_zero, zpow_natCast, zpow_natCast, ← mul_assoc, div_eq_mul_inv]
    have h := hz q hqx'
    rw [hform] at h
    rcases h with h | h
    · exact hSne ((mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ T_ne_zero))
    · rw [order_Tz_mul _ hSne, hSo] at h; omega
  have hP0 : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Rt hroot ?_
    rw [hRc]
    by_cases hn : inp.C.n = 0
    · exfalso; have := hC.1.1; omega
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := inp.C.n - 1) fun k _ => ?_) (by omega)
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
  intro k i hi
  by_cases h : N < i + k
  · exact hN k i h
  have hik : i = N - k := by omega
  have := congrArg (Polynomial.coeff · (k : ℕ)) hP0
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single k (fun k' _ hk' => if_neg (fun h => hk' (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at this
  rw [hik]; exact this

/-- **P5-L2 (`deg_bound_P`).** `Σ bₖ(x)yᵏ` with order `≥ −K` at the places over `∞` has `deg bₖ + k ≤ K`. -/
theorem deg_bound_P (hC : ClassP inp.C) (b : Fin inp.C.n → Ck[X]) (K : ℕ)
    (hz : ∀ q : DPlace Ck L, q.φ R.x = T⁻¹ →
      NN ((T : LaurentSeries Ck) ^ (K : ℤ) * q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ)))) :
    ∀ (k : Fin inp.C.n) (i : ℕ), K < i + (k : ℕ) → (b k).coeff i = 0 := by
  set N₀ := K + inp.C.n + ∑ k, (b k).natDegree
  have hN₀ : ∀ (k : Fin inp.C.n) (i : ℕ), N₀ < i + (k : ℕ) → (b k).coeff i = 0 := fun k i hi =>
    coeff_eq_zero_of_natDegree_lt (by
      have : (b k).natDegree ≤ ∑ k, (b k).natDegree :=
        Finset.single_le_sum (f := fun k => (b k).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have := k.2
      omega)
  have key : ∀ j, ∀ (k : Fin inp.C.n) (i : ℕ), max K (N₀ - j) < i + (k : ℕ) → (b k).coeff i = 0 := by
    intro j
    induction j with
    | zero => intro k i hi; exact hN₀ k i (by omega)
    | succ j ih =>
      by_cases hj : N₀ - j ≤ K
      · intro k i hi; exact ih k i (by omega)
      · have := deg_step R hC b K (N₀ - j) (by omega) hz (fun k i hi => ih k i (by omega))
        intro k i hi; exact this k i (by omega)
  intro k i hi
  exact key N₀ k i (by omega)

end L2

end Risch.AlgC.M4.P5
