import Risch.AlgC.M4.P5.Coord

/-!
# ADR 0062 P5 (a), (b), (d′): the orders of an antiderivative

- `nn_of_deriv`: if `w′·dx` is regular at a place (`NN (φ(w′)·w_p)`), `w` has no pole there (`ord(ld f) = ord f − 1`).
- `nn_fin_r`: on a residue-free class P input, `r dx` is regular at every finite place (`G(α, β) = 0` where `V(α) = 0`).
- `ord_inf_r`: at a normalized place over `∞`, `ord φ(r) ≥ D − B`; so an antiderivative has a pole of order `≤ K`.
-/

open Polynomial

namespace Risch.AlgC.M4.P5

open Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
open scoped Differential

section A

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]

/-- **No pole if the derivative's differential is regular.** -/
theorem nn_of_deriv (p : DPlace Ck L) (w : L) (h : NN (p.φ (w′) * p.w)) : NN (p.φ w) := by
  rw [← p.deriv] at h
  by_contra hn
  have hne : p.φ w ≠ 0 := fun h0 => hn (Or.inl h0)
  have hneg : (p.φ w).order < 0 := by
    by_contra h'; exact hn (Or.inr (not_lt.1 h'))
  obtain ⟨hld, hord⟩ := order_ld hne (by omega)
  rcases h with h | h
  · exact hld h
  · omega

end A

section Core

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

theorem nn_of_orderTop {f : LaurentSeries Ck} (h : (0 : WithTop ℤ) ≤ f.orderTop) : NN f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right; rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0] at h; exact_mod_cast h

/-- `F/(s·W)·s′` with `ord F ≥ 1`, `ord W = 0`, `ord s ≥ 1` is regular. -/
theorem nn_core {F s Wv : LaurentSeries Ck} (hF : ((1 : ℤ) : WithTop ℤ) ≤ F.orderTop) (hs : s ≠ 0)
    (hs1 : 1 ≤ s.order) (hW : Wv ≠ 0) (hW0 : Wv.order = 0) : NN (F / (s * Wv) * ld s) := by
  by_cases hF0 : F = 0
  · left; rw [hF0, zero_div, zero_mul]
  obtain ⟨hld, hldo⟩ := order_ld hs (by omega)
  right
  have hFo : 1 ≤ F.order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hF0] at hF; exact_mod_cast hF
  rw [HahnSeries.order_mul (div_ne_zero hF0 (mul_ne_zero hs hW)) hld, Risch.Hyp.order_div hF0 (mul_ne_zero hs hW),
    HahnSeries.order_mul hs hW, hW0, hldo]
  omega

/-- `F/P·s′` with `ord F ≥ 0`, `ord P = 0`, `s` regular is regular. -/
theorem nn_core0 {F s P : LaurentSeries Ck} (hF : (0 : WithTop ℤ) ≤ F.orderTop) (hs : NN s)
    (hP : P ≠ 0) (hP0 : P.order = 0) : NN (F / P * ld s) := by
  refine NN_mul (NN_mul (nn_of_orderTop hF) (Or.inr ?_)) ?_
  · rw [order_inv hP, hP0]; rfl
  · by_cases hl : ld s = 0
    · exact Or.inl hl
    · exact Or.inr (order_ld_nonneg hs hl)

end Core

section Fin

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

local notation "tp" => CompPoly.CPolynomial.toPoly
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

theorem order_zero_of_coeff {f : LaurentSeries Ck} (h : (0 : WithTop ℤ) ≤ f.orderTop) (h0 : f.coeff 0 ≠ 0) :
    f ≠ 0 ∧ f.order = 0 := by
  have hf : f ≠ 0 := fun h' => h0 (by rw [h']; rfl)
  refine ⟨hf, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h; exact_mod_cast h

/-- **(a): `r dx` is regular at every finite place** of a residue-free class P input. -/
theorem nn_fin_r (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0)
    (hres : ∀ p : DPlace Ck L, p.res R.gVal = 0) (p : DPlace Ck L) (hx : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop) :
    NN (p.φ ((∑ k ∈ Finset.range inp.C.n, R.ψ (ι ((tp (lget (hermP inp.C (gP inp)).r.c k)).map (algebraMap ℚ Ck))) *
      R.y ^ k) / R.ψ (ι ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)))) * p.w) := by
  classical
  set c : ℕ → Ck[X] := fun k => (tp (lget (hermP inp.C (gP inp)).r.c k)).map (algebraMap ℚ Ck)
  set V : Ck[X] := (tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)
  set α := (p.φ R.x).coeff 0
  obtain ⟨hY0, -⟩ := y_reg_P R p hx
  have hnear := one_le_orderTop_sub_C hx
  set s := p.φ R.x - Cc α
  have hw : p.w = ld s := by
    rw [DPlace.w_eq R p, show ld s = ld (p.φ R.x) - ld (Cc α) from map_sub _ _ _, Risch.GCInt.C_eq_algebraMap, ld_C,
      sub_zero]
  have hφψ : ∀ q : Ck[X], p.φ (R.ψ (ι q)) = aeval (p.φ R.x) q := fun q => by
    rw [R.ψ_algebraMap, DPlace.φ_aeval]
  set F := ∑ k ∈ Finset.range inp.C.n, aeval (p.φ R.x) (c k) * (p.φ R.y) ^ k
  have hF : (0 : WithTop ℤ) ≤ F.orderTop ∧ F.coeff 0 =
      ∑ k ∈ Finset.range inp.C.n, (c k).eval α * (p.φ R.y).coeff 0 ^ k := by
    simp only [F]
    induction inp.C.n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      obtain ⟨h1, h2⟩ := aeval_near hnear (c m)
      obtain ⟨h3, h4⟩ := coeff_zero_pow hY0 m
      refine ⟨le_trans (le_min ih.1 (nonneg_mul h1 h3)) HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
      rw [HahnSeries.coeff_add, ih.2, coeff_zero_mul h1 h3, h2, h4]
  have hφr : p.φ ((∑ k ∈ Finset.range inp.C.n, R.ψ (ι (c k)) * R.y ^ k) / R.ψ (ι V)) = F / aeval (p.φ R.x) V := by
    rw [map_div₀, map_sum]; simp only [map_mul, map_pow, hφψ]; rfl
  rw [hφr, hw]
  have : Fact (Irreducible (gin inp).C.toPolyK) := ‹_›
  have hh := checkHerm_hermP inp.C hC (gP inp) hd
  obtain ⟨-, hcop⟩ := herm_sound (C := (gin inp).C) hh
  have hVs : V.Separable := Polynomial.Separable.map (show (tp (hermP inp.C (gP inp)).r.d).Separable from hcop)
  by_cases hV : V.eval α = 0
  · -- a root of `V`: the residue is `0`, so `G(α, β) = 0`
    rcases DPlace.cases R p with ⟨-, e, he, hse⟩ | ⟨e, he, hx'⟩
    swap
    · exfalso; rw [hx'] at hx; have : (0 : ℤ) ≤ -e := by exact_mod_cast hx
      omega
    have hres0 := hres p
    rw [res_g_fin R hC hd p hx he hse, if_pos hV] at hres0
    have hd' : V.derivative.eval α ≠ 0 := by
      have := hVs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact hV)
      rwa [coe_aeval_eq_eval] at this
    have hG : ∑ k ∈ Finset.range inp.C.n, (c k).eval α * (p.φ R.y).coeff 0 ^ k = 0 := by
      have he0 : (e : Ck) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
      rcases mul_eq_zero.1 (div_eq_zero_iff.1 hres0 |>.resolve_right hd') with h | h
      · exact absurd h he0
      · exact h
    have hF1 : ((1 : ℤ) : WithTop ℤ) ≤ F.orderTop := by
      rw [Risch.GC.le_orderTop_iff_coeff]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h | rfl
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast h) hF.1)
      · rw [hF.2, hG]
    -- `V = (X − α)·W`, `W(α) = V′(α) ≠ 0`
    set W := V /ₘ (X - Polynomial.C α)
    have hVW : V = (X - Polynomial.C α) * W := (mul_divByMonic_eq_iff_isRoot.2 hV).symm
    have hWα : W.eval α ≠ 0 := by
      have := congrArg (fun q => q.derivative.eval α) hVW
      simp only [Polynomial.derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
        eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
      rw [← this]; exact hd'
    obtain ⟨hW1, hW2⟩ := aeval_near hnear W
    obtain ⟨hWne, hW0⟩ := order_zero_of_coeff hW1 (by rw [hW2]; exact hWα)
    have hφV : aeval (p.φ R.x) V = s * aeval (p.φ R.x) W := by
      rw [hVW, map_mul, map_sub, aeval_X, aeval_C]
      congr 2
      exact (Risch.GCInt.C_eq_algebraMap α).symm
    have hse' : s.orderTop = (e : WithTop ℤ) := hse
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero] at hse'; exact WithTop.top_ne_coe hse'
    have hs1 : 1 ≤ s.order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0] at hse'
      have : s.order = e := by exact_mod_cast hse'
      omega
    rw [hφV]
    exact nn_core hF1 hs0 hs1 hWne hW0
  · obtain ⟨hP1, hP2⟩ := aeval_near hnear V
    obtain ⟨hPne, hP0⟩ := order_zero_of_coeff hP1 (by rw [hP2]; exact hV)
    exact nn_core0 hF.1 (nn_of_orderTop (le_trans (by norm_num) hnear)) hPne hP0

end Fin

end Risch.AlgC.M4.P5
