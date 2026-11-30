import Risch.AlgC.M1.ResInf

/-!
# ADR 0054 stage P5 (M1⁰): residues at finite places (for M1-S13⁰)

At a place with `x ↦ s`, `s = α + (order e ≥ 1)`: for a regular `F` and `D` with a simple root at
`α`, `res (F/D(s) · s′) = e·F(0)/D′(α)` (`res_div_simple`); with `D(α) ≠ 0` the residue is `0`.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Polynomial Laurent HahnSeries

section Laurent

variable {C : Type} [Field C]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := C)

lemma res_eq_zero_of_nonneg {f : LaurentSeries C} (hf : (0 : WithTop ℤ) ≤ f.orderTop) : Laurent.res f = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show (-1 : ℤ) < 0 by norm_num)) hf)

lemma orderTop_C (c : C) : (0 : WithTop ℤ) ≤ (Cc c).orderTop := by
  rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le

lemma one_le_orderTop_sub_C {x : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    ((1 : ℤ) : WithTop ℤ) ≤ (x - Cc (x.coeff 0)).orderTop := by
  rw [Risch.GC.le_orderTop_iff_coeff]
  intro i hi
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, coeff_single]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [if_neg h0, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show i < 0 by omega)) hx)

lemma add_orderTop_le {a b : WithTop ℤ} {x y : ℤ} (ha : (x : WithTop ℤ) ≤ a) (hb : (y : WithTop ℤ) ≤ b) :
    ((x + y : ℤ) : WithTop ℤ) ≤ a + b := by
  rw [WithTop.coe_add]; exact add_le_add ha hb

lemma nonneg_mul {x y : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop) (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    (0 : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul]; simpa using add_le_add hx hy

lemma coeff_zero_mul {x y : LaurentSeries C} (hx : (0 : WithTop ℤ) ≤ x.orderTop)
    (hy : (0 : WithTop ℤ) ≤ y.orderTop) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  set x' := x - Cc (x.coeff 0)
  set y' := y - Cc (y.coeff 0)
  have hx' := one_le_orderTop_sub_C hx
  have hy' := one_le_orderTop_sub_C hy
  have hxy : x * y = Cc (x.coeff 0 * y.coeff 0) + (Cc (x.coeff 0) * y' + (x' * y)) := by
    simp only [x', y', map_mul]; ring
  rw [hxy, HahnSeries.coeff_add, HahnSeries.C_apply, coeff_single, if_pos rfl, add_eq_left]
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le
    (show ((0 : ℤ) : WithTop ℤ) < ((1 : ℤ) : WithTop ℤ) from WithTop.coe_lt_coe.2 (by norm_num)) ?_)
  refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
  · rw [HahnSeries.orderTop_mul, show ((1 : ℤ) : WithTop ℤ) = 0 + ((1 : ℤ) : WithTop ℤ) by simp]
    exact add_le_add (orderTop_C _) hy'
  · rw [HahnSeries.orderTop_mul, show ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + 0 by simp]
    exact add_le_add hx' hy

lemma aeval_near_aux {f : LaurentSeries C} (hf : ((1 : ℤ) : WithTop ℤ) ≤ f.orderTop) (p : C[X]) :
    (0 : WithTop ℤ) ≤ (aeval f p).orderTop ∧ (aeval f p).coeff 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, ← Risch.GCInt.C_eq_algebraMap']
    exact ⟨orderTop_C a, by rw [HahnSeries.C_apply, coeff_single, if_pos rfl, Polynomial.coeff_C_zero]⟩
  | add p q hp hq =>
    rw [map_add]
    refine ⟨le_trans (le_min hp.1 hq.1) HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
    rw [HahnSeries.coeff_add, hp.2, hq.2, Polynomial.coeff_add]
  | monomial k a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, ← Risch.GCInt.C_eq_algebraMap']
    have hk : (((k + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (Cc a * f ^ (k + 1)).orderTop := by
      rw [HahnSeries.orderTop_mul, ← zpow_natCast]
      have hfo : ((k + 1 : ℕ) : ℤ) = 0 + 1 * ((k + 1 : ℕ) : ℤ) := by ring
      rw [hfo, WithTop.coe_add]
      refine add_le_add (orderTop_C a) ?_
      by_cases hf0 : f = 0
      · rw [hf0, zero_zpow _ (by omega), HahnSeries.orderTop_zero]; exact le_top
      have hfo' := (HahnSeries.order_eq_orderTop_of_ne_zero hf0).symm
      rw [Risch.GC.orderTop_zpow hfo', WithTop.coe_le_coe]
      rw [hfo', WithTop.coe_le_coe] at hf
      have : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by positivity
      nlinarith
    refine ⟨le_trans (WithTop.coe_le_coe.2 (by positivity)) hk, ?_⟩
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) hk)]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

/-- A polynomial evaluated near `α`: regular, with value `q(α)` at `t = 0`. -/
lemma aeval_near {s : LaurentSeries C} {α : C} (hs : ((1 : ℤ) : WithTop ℤ) ≤ (s - Cc α).orderTop)
    (q : C[X]) : (0 : WithTop ℤ) ≤ (aeval s q).orderTop ∧ (aeval s q).coeff 0 = q.eval α := by
  have hq : aeval s q = aeval (s - Cc α) (taylor α q) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, ← Risch.GCInt.C_eq_algebraMap', sub_add_cancel]
  rw [hq]
  obtain ⟨h1, h2⟩ := aeval_near_aux hs (taylor α q)
  exact ⟨h1, by rw [h2, taylor_coeff_zero]⟩

lemma orderTop_inv_eq {z : LaurentSeries C} {o : ℤ} (hz : z.orderTop = (o : WithTop ℤ)) :
    (z⁻¹).orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hz; exact WithTop.top_ne_coe hz
  have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hz0)
  rw [HahnSeries.orderTop_mul, hz, HahnSeries.orderTop_one] at h1
  cases h : (z⁻¹).orderTop with
  | top => rw [h] at h1; simp at h1
  | coe a => rw [h, ← WithTop.coe_add] at h1; congr 1; have := WithTop.coe_injective h1; omega

variable [IsAlgClosed C] [CharZero C]

/-- **The residue at a simple pole.** -/
lemma res_div_simple {F s : LaurentSeries C} {α : C} {e : ℤ} (he : 1 ≤ e)
    (hse : (s - Cc α).orderTop = (e : WithTop ℤ)) (hF : (0 : WithTop ℤ) ≤ F.orderTop) {D : C[X]}
    (hD : D.eval α = 0) (hD' : D.derivative.eval α ≠ 0) :
    Laurent.res (F / aeval s D * ld s) = (e : C) * F.coeff 0 / D.derivative.eval α := by
  set f := s - Cc α with hfdef
  have hf0 : f ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hse; exact WithTop.top_ne_coe hse
  set D₁ := D /ₘ (X - Polynomial.C α)
  have hDfac : D = (X - Polynomial.C α) * D₁ := (mul_divByMonic_eq_iff_isRoot.2 hD).symm
  have hD₁ : D₁.eval α = D.derivative.eval α := by
    conv_rhs => rw [hDfac]
    simp [Polynomial.derivative_mul]
  have hnear : ((1 : ℤ) : WithTop ℤ) ≤ (s - Cc α).orderTop := by rw [hse]; exact WithTop.coe_le_coe.2 he
  obtain ⟨hV0, hVc⟩ := aeval_near hnear D₁
  set V := aeval s D₁
  have hVo : V.orderTop = ((0 : ℤ) : WithTop ℤ) := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hVc, hD₁]; exact hD')
    · exact hV0
  have hVne : V ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hVo; exact WithTop.top_ne_coe hVo
  have hVi := orderTop_inv_eq hVo
  have hVic : (V⁻¹).coeff 0 = (D₁.eval α)⁻¹ := by
    have h1 := congrArg (fun z => z.coeff 0) (mul_inv_cancel₀ hVne)
    rw [coeff_zero_mul hV0 (by rw [hVi]; simp), hVc] at h1
    rw [show (1 : LaurentSeries C).coeff 0 = 1 from by simp] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hsD : aeval s D = f * V := by
    rw [hDfac, map_mul, map_sub, aeval_X, aeval_C, ← Risch.GCInt.C_eq_algebraMap']
  have hld : ld s = ld f := by
    rw [hfdef, show ld (s - Cc α) = ld s - ld (Cc α) from map_sub _ _ _, Risch.GCInt.C_eq_algebraMap', ld_C, sub_zero]
  set U := F * V⁻¹
  have hU0 : (0 : WithTop ℤ) ≤ U.orderTop := nonneg_mul hF (by rw [hVi]; simp)
  have hUc : U.coeff 0 = F.coeff 0 * (D₁.eval α)⁻¹ := by rw [coeff_zero_mul hF (by rw [hVi]; simp), hVic]
  have hexpr : F / aeval s D * ld s = Cc (U.coeff 0) * (ld f / f) + (U - Cc (U.coeff 0)) * (ld f / f) := by
    rw [hsD, hld]; simp only [U]; field_simp; ring
  rw [hexpr, Laurent.res_add, Laurent.res_smul, Laurent.res_logDeriv hf0,
    show (f.order : C) = (e : C) by rw [show f.order = e from by
      have h := HahnSeries.order_eq_orderTop_of_ne_zero hf0; rw [hse] at h; exact_mod_cast h]]
  have hrest : (0 : WithTop ℤ) ≤ ((U - Cc (U.coeff 0)) * (ld f / f)).orderTop := by
    rw [HahnSeries.orderTop_mul, div_eq_mul_inv, HahnSeries.orderTop_mul, orderTop_ld hse (by omega),
      orderTop_inv_eq hse]
    have h1 := one_le_orderTop_sub_C hU0
    calc (0 : WithTop ℤ) = (((1 + ((e - 1) + -e)) : ℤ) : WithTop ℤ) := by
          rw [show (1 + ((e - 1) + -e) : ℤ) = 0 by ring]; rfl
      _ = ((1 : ℤ) : WithTop ℤ) + (((e - 1 : ℤ) : WithTop ℤ) + ((-e : ℤ) : WithTop ℤ)) := by
          rw [WithTop.coe_add, WithTop.coe_add]
      _ ≤ _ := add_le_add h1 le_rfl
  rw [res_eq_zero_of_nonneg hrest, add_zero, hUc, hD₁]
  field_simp

end Laurent

end Risch.AlgC.M1
