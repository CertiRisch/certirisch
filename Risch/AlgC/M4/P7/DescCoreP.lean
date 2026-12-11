import Risch.AlgC.M4.P7.CoordP
import Risch.AlgC.M4.P7.TorsAuxP
import Risch.AlgC.M4.P7.LiftRiemP
import Risch.AlgC.M1.Descent
import Risch.AlgC.M1.ResDivSurj

/-!
# ADR 0062 P7 (D, descent): the descent core on class P (`principal_descent_P`)

An element `u` of a realization whose orders are `e · D(P)` at the places over every `P`, and `0` at places seeing
nothing of `F`, gives `D` principal over `ℚ`, when `D` has degree `0`. As in M1's `principal_descent`: clear the finite
poles by `δ(x)`, take polynomial coordinates (`coord_poly_P`), split over a `ℚ`-basis of `Ck` (`exists_decomp`), bound
each `ℚ`-coordinate by CL (`cl_fin_P`, `cl_inf_P`); a nonzero one lies in `L(−D)`, and in `L(−D − P)` if a bound is
strict, which has negative degree (`hL`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.Hyp

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma order_shift_pow_nonneg (α : Ck) (e : ℕ) :
    0 ≤ (algebraMap Ck (LaurentSeries Ck) α + T ^ e).order := by
  by_cases h0 : algebraMap Ck (LaurentSeries Ck) α + T ^ e = 0
  · rw [h0, HahnSeries.order_zero]
  by_contra hneg
  push Not at hneg
  apply (HahnSeries.coeff_order_eq_zero (x := algebraMap Ck (LaurentSeries Ck) α + T ^ e)).not.2 h0
  generalize (algebraMap Ck (LaurentSeries Ck) α + T ^ e).order = o at hneg ⊢
  rw [HahnSeries.coeff_add, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, T_pow_eq,
    HahnSeries.coeff_single_of_ne hneg.ne, HahnSeries.coeff_single_of_ne (by omega), add_zero]

/-- **The descent core without the degree** (internal): a nonzero `a ∈ L(−D)`. -/
theorem exists_mem_L_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (D : Risch.GC.K.Divisor inp.C)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) → (q.φ u).order = 0) :
    ∃ a : FF inp.C, a ≠ 0 ∧ ∀ P, Risch.GC.K.Place.val inp.C P a ≤ WithZero.exp (-D P) := by
  classical
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta (C := inp.C) D
  have hδF0 : algebraMap ℚ[X] (FF inp.C) δ ≠ 0 := fun h0 => hδ0 (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hEδ : embR R (algebraMap ℚ[X] (FF inp.C) δ) ≠ 0 := (_root_.map_ne_zero _).2 hδF0
  have hvne : ∀ (P : Place inp.C) (a : FF inp.C), a ≠ 0 → Place.val inp.C P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hDO : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → ∀ a : FF inp.C, a ≠ 0 →
      (q.φ (embR R a)).order = (e : ℤ) * (-WithZero.log (Place.val inp.C P a)) := fun q P e hD a ha =>
    hD.2 a _ ha (by rw [neg_neg, WithZero.exp_log (hvne P a ha)])
  have hφu : ∀ q : DPlace Ck L, q.φ u ≠ 0 := fun q => (_root_.map_ne_zero _).2 hu
  -- `z = δ·u` has order `≥ 0` wherever `x` has
  have hzo : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order →
      0 ≤ (q.φ (embR R (algebraMap ℚ[X] (FF inp.C) δ) * u)).order := by
    intro q hx
    have hφδ : q.φ (embR R (algebraMap ℚ[X] (FF inp.C) δ)) ≠ 0 := (_root_.map_ne_zero _).2 hEδ
    rw [map_mul, HahnSeries.order_mul hφδ (hφu q)]
    by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (q.φ (embR R a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_over_of Ck L R q hseen
      rcases P with v | w
      · rw [hDO q _ e hD _ hδF0, hord q _ e hD]
        have h1 := hδ v
        rw [← WithZero.exp_log (hvne _ _ hδF0), WithZero.exp_le_exp] at h1
        have h1' : (Place.val inp.C (.inl v) (algebraMap ℚ[X] (FF inp.C) δ)).log ≤ D (.inl v) := h1
        have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
        exact (fun (a b c : ℤ) (h : b ≤ a) (hc : 0 ≤ c) => by nlinarith :
          ∀ a b c : ℤ, b ≤ a → 0 ≤ c → 0 ≤ c * -b + c * a) _ _ _ h1' he
      · exfalso
        have := x_order_neg_inr R q w e hD.1 hD.2
        omega
    · push Not at hseen
      rw [hseen _ hδF0, hunseen q hseen, add_zero]
  obtain ⟨b, hb⟩ := coord_poly_P hC R (embR R (algebraMap ℚ[X] (FF inp.C) δ) * u) fun q α e _ hpx => by
    have h := hzo q (by rw [hpx]; exact order_shift_pow_nonneg α e)
    by_cases h0 : q.φ (embR R (algebraMap ℚ[X] (FF inp.C) δ) * u) = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast h
  obtain ⟨r, β, hβ, c, hdec⟩ := M1.exists_decomp R fun k : Fin inp.C.n => b k
  have hβ' : ∀ c : Fin r → ℚ, ∑ j, algebraMap ℚ Ck (c j) * β j = 0 → ∀ j, c j = 0 := fun c hc =>
    Fintype.linearIndependent_iff.1 hβ c (by simpa [Algebra.smul_def] using hc)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → FF inp.C, w = fun j => ∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin r → FF inp.C, a = fun j => w j / algebraMap ℚ[X] (FF inp.C) δ := ⟨_, rfl⟩
  have hzw : embR R (algebraMap ℚ[X] (FF inp.C) δ) * u = ∑ j, algebraMap Ck L (β j) * embR R (w j) := by
    rw [hb, ← Fin.sum_univ_eq_sum_range (fun k => aeval R.x (b k) * R.y ^ k), hdec, hw]
  have hua : u = ∑ j, algebraMap Ck L (β j) * embR R (a j) := by
    have : u = (embR R (algebraMap ℚ[X] (FF inp.C) δ) * u) / embR R (algebraMap ℚ[X] (FF inp.C) δ) := by
      field_simp
    rw [this, hzw, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0 := hua ▸ hu
  have hz0 : ∑ j, algebraMap Ck L (β j) * embR R (w j) ≠ 0 := by
    rw [← hzw]; exact mul_ne_zero hEδ hu
  -- CL at every place
  have hCL : ∀ P j, Place.val inp.C P (a j) ≤ WithZero.exp (-D P) := by
    intro P
    rcases P with v | w'
    · exact cl_fin_P hC R v β hβ' a (D (.inl v)) hsum0 fun q e hD => by rw [← hua, hord q _ e hD]; exact le_refl _
    · intro j
      have h := cl_inf_P hC R w' β hβ' w
        (D (.inr w') + -WithZero.log (Place.val inp.C (.inr w') (algebraMap ℚ[X] (FF inp.C) δ))) hz0
        (fun q e hD => by
          rw [← hzw, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hEδ) (hφu q), hDO q _ e hD _ hδF0,
            hord q _ e hD]
          exact le_of_eq ((fun a b c : ℤ => by ring : ∀ a b c : ℤ, c * (a + -b) = c * -b + c * a) _ _ _)) j
      rw [Risch.K0.Wrap.placeVal_eq] at h
      show Place.val inp.C (.inr w') (a j) ≤ _
      have hvd : Place.val inp.C (.inr w') (a j) =
          Place.val inp.C (.inr w') (w j) / Place.val inp.C (.inr w') (algebraMap ℚ[X] (FF inp.C) δ) := by
        rw [ha]; simp only [Place.val]; rw [map_div₀, map_div₀]
      rw [hvd, div_le_iff₀ (zero_lt_iff.2 (hvne _ _ hδF0))]
      have hδv : Place.val inp.C (.inr w') (algebraMap ℚ[X] (FF inp.C) δ) =
          WithZero.exp (-(-WithZero.log (Place.val inp.C (.inr w') (algebraMap ℚ[X] (FF inp.C) δ)))) := by
        rw [neg_neg, WithZero.exp_log (hvne _ _ hδF0)]
      rw [hδv, ← WithZero.exp_add]
      exact h.trans_eq (congrArg WithZero.exp ((fun a b : ℤ => by ring : ∀ a b : ℤ, -(a + -b) = -a + -(-b)) _ _))
  -- some `a j` is nonzero
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum0 (Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  obtain ⟨j0, ha0⟩ := hex
  have hCLK : ∀ P, Risch.GC.K.Place.val inp.C P (a j0) ≤ WithZero.exp (-D P) := fun P => by
    rw [Risch.K0.Wrap.placeVal_eq]; exact hCL P j0
  exact ⟨a j0, ha0, hCLK⟩

/-- **The descent core on class P.** -/
theorem principal_descent_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (D : Risch.GC.K.Divisor inp.C)
    (hL : ∀ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C), a ∈ Risch.GC.K.LSpace inp.C E → a ≠ 0 →
      0 ≤ degP inp.C E)
    (hdeg : degP inp.C D = 0) (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) → (q.φ u).order = 0) :
    ∃ a : FF inp.C, Risch.GC.K.PrincipalRel inp.C D 0 a := by
  classical
  obtain ⟨a0, ha0, hCLK⟩ := exists_mem_L_P hC R D u hu hord hunseen
  refine ⟨a0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  refine le_antisymm (hCLK P) ?_
  by_contra hlt
  push Not at hlt
  have hvneK : Risch.GC.K.Place.val inp.C P a0 ≠ 0 := by
    rcases P with v | w
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha0
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  have hlt' : Risch.GC.K.Place.val inp.C P a0 ≤ WithZero.exp (-D P - 1) := by
    rw [← WithZero.exp_log hvneK] at hlt ⊢
    rw [WithZero.exp_lt_exp] at hlt
    rw [WithZero.exp_le_exp]; omega
  have hmem : a0 ∈ Risch.GC.K.LSpace inp.C (-D - Finsupp.single P 1) := by
    intro P'
    by_cases hP : P' = P
    · subst hP; simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
        Finsupp.single_eq_same]; exact hlt'
    · simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply]
      rw [Finsupp.single_apply, if_neg (Ne.symm hP), sub_zero]
      exact hCLK P'
  have hnn := hL _ _ hmem ha0
  rw [sub_eq_add_neg, degP_add, degP_neg, degP_neg, degP_single, hdeg, one_mul] at hnn
  have := cntP_pos inp.C P
  omega

/-- **Degree `0` from Trager's `u`** (option (b), §2.28.25): `u` and `u⁻¹` give nonzero elements of `L(−D)` and
`L(D)`, so `degP D ≤ 0 ≤ degP D`. -/
theorem degP_eq_zero_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (D : Risch.GC.K.Divisor inp.C)
    (hL : ∀ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C), a ∈ Risch.GC.K.LSpace inp.C E → a ≠ 0 →
      0 ≤ degP inp.C E)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) → (q.φ u).order = 0) :
    degP inp.C D = 0 := by
  obtain ⟨a, ha0, ha⟩ := exists_mem_L_P hC R D u hu hord hunseen
  have hinv : ∀ q : DPlace Ck L, (q.φ u⁻¹).order = -(q.φ u).order := fun q => by
    have h0 : q.φ u ≠ 0 := (_root_.map_ne_zero _).2 hu
    have := HahnSeries.order_mul (inv_ne_zero h0) h0
    rw [inv_mul_cancel₀ h0, HahnSeries.order_one, ← map_inv₀] at this
    omega
  obtain ⟨b, hb0, hb⟩ := exists_mem_L_P hC R (-D) u⁻¹ (inv_ne_zero hu)
    (fun q P e he => by
      rw [hinv, hord q P e he]
      change -((e : ℤ) * D P) = (e : ℤ) * -(D P)
      ring)
    (fun q hq => by rw [hinv, hunseen q hq, neg_zero])
  have h1 := hL (-D) a (fun P => ha P) ha0
  have h2 := hL D b (fun P => by have := hb P; rwa [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at this) hb0
  rw [degP_neg] at h1
  omega

end Risch.AlgC.M4.P7
