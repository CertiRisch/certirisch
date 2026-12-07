import Risch.AlgC.M3.ConstInf3
import Risch.AlgC.M3.DescFin3
import Risch.AlgC.M2.RB.DescKMain

/-!
# ADR 0060 stage S3: M2-S25K's core on K1 (`principal_descentK_core3`, for `torsion_of_elementary3`)

Milestone 2's proof with its K1 pieces: `coord_poly3`, `cl_finK3`, `cl_infK3` (several places at infinity),
`const_of_noPoles3`, `dplace_surjK3`. Cyclic-specific through those pieces at infinity.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M3

section Main

/-- **The core of M2-S25K on K1** (`kumSqf` in place of `superM1`: the CL steps `cl_finK3`, `cl_infK3`, the
places `dplace_surjK3`, polynomial coordinates `coord_poly3`, and `const_of_noPoles3`). -/
theorem principal_descentK_core3 {inp : AlgInput} (hS : kumSqf inp.C = true)
    (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (D : Risch.GC.K.Divisor (inp.C.baseChange K))
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q Q e → (q.φ u).order = (e : ℤ) * D Q)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = 0) → (q.φ u).order = 0) :
    ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange K) D 0 a := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨δ, hδ0, hδ⟩ := exists_deltaK D
  set δF := algebraMap K[X] (FF (inp.C.baseChange K)) δ with hδF
  have hδF0 : δF ≠ 0 := fun h0 => hδ0 (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hEδ : embRK K R τ δF ≠ 0 := (_root_.map_ne_zero _).2 hδF0
  have hvne : ∀ (P : Risch.GC.K.Place (inp.C.baseChange K)) (a : FF (inp.C.baseChange K)), a ≠ 0 →
      Risch.GC.K.Place.val (inp.C.baseChange K) P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hDO : ∀ (q : DPlace Ck L) (P : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q P e → ∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = (e : ℤ) * (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) P a)) :=
    fun q P e hD a ha => hD.2 a _ ha (by rw [neg_neg, WithZero.exp_log (hvne P a ha)])
  have hφu : ∀ q : DPlace Ck L, q.φ u ≠ 0 := fun q => (_root_.map_ne_zero _).2 hu
  -- `z = δ·u` has order `≥ 0` wherever `x` has
  set z := embRK K R τ δF * u with hz
  have hzo : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order := by
    intro q hx
    have hφδ : q.φ (embRK K R τ δF) ≠ 0 := (_root_.map_ne_zero _).2 hEδ
    rw [hz, map_mul, HahnSeries.order_mul hφδ (hφu q)]
    by_cases hseen : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_overK K R τ q hseen
      rcases P with v | w
      · rw [hDO q _ e hD δF hδF0, hord q _ e hD]
        have h1 := hδ v
        rw [← WithZero.exp_log (hvne _ δF hδF0), WithZero.exp_le_exp] at h1
        have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
        nlinarith
      · exfalso
        obtain ⟨e', he', hxo⟩ := neg_order_of_DOverK_inf K R τ q w hD
        have hx0 : q.φ R.x ≠ 0 := by
          intro h0; rw [h0, HahnSeries.orderTop_zero] at hxo; exact WithTop.top_ne_coe hxo
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, WithTop.coe_inj] at hxo
        omega
    · push Not at hseen
      rw [hseen δF hδF0, hunseen q hseen, add_zero]
  obtain ⟨b, hb⟩ := coord_poly3 hS R z hzo
  obtain ⟨r, β, hβ, c, hdec⟩ := exists_decompK K R τ b
  set w : Fin r → FF (inp.C.baseChange K) := fun j => ∑ k : Fin inp.C.n, algebraMap (RatFunc K)
      (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ) with hw
  set a : Fin r → FF (inp.C.baseChange K) := fun j => w j / δF with ha
  have hzw : z = ∑ j, algebraMap Ck L (β j) * embRK K R τ (w j) := by rw [hb, hdec]
  have hua : u = ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) := by
    have : u = z / embRK K R τ δF := by rw [hz]; field_simp
    rw [this, hzw, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) ≠ 0 := hua ▸ hu
  have hz0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (w j) ≠ 0 := by
    rw [← hzw, hz]; exact mul_ne_zero hEδ hu
  -- CL at every place
  have hCL : ∀ P j, Risch.GC.K.Place.val (inp.C.baseChange K) P (a j) ≤ WithZero.exp (-D P) := by
    intro P
    rcases P with v | w'
    · exact cl_finK3 K hS R τ v β hβ a (D (.inl v)) hsum0 fun q e hD => by
        rw [← hua, hord q _ e hD]
    · intro j
      set jδ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF) with hjδ
      have h := cl_infK3 K hS R τ w' β hβ c (D (.inr w') + jδ) hz0 (fun q e hD => by
        show (e : ℤ) * _ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (w j))).order
        rw [← hzw, hz, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hEδ) (hφu q),
          hDO q _ e hD δF hδF0, hord q _ e hD]
        rw [← hjδ]; ring_nf; exact le_refl _) j
      replace h : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j) ≤
          WithZero.exp (-(D (.inr w') + jδ)) := h
      show Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j / δF) ≤ _
      have hvd : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j / δF) =
          Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j) /
            Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF := by
        simp only [Risch.GC.K.Place.val]; rw [map_div₀, map_div₀]
      rw [hvd, div_le_iff₀ (zero_lt_iff.2 (hvne _ δF hδF0))]
      have hδv : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF = WithZero.exp (-jδ) := by
        rw [hjδ, neg_neg, WithZero.exp_log (hvne _ δF hδF0)]
      rw [hδv, ← WithZero.exp_add]
      convert h using 2; ring
  -- some `a j` is nonzero
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum0 (Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  obtain ⟨j0, ha0⟩ := hex
  -- `a/u` has no poles, so it is a constant
  have hEa : embRK K R τ (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
  set t := embRK K R τ (a j0) / u with ht
  have ht0 : t ≠ 0 := div_ne_zero hEa hu
  have htu : ∀ q : DPlace Ck L, (q.φ (embRK K R τ (a j0))).order = (q.φ t).order + (q.φ u).order := by
    intro q
    have : embRK K R τ (a j0) = t * u := by rw [ht]; field_simp
    rw [this, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 ht0) (hφu q)]
  have hnn : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order := by
    intro q
    have h1 := htu q
    by_cases hseen : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_overK K R τ q hseen
      rw [hDO q P e hD _ ha0, hord q P e hD] at h1
      have h2 := hCL P j0
      rw [← WithZero.exp_log (hvne _ _ ha0), WithZero.exp_le_exp] at h2
      have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
      nlinarith
    · push Not at hseen
      rw [hseen _ ha0, hunseen q hseen] at h1
      omega
  obtain ⟨cst, hcst⟩ := const_of_noPoles3 hS R t hnn
  have ht_ord : ∀ q : DPlace Ck L, (q.φ t).order = 0 := by
    intro q; rw [hcst, q.φ_C, HahnSeries.order_C]
  refine ⟨a j0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨q, e, hD⟩ := dplace_surjK3 K hS R τ P
  have h1 := htu q
  rw [hDO q P e hD _ ha0, hord q P e hD, ht_ord q, zero_add] at h1
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have h2 : -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) P (a j0)) = D P := by
    have := mul_left_cancel₀ (show (e : ℤ) ≠ 0 by omega) h1
    exact this
  rw [← WithZero.exp_log (hvne _ _ ha0), ← h2, neg_neg]


end Main

end Risch.AlgC.M3
