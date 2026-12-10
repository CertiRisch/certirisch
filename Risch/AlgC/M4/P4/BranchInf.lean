import Risch.AlgC.M4.P4.Branch
import Risch.AlgC.M4.InfDeg

/-!
# ADR 0062 P4, L3: the branches of a class P curve at infinity

On class P, `infExp = 1` and the curve at infinity is `F̃(t, Y) = tⁿ·F(1/t, Y/t)` (`atInf_eval`), with `F̃(0, Y) = topF(Y)`
squarefree (H2). Each of `topF`'s `n` roots `β` lifts (Hensel) to `Y_β(t)`, giving the place `x ↦ t⁻¹`, `y ↦ t⁻¹·Y_β(t)`.
-/

open Polynomial

namespace Risch.AlgC.M4.P4

open Risch.GC Risch.GCInt Risch.Hyp

section Recip

variable {A : Type} [Field A] [Algebra ℚ A]

/-- `t^k·a(1/t) = Σ_{j ≤ k} a_{k−j} tʲ` for `deg a ≤ k`. -/
theorem recip_eval (a : ℚ[X]) (k : ℕ) (ha : a.natDegree ≤ k) (t : A) (ht : t ≠ 0) :
    (∑ j ∈ Finset.range (k + 1), C (a.coeff (k - j)) * X ^ j).eval₂ (algebraMap ℚ A) t =
      t ^ k * a.eval₂ (algebraMap ℚ A) t⁻¹ := by
  rw [eval₂_eq_sum_range' (algebraMap ℚ A) (n := k + 1) (by omega) (p := a), Finset.mul_sum, eval₂_finsetSum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  rw [show k + 1 - 1 - j = k - j by omega, inv_pow, show k - (k - j) = j by omega, pow_sub₀ t ht (by omega)]
  ring

/-- **`F̃(t, Y) = tⁿ·F(1/t, Y/t)`** when `infExp = 1`. -/
theorem atInf_eval (C : Curve) (hv : C.low.length = C.n) (hE : C.infExp = 1) (t Y : A) (ht : t ≠ 0) :
    C.atInf.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ A) t) Y =
      t ^ C.n * C.toPoly.eval₂ (eval₂RingHom (algebraMap ℚ A) t⁻¹) (Y * t⁻¹) := by
  have hvI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf]
  have hnI : C.atInf.n = C.n := rfl
  rw [eval₂_eq_sum_range' _ (n := C.n + 1) (by rw [Risch.GC.K.natDegree_curve _ hvI, hnI]; omega),
    eval₂_eq_sum_range' _ (n := C.n + 1) (by rw [Risch.GC.K.natDegree_curve _ hv]; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Risch.GC.K.coeff_toPoly_curve _ hvI, Risch.GC.K.coeff_toPoly_curve _ hv, hnI]
  by_cases hjn : j = C.n
  · subst hjn
    simp only [↓reduceIte, map_one, one_mul, mul_pow, inv_pow]
    field_simp
  · simp only [hjn, ↓reduceIte, coe_eval₂RingHom]
    have hjl : j < C.n := by omega
    rw [lget, Risch.GC.K.atInf_low C j hjl, hE, mul_one, Risch.GC.K.toPoly_recip,
      recip_eval _ _ (by have := Risch.GC.K.natDegree_le_infExp C j hjl; rwa [hE, mul_one] at this) t ht, lget]
    rw [mul_pow, inv_pow]
    have h2 : t ^ C.n = t ^ (C.n - j) * t ^ j := by rw [← pow_add, Nat.sub_add_cancel hjl.le]
    rw [h2]
    field_simp

end Recip

/-! ### The embeddings at infinity -/

section Inf

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `topF` over `ℚ` has degree `n` (coefficient `1` at `n`). -/
theorem topF_natDegree (C : Curve) (hv : C.low.length = C.n) : (topF C.n C.toPoly).natDegree = C.n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_) ?_
  · rw [coeff_topF, if_neg (by norm_cast at hi; omega)]
  · rw [coeff_topF, if_pos (by omega), Risch.GC.K.coeff_toPoly_curve _ hv, if_pos rfl, Nat.sub_self, coeff_one_zero]
    exact one_ne_zero

theorem eval₂_at_zero_eq (P : ℚ[X][X]) (β : Ck) :
    P.eval₂ (eval₂RingHom (algebraMap ℚ Ck) 0) β = ((P.map (evalRingHom 0)).map (algebraMap ℚ Ck)).eval β := by
  rw [eval_map, eval₂_map]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [coe_eval₂RingHom, ← coeff_zero_eq_eval_zero, eval₂_at_zero]

theorem lsub_one_expand_inv :
    (lsub (1 : Ck) one_ne_zero 1 one_pos).comp (expand _ (isTransc_inv (C := Ck))) = expand _ isTransc_inv := by
  refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
  · rw [RingHom.comp_apply, Risch.Hyp.expand_C, ← Risch.GCInt.C_eq_algebraMap, HahnSeries.C_apply, lsub_single]; simp
  · rw [RingHom.comp_apply, Risch.Hyp.expand_X, ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, lsub_single]
    simp

variable {inp : Risch.GCInt.GInput} {L : Type} [Field L] [Differential L] [Algebra Ck L] [CharZero L]
  (G : GReal inp Ck L)

/-- **L3 (a place at infinity).** A root `β` of `topF` gives the place `x ↦ t⁻¹`, `y ↦ t⁻¹·Y_β(t)`. -/
theorem exists_place_inf (hC : ClassP inp.C) (β : Ck)
    (hβ : ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β) :
    ∃ p : DPlace Ck L, p.φ G.x = T⁻¹ ∧ (p.φ G.y).coeff (-1) = β := by
  obtain ⟨⟨hn, hv, hsh⟩, h2, -⟩ := hC
  have hE := infExp_eq_one inp.C ⟨hn, hv, hsh⟩ h2
  have h0 := atInf_eval_zero inp.C ⟨hn, hv, hsh⟩ hE
  have hd : ((derivative (topF inp.C.n inp.C.toPoly)).map (algebraMap ℚ Ck)).eval β ≠ 0 := by
    have := (h2.map (f := algebraMap ℚ Ck)).aeval_derivative_ne_zero (x := β) (by
      rw [coe_aeval_eq_eval]; exact hβ)
    rwa [coe_aeval_eq_eval, derivative_map] at this
  obtain ⟨Z, hZ0, hZ⟩ := exists_hensel_lift inp.C.atInf.toPoly 0 β
    (by rw [eval₂_at_zero_eq, h0]; exact hβ)
    (by rw [eval₂_at_zero_eq, ← derivative_map, h0]; exact hd)
  rw [map_zero, zero_add, atInf_eval inp.C hv hE T _ T_ne_zero] at hZ
  have hy := (mul_eq_zero.1 hZ).resolve_left (pow_ne_zero _ T_ne_zero)
  refine ⟨G.placeOf _ isTransc_inv _ hy, G.placeOf_x _ _ _ _, ?_⟩
  rw [G.placeOf_y, ← pow_one (T⁻¹ : LaurentSeries Ck), T_inv_pow_eq, show (-1 : ℤ) = 0 + -((1 : ℕ) : ℤ) by simp,
    HahnSeries.coeff_mul_single_add, mul_one, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]

/-- **L3. `n` distinct embeddings over `x ↦ t⁻¹`**, pole-free at any `w` pole-free at every place. -/
theorem embOver_inf (hC : ClassP inp.C) (w : L) (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    G.EmbOver (G.τinf 1 one_pos) w := by
  classical
  have hv : inp.C.low.length = inp.C.n := hC.1.2.1
  set τ := (topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)
  have hsep : τ.Separable := hC.2.1.map
  set Rt := τ.roots.toFinset
  have hRc : Rt.card = inp.C.n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, topF_natDegree inp.C hv]
  have hP : ∀ β : Rt, ∃ p : DPlace Ck L, p.φ G.x = T⁻¹ ∧ (p.φ G.y).coeff (-1) = β.1 := fun β =>
    exists_place_inf G hC β.1 ((mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 β.2))
  choose P hPx hPy using hP
  let eqv : Rt ≃ Fin inp.C.n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRc])
  refine ⟨fun i => (P (eqv.symm i)).φ, fun i j hij => ?_, fun i => ?_, fun i => hw _⟩
  · have hy := RingHom.congr_fun hij G.y
    simp only at hy
    exact eqv.symm.injective (Subtype.ext (by rw [← hPy, ← hPy, hy]))
  · rw [GReal.τinf, ← RingHom.comp_assoc, lsub_one_expand_inv, DPlace.φ_comp_Kx G _ isTransc_inv (hPx _)]

include G in
/-- **L4. On class P, a `w` pole-free at every place is a constant.** -/
theorem p_complete (hC : ClassP inp.C) (w : L) (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    w ∈ (algebraMap Ck L).range :=
  Risch.GCInt.GReal.mem_range_of_embeddings G w (fun α => ⟨_, _, embOver_fin G hC α w fun p _ => hw p⟩) ⟨1, one_pos, embOver_inf G hC w hw⟩

end Inf

/-! ### P4-S4: residue-free Liouville on class P -/

section S4

open scoped Differential

/-- **P4-S4 (signed off 2026-12-10, §2.24).** On class P, if every residue of `g dx` is `0`, then `g` has an elementary
integral (new constants allowed) iff it has an antiderivative in `L`. As milestone 1's `elementary_iff_of_residueFree`,
with completeness (`p_complete`) from the branches over every `α` and at infinity. -/
theorem elementary_iff_of_residueFree_P {inp : AlgInput} (hC : ClassP inp.C)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  constructor
  · intro he
    have hcomplete : ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, True → (p.φ w).order = 0) → w′ = 0 := by
      intro w _ hord
      obtain ⟨γ, rfl⟩ := p_complete (toGP R hC) hC w fun p => Or.inr (by rw [hord p trivial])
      exact R.const γ
    exact residueFree_of_family (fun _ => True) R.const R.constants hcomplete (fun p _ => h0 p) he
  · rintro ⟨v, hv⟩
    exact (Risch.hasElementaryIntegral_of_eq_deriv hv).anyConstants

end S4

end Risch.AlgC.M4.P4
