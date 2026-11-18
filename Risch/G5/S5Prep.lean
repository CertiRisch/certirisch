import Risch.G5.PolySmall

/-!
# ADR 0038 P4, part 18: small facts for Lemma S′'s assembly

* `val_rat_eq_one`: a valuation `≤ 1` on `ℚ` is `1` on `ℚˣ`; at finite places (`val_inl_ratCast`).
* `le_exp_neg_one`: in `ℤᵐ⁰`, `a < 1 ⇒ a ≤ exp (−1)`.
* `pInt_of_norm`, `pZero_of_norm`: the converses of `norm_rat_le_one_of_pInt` and of `pZero`'s norm.
* `ratPt_eq`: the base point lies on the curve.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

lemma val_rat_eq_one {F : Type*} [Field F] (V : Valuation F (WithZero (Multiplicative ℤ)))
    (ρ : ℚ →+* F) (h : ∀ r : ℚ, V (ρ r) ≤ 1) (q : ℚ) (hq : q ≠ 0) : V (ρ q) = 1 := by
  refine le_antisymm (h q) ?_
  have h1 : V (ρ q) * V (ρ q⁻¹) = 1 := by
    rw [← map_mul, ← map_mul ρ, mul_inv_cancel₀ hq, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
    _ ≤ V (ρ q) * 1 := mul_le_mul_right (h _) _
    _ = _ := mul_one _

lemma le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ WithZero.exp (-1) := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_le
  · rw [← WithZero.exp_log ha, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    omega

section
variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma ratCast_eq_algebraMap (q : ℚ) :
    ((q : ℚ) : FF C) = algebraMap (RatFunc ℚ) (FF C) (RatFunc.C q) :=
  (map_ratCast ((algebraMap (RatFunc ℚ) (FF C)).comp RatFunc.C) q).symm

lemma val_inl_ratCast (v : HeightOneSpectrum (OC C)) (q : ℚ) (hq : q ≠ 0) :
    Place.val C (.inl v) (algebraMap (RatFunc ℚ) (FF C) (RatFunc.C q)) = 1 := by
  set ρ : ℚ →+* FF C := (algebraMap (RatFunc ℚ) (FF C)).comp RatFunc.C
  change v.valuation (FF C) (ρ q) = 1
  refine val_rat_eq_one _ ρ (fun r => ?_) q hq
  have : ρ r = algebraMap (OC C) (FF C) (algebraMap ℚ[X] (OC C) (Polynomial.C r)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C),
      RatFunc.algebraMap_C]
    rfl
  rw [this]; exact v.valuation_le_one _

lemma val_inr_ratCast (w : InfPlace C) (q : ℚ) (hq : q ≠ 0) :
    Place.val C (.inr w) (algebraMap (RatFunc ℚ) (FF C) (RatFunc.C q)) = 1 := by
  rw [← ratCast_eq_algebraMap, ← vInf_apply]; exact vInf_ratCast C w q hq

/-- `x − c` as an element of `OC`. -/
lemma xF_sub_eq (c : ℚ) : xF C - algebraMap (RatFunc ℚ) (FF C) (RatFunc.C c) =
    algebraMap (OC C) (FF C) (algebraMap ℚ[X] (OC C) (X - Polynomial.C c)) := by
  rw [← IsScalarTower.algebraMap_apply ℚ[X] (OC C) (FF C),
    IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_sub]
  rfl

lemma xF_sub_eq' (c : ℚ) : xF C - algebraMap (RatFunc ℚ) (FF C) (RatFunc.C c) =
    algebraMap ℚ[X] (FF C) (X - Polynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C), map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_sub]
  rfl

end

/-- **The base point lies on the curve.** -/
lemma ratPt_eq {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {π : PQ} {w : PlaceW}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))] {ε : FF C →+* LaurentSeries (Kμ w.μ)}
    (hε : IsExpansion C w (RingEquiv.refl _) ε) (f : PQ) (hf : superF C = some f)
    (pc : PlaceCheck C B π w) (hd : w.μ.natDegree = 1) :
    (ratPt w).2 ^ C.n = (CPolynomial.toPoly f).eval (ratPt w).1 := by
  have hμ := mu_eq_of_deg_one (monic_of_checkIrrQZ pc.μIrr) hd
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  have h := ys_pow_lift hε f hf pc.e_pos hys (evR w hμ)
  rw [evR_ev, evR_ev, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at h
  have h1 : (ratPt w).1 = (CPolynomial.toPoly w.α).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
    rw [← CPolynomial.eval_toPoly]; rfl
  have h2 : (ratPt w).2 = (CPolynomial.toPoly (lget w.ys 0)).eval (-(w.μ.coeff 0) / w.μ.coeff 1) := by
    rw [← CPolynomial.eval_toPoly]; rfl
  rw [h1, h2]; exact h

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma pInt_of_norm (q : ℚ) (h : ‖((q : ℚ) : ℚ_[p])‖ ≤ 1) : pInt p q = true := by
  simp only [pInt, bne_iff_ne, ne_eq]
  intro hmod
  have hd : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have hcop := q.reduced
    have := Nat.Coprime.coprime_dvd_left (Int.natAbs_dvd_natAbs.2 hn) hcop
    rw [Int.natAbs_natCast] at this
    exact hp.out.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this (by exact_mod_cast hd))
  have hq : ((q : ℚ) : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
  rw [hq, norm_div] at h
  have h1 : ‖(q.num : ℚ_[p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun hlt => hnum ?_)
    exact (Padic.norm_intCast_lt_one_iff).1 hlt
  have h2 : ‖((q.den : ℤ) : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.2 hd
  have h2' : ‖(q.den : ℚ_[p])‖ < 1 := by exact_mod_cast h2
  have hpos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast q.den_nz)
  rw [h1, div_le_one hpos] at h
  linarith

lemma pZero_of_norm (q : ℚ) (h : ‖((q : ℚ) : ℚ_[p])‖ < 1) : pZero p q = true := by
  have hi := pInt_of_norm q h.le
  simp only [pZero, hi, Bool.true_and, beq_iff_eq]
  have hden : ¬ (p : ℤ) ∣ (q.den : ℤ) := by
    simp only [pInt, bne_iff_ne, ne_eq] at hi
    intro hd
    exact hi (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd))
  have hq : ((q : ℚ) : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
  have h1 : ‖((q.den : ℤ) : ℚ_[p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun hlt => hden ?_)
    exact (Padic.norm_intCast_lt_one_iff).1 hlt
  have h1' : ‖(q.den : ℚ_[p])‖ = 1 := by exact_mod_cast h1
  rw [hq, norm_div, h1', div_one] at h
  exact Int.emod_eq_zero_of_dvd (Padic.norm_intCast_lt_one_iff.1 h)

lemma norm_lt_one_of_pZero' (q : ℚ) (h : pZero p q = true) : ‖((q : ℚ) : ℚ_[p])‖ < 1 := by
  rw [← norm_algebraMap_rat (p := p)]; exact norm_lt_one_of_pZero q h

end Padic

end Risch.G5
