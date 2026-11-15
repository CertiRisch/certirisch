import Risch.JacK.F8Fn
import Risch.JacK.MumOrder
import Risch.JacK.CantorMap

/-!
# ADR 0027 K6 (F8): the reduction homomorphism gives the disc pattern

`f8_core`: over a field `K` with `τ : K →+* ℚ_p`, for `D` with a `ℤ_p`-model reducing to `D̄` and
`m` with `citer m D̄ = 0` over `F_p` (`ordMod`'s answer), the pair `X = cnsmul D m` satisfies the
disc pattern `K1Pattern` through `σ = ι ∘ τ`.

* char 0: `exists_psi` (`ψ` with orders `m·D + ιX`), then `exists_spec_fn` (its reduction has the
  specialized orders);
* over `k = 𝓀[𝕂]`: F6's function for `m·D̄` (`exists_fn_of_citer`), then `pattern_of_spec`;
* `k1pattern_of_spec`: from the pattern of the specialization to `K1Pattern`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "ι" => algebraMap ℚ_[p] (PadicAlgCl p)
local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

section Helpers

/-- The disc of an integral `c`. -/
lemma disc_iff {α c : 𝕂} (hc : ‖c‖ ≤ 1) : ‖α - c‖ < 1 ↔ ‖α‖ ≤ 1 ∧ rd α = rd c := by
  constructor
  · intro h
    have hα : ‖α‖ ≤ 1 := by
      rw [show α = (α - c) + c by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hc)
    exact ⟨hα, (rd_eq_iff hα hc).2 h⟩
  · rintro ⟨hα, h⟩; exact (rd_eq_iff hα hc).1 h

/-- A model with the same degree as its reduction has a unit leading coefficient: its roots are
integral. -/
lemma norm_le_one_of_root_red {F : ℤ_[p][X]} (hdeg : (F.map red).natDegree = F.natDegree)
    (hF : F.map red ≠ 0) {α : 𝕂} (hα : (F.map ψ).eval α = 0) : ‖α‖ ≤ 1 := by
  have hlc : red F.leadingCoeff ≠ 0 := by
    have h1 : (F.map red).leadingCoeff = red F.leadingCoeff := by
      rw [leadingCoeff, hdeg, coeff_map]; rfl
    rw [← h1]; exact leadingCoeff_ne_zero.2 hF
  have hu : IsUnit F.leadingCoeff := by
    by_contra hnu
    apply hlc
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal _).2 hnu
  set G := C (↑hu.unit⁻¹ : ℤ_[p]) * F
  have hG : G.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by simp)
  refine Unram.norm_le_one_of_root_monic hG ?_
  rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, hα, mul_zero]

/-- **Good reduction gives separability over `ℚ̄_p`.** -/
lemma sep_psi_of_sep_red {F : ℤ_[p][X]} (hdeg : (F.map red).natDegree = F.natDegree)
    (hsep : (F.map red).Separable) : (F.map ψ).Separable := by
  have hF0 : F.map red ≠ 0 := fun h => by
    rw [h] at hsep; exact not_separable_zero hsep
  classical
  rw [Polynomial.separable_def]
  by_contra hc
  have hF : F.map ψ ≠ 0 := fun h => hF0 (by
    have : F = 0 := (Polynomial.map_eq_zero_iff psi_injective).1 h
    rw [this, Polynomial.map_zero])
  have hg : ¬ IsUnit (EuclideanDomain.gcd (F.map ψ) (derivative (F.map ψ))) := fun h =>
    hc (EuclideanDomain.gcd_isUnit_iff.1 h)
  have hg0 : EuclideanDomain.gcd (F.map ψ) (derivative (F.map ψ)) ≠ 0 := fun h =>
    hF ((EuclideanDomain.gcd_eq_zero_iff.1 h).1)
  have hdeg0 : (EuclideanDomain.gcd (F.map ψ) (derivative (F.map ψ))).degree ≠ 0 := by
    intro h0
    exact hg (isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg0
  have h1 : (F.map ψ).eval α = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hα
  have h2 : (derivative (F.map ψ)).eval α = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hα
  have hα1 := norm_le_one_of_root_red hdeg hF0 h1
  have r1 := Unram.rd_eval_map_psi F hα1
  have r2 := Unram.rd_eval_map_psi (derivative F) hα1
  rw [h1, (rd_eq_zero_iff (by simp)).2 (by simp)] at r1
  rw [← Polynomial.derivative_map, h2, (rd_eq_zero_iff (by simp)).2 (by simp),
    ← Polynomial.derivative_map, ← Polynomial.derivative_map] at r2
  have := (hsep.map (f := zmodK)).aeval_derivative_ne_zero (x := rd α)
    (by simpa [aeval_def] using r1.symm)
  exact this (by simpa [aeval_def] using r2.symm)

lemma monic_of_map_monic {Q : ℤ_[p][X]} (h : (Q.map ιz).Monic) : Q.Monic := by
  have hinj : Function.Injective ιz := fun a b h => PadicInt.coe_inj.1 h
  rw [Monic, ← (map_eq_one_iff ιz hinj), ← leadingCoeff_map_of_injective hinj]
  exact h

/-- **Divisibility descends to a monic model.** -/
lemma dvd_of_map_dvd {U Q : ℤ_[p][X]} (hU : U.Monic) (h : U.map ιz ∣ Q.map ιz) : U ∣ Q := by
  have hinj : Function.Injective ιz := fun a b h => PadicInt.coe_inj.1 h
  rw [← modByMonic_eq_zero_iff_dvd hU]
  apply (Polynomial.map_injective ιz hinj)
  rw [map_modByMonic ιz hU, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hU.map ιz)]
  exact h

lemma specMS_nsmul (m : ℕ) (Z : Multiset (𝕂 × 𝕂)) : specMS (m • Z) = m • specMS Z := by
  induction m with
  | zero => simp [specMS]
  | succ m ih => rw [succ_nsmul, specMS_add, ih, succ_nsmul]

open Classical in
/-- **The specialization of an integral pair is its reduction** (`mpDivK` counts). -/
lemma spec_ptsK {Du Dv : ℤ_[p][X]} (hU : Du.Monic) (ξ η : 𝓀[𝕂]) :
    (specMS (Mum.ptsK (Du.map ψ) (Dv.map ψ))).count (ξ, η) =
      Mum.mpDivK (redK Du) (redK Dv) ξ η := by
  have hUr : Du.map red ≠ 0 := (hU.map red).ne_zero
  rw [← specCount_eq_count, specCount, Mum.ptsK, Multiset.filter_map, Multiset.card_map]
  have hint : ∀ α ∈ (Du.map ψ).roots, ‖α‖ ≤ 1 := fun α hα =>
    Unram.norm_le_one_of_root_monic hU ((mem_roots (hU.map ψ).ne_zero).1 hα)
  have hv : ∀ α ∈ (Du.map ψ).roots, ‖α‖ ≤ 1 → rd ((Dv.map ψ).eval α) = (redK Dv).eval (rd α) :=
    fun α _ h1 => Unram.rd_eval_map_psi Dv h1
  unfold Mum.mpDivK
  by_cases hvη : (redK Dv).eval ξ = η
  · rw [rootMult_red_eq hUr ξ]
    have e : ((Du.map ψ).roots.filter ((fun s : 𝕂 × 𝕂 => ‖s.1‖ ≤ 1 ∧ rd s.1 = ξ ∧ rd s.2 = η) ∘
        fun α => (α, (Dv.map ψ).eval α))) = (Du.map ψ).roots.filter fun γ => ‖γ‖ ≤ 1 ∧ rd γ = ξ := by
      refine Multiset.filter_congr fun α hα => ?_
      simp only [Function.comp_apply]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rw [hv α hα h1, h2, hvη]⟩
    rw [e]
    split_ifs with hc
    · rfl
    · rw [← rootMult_red_eq hUr ξ]
      exact rootMultiplicity_eq_zero fun h0 => hc ⟨h0, hvη⟩
  · rw [if_neg fun h => hvη h.2, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro α hα ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [hv α hα h1, h2] at h3
    exact hvη h3

/-- `cnsmul` stays valid and reduced. -/
lemma cnsmul_valid {K : Type} [Field K] [DecidableEq K] {g : ℕ} {P : Poly K}
    (hP : (tp P).natDegree = 2 * g + 1) {D : MP K} (hD : D.Valid P) (n : ℕ) :
    (cnsmul g P D n).Valid P ∧ (cnsmul g P D n).u.natDegree ≤ g := by
  unfold cnsmul
  induction (Nat.bits n) with
  | nil => exact ⟨zero_valid P, by simp [MP.zero]⟩
  | cons b l ih =>
    simp only [List.foldr_cons]
    have h2 := cadd_valid hP ih.1 ih.1
    cases b
    · exact h2
    · exact cadd_valid hP h2.1 hD

open Classical in
lemma count_spec_ptsK (u w : 𝕂[X]) (ξ η : 𝓀[𝕂]) :
    (specMS (Mum.ptsK u w)).count (ξ, η) =
      (u.roots.filter fun α => ‖α‖ ≤ 1 ∧ rd α = ξ ∧ rd (w.eval α) = η).card := by
  rw [← specCount_eq_count, specCount, Mum.ptsK, Multiset.filter_map, Multiset.card_map]
  rfl

open Classical in
/-- **From the specialization's pattern to `K1Pattern`.** -/
theorem k1pattern_of_spec {F : ℤ_[p][X]} {u v : 𝕂[X]} (hu : u ≠ 0) (hdvd : u ∣ F.map ψ - v ^ 2)
    (hsym : ∀ ξ η : 𝓀[𝕂], η ^ 2 = (redK F).eval ξ →
      (specMS (Mum.ptsK u (-v))).count (ξ, η) = (specMS (Mum.ptsK u (-v))).count (ξ, -η))
    (hev : ∀ ξ : 𝓀[𝕂], (redK F).eval ξ = 0 → Even ((specMS (Mum.ptsK u (-v))).count (ξ, 0))) :
    K1Pattern (F.map ψ) u v := by
  intro c hc yc hyc
  obtain ⟨hy1, hξη⟩ := rd_sq_of_curve (f := F) hc hyc
  have hvα : ∀ α ∈ u.roots, v.eval α ^ 2 = (F.map ψ).eval α := fun α hα => by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ((mem_roots hu).1 hα)
    rw [eval_sub, eval_pow, sub_eq_zero] at this
    exact this.symm
  -- `‖v(α) − y‖ < 1 ↔ rd(−v(α)) = −rd y`
  have hnear : ∀ α ∈ u.roots, ‖α‖ ≤ 1 → ∀ y : 𝕂, ‖y‖ ≤ 1 →
      (‖v.eval α - y‖ < 1 ↔ rd ((-v).eval α) = -rd y) := by
    intro α hα h1 y hy
    have hv1 := (rd_sq_of_curve (f := F) h1 (hvα α hα)).1
    rw [eval_neg, rd_neg hv1, neg_inj, rd_eq_iff hv1 hy]
  constructor
  · intro hlt
    have hη : rd yc = 0 := (rd_eq_zero_iff hy1).2 hlt
    have hW : (redK F).eval (rd c) = 0 := by rw [← hξη, hη]; ring
    have := hev (rd c) hW
    rw [count_spec_ptsK] at this
    convert this using 2
    refine Multiset.filter_congr fun α hα => ?_
    rw [disc_iff hc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      obtain ⟨hv1, hvsq⟩ := rd_sq_of_curve (f := F) h1 (hvα α hα)
      rw [h2, hW] at hvsq
      have : rd (v.eval α) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hvsq
      rw [eval_neg, rd_neg hv1, this, neg_zero]
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · intro heq
    have hyn : ‖-yc‖ ≤ 1 := by rw [norm_neg]; exact hy1
    have e1 : (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α - yc‖ < 1) =
        u.roots.filter fun α => ‖α‖ ≤ 1 ∧ rd α = rd c ∧ rd ((-v).eval α) = -rd yc := by
      refine Multiset.filter_congr fun α hα => ?_
      rw [disc_iff hc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, (hnear α hα h1 yc hy1).1 h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, (hnear α hα h1 yc hy1).2 h3⟩
    have e2 : (u.roots.filter fun α => ‖α - c‖ < 1 ∧ ‖v.eval α + yc‖ < 1) =
        u.roots.filter fun α => ‖α‖ ≤ 1 ∧ rd α = rd c ∧ rd ((-v).eval α) = rd yc := by
      refine Multiset.filter_congr fun α hα => ?_
      rw [disc_iff hc, show v.eval α + yc = v.eval α - (-yc) by ring]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := (hnear α hα h1 (-yc) hyn).1 h3
        rw [rd_neg hy1, neg_neg] at this
        exact ⟨h1, h2, this⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, (hnear α hα h1 (-yc) hyn).2 ?_⟩
        rw [rd_neg hy1, neg_neg]; exact h3
    rw [e1, e2, ← count_spec_ptsK, ← count_spec_ptsK]
    exact (hsym (rd c) (rd yc) hξη).symm

end Helpers

end Risch.JacK
