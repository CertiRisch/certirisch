import Risch.JacK.MumZero
import Risch.JacK.ResAlgClosed

/-!
# ADR 0027 K6 (F7, F8): specialization of zero multisets

For `Q ∈ ℤ_p[X]` with `Q̄ ≠ 0`, the multiplicity of `ξ` in `Q̄` (over `𝓀[ℚ̄_p]`) is the number of
integral roots of `Q` in `ℚ̄_p` reducing to `ξ` (`rootMult_red_eq`, from `newton_poly`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `Q̄` over the residue field of `ℚ̄_p`. -/
noncomputable abbrev redK (Q : ℤ_[p][X]) : 𝓀[𝕂][X] := (Q.map red).map zmodK

open Classical in
/-- **Multiplicities of the reduction are counts of integral roots.** -/
theorem rootMult_red_eq {Q : ℤ_[p][X]} (hQ : Q.map red ≠ 0) (ξ : 𝓀[𝕂]) :
    rootMultiplicity ξ (redK Q) =
      ((Q.map ψ).roots.filter fun γ => ‖γ‖ ≤ 1 ∧ rd γ = ξ).card := by
  classical
  have hQ0 : Q ≠ 0 := fun h => hQ (by rw [h, Polynomial.map_zero])
  have hQψ : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff psi_injective).2 hQ0
  set κ := (Q.map ψ).leadingCoeff
  have hκ : κ ≠ 0 := leadingCoeff_ne_zero.2 hQψ
  set U := C κ⁻¹ * Q.map ψ
  have hU : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hκ)
  have hcoef : ∀ j, κ * U.coeff j = ψ (Q.coeff j) := fun j => by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul, coeff_map]
  set j0 := (Q.map red).natDegree
  have hj0 : ‖κ * U.coeff j0‖ = 1 := by
    rw [hcoef, norm_algebraMap_zp]
    refine PadicInt.isUnit_iff.1 (isUnit_iff_red.2 ?_)
    have := leadingCoeff_ne_zero.2 hQ
    rwa [leadingCoeff, coeff_map] at this
  have habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1 := fun j hj => by
    rw [hcoef, norm_algebraMap_zp, norm_lt_one_iff_red]
    have := coeff_eq_zero_of_natDegree_lt hj
    rwa [coeff_map] at this
  obtain ⟨-, μ, hμ, hrd⟩ := newton_poly hU (fun j => by rw [hcoef]; exact Unram.norm_psi_le _) hj0 habove
  have hred : redK Q = C μ * finRed U := by
    ext j
    rw [coeff_C_mul, ← hrd j, hcoef, coeff_map, coeff_map, Unram.rd_psi]
  have hroots : U.roots = (Q.map ψ).roots := by rw [roots_C_mul _ (inv_ne_zero hκ)]
  rw [← count_roots, hred, roots_C_mul _ hμ, finRed_roots, Multiset.count_map, finRoots, hroots,
    Multiset.filter_filter]
  congr 1
  exact Multiset.filter_congr fun γ _ => ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

open Classical in
/-- How many points of `Z` (over `ℚ̄_p`) specialize to `(ξ, η)`. -/
noncomputable def specCount (Z : Multiset (𝕂 × 𝕂)) (ξ η : 𝓀[𝕂]) : ℕ :=
  (Z.filter fun s => ‖s.1‖ ≤ 1 ∧ rd s.1 = ξ ∧ rd s.2 = η).card

lemma rd_sq_of_curve {f : ℤ_[p][X]} {γ s : 𝕂} (hγ : ‖γ‖ ≤ 1) (hs : s ^ 2 = (f.map ψ).eval γ) :
    ‖s‖ ≤ 1 ∧ rd s ^ 2 = (redK f).eval (rd γ) := by
  have hint := Unram.intPoly_map_psi f
  have hfγ : ‖(f.map ψ).eval γ‖ ≤ 1 := norm_eval_le_one hint hγ
  have hs1 : ‖s‖ ≤ 1 := by
    by_contra h; push Not at h
    have : ‖s ^ 2‖ > 1 := by rw [norm_pow]; nlinarith
    rw [hs] at this; linarith
  refine ⟨hs1, ?_⟩
  rw [← rd_pow hs1, hs, rd_eval hint hγ, Unram.redP_map_psi]

lemma sum_map_ite_pred {α : Type*} (s : Multiset α) (q : α → Prop) [DecidablePred q] (c : ℕ) :
    (s.map fun γ => if q γ then c else 0).sum = c * (s.filter q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    split_ifs <;> simp; ring

open Classical in
/-- **Specialization of the zeros of `h(x)`.** -/
theorem spec_x (hp2 : p ≠ 2) {f h : ℤ_[p][X]} (hh : h.map red ≠ 0) {ξ η : 𝓀[𝕂]}
    (hξη : η ^ 2 = (redK f).eval ξ) :
    Mum.ordAt (redK f) (redK h) 0 ξ η = specCount (Mum.zeroMSx (f.map ψ) (h.map ψ)) ξ η := by
  classical
  have h2 : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
  have hh0 : h ≠ 0 := fun h0 => hh (by rw [h0, Polynomial.map_zero])
  have hhk : redK h ≠ 0 := (Polynomial.map_ne_zero_iff zmodK.injective).2 hh
  set c : ℕ := if η = 0 then 2 else 1
  -- each root contributes `c` or `0`
  have hloc : ∀ γ ∈ (h.map ψ).roots,
      (((γ, Mum.sqrtP (f.map ψ) γ) ::ₘ {(γ, -Mum.sqrtP (f.map ψ) γ)}).filter
        fun s => ‖s.1‖ ≤ 1 ∧ rd s.1 = ξ ∧ rd s.2 = η).card =
        if ‖γ‖ ≤ 1 ∧ rd γ = ξ then c else 0 := by
    intro γ _
    set t := Mum.sqrtP (f.map ψ) γ
    rw [Multiset.filter_cons, Multiset.filter_singleton]
    by_cases hγ : ‖γ‖ ≤ 1 ∧ rd γ = ξ
    · obtain ⟨ht1, htsq⟩ := rd_sq_of_curve (f := f) hγ.1 (Mum.sqrtP_sq _ γ)
      rw [hγ.2, ← hξη] at htsq
      have hnt : rd (-t) = -rd t := rd_neg ht1
      rw [if_pos hγ]
      by_cases hη : η = 0
      · have ht0 : rd t = 0 := by
          rw [hη] at htsq; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [htsq]; ring)
        simp [hγ, hη, ht0, hnt, c]
      · have hne : η ≠ -η := fun h' => hη (by
          have h4 : (2 : 𝓀[𝕂]) * η = 0 := by linear_combination h'
          exact (mul_eq_zero.1 h4).resolve_left h2)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 htsq with h' | h'
        · have : ¬ (-rd t = η) := fun h'' => hne (calc η = -rd t := h''.symm
            _ = -η := by rw [h'])
          simp [hγ, hnt, c, hη, this]
          rw [if_pos (show rd t = η from h')]; rfl
        · have : ¬ (rd t = η) := fun h'' => hne (calc η = rd t := h''.symm
            _ = -η := h')
          simp [hγ, hnt, c, hη, this]
          rw [if_pos (show -rd t = η by rw [show rd t = -η from h', neg_neg])]; rfl
    · rw [if_neg hγ, if_neg (fun h' => hγ ⟨h'.1, h'.2.1⟩),
        if_neg (fun h' => hγ ⟨h'.1, h'.2.1⟩)]; rfl
  rw [specCount, Mum.zeroMSx, Multiset.filter_bind, Multiset.card_bind,
    Multiset.map_congr rfl (fun γ hγ => by simp only [Function.comp_apply]; exact hloc γ hγ),
    sum_map_ite_pred _ (fun γ => ‖γ‖ ≤ 1 ∧ rd γ = ξ),
    ← rootMult_red_eq hh ξ]
  unfold Mum.ordAt
  by_cases hη : η = 0
  · rw [if_pos hη, Mum.nrm, zero_pow two_ne_zero, zero_mul, sub_zero,
      Mum.order_sh_eq _ (pow_ne_zero 2 hhk) ξ, pow_two, rootMultiplicity_mul (mul_ne_zero hhk hhk)]
    simp only [c, if_pos hη]; push_cast; ring
  · rw [if_neg hη]
    simp only [Mum.sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← Mum.sh, Mum.order_sh_eq _ hhk ξ]
    simp [c, hη]

end Risch.JacK
