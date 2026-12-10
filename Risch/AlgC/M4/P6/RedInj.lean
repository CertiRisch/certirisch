import Risch.AlgC.M1.OrdRedGeoRed
import Risch.AlgC.M4.P6.ELink

/-!
# ADR 0062 P6 (C, the reduction): reduction is injective on the support's points

Over `𝕂`, for two points `(ξᵢ, ηᵢ)` of `F^σ = 0` whose `x`-coordinates are roots of a monic integral `Pi` with
separable reduction, equal reductions force equal points (`red_inj_pt`), once the first point's multiplicity `e`
does not grow under reduction (`mult_η F(ξ, ·) = e` and `mult_{η̄} F̄(ξ̄, ·) ≤ e`). Two distinct roots `η ≠ η'` of
`F(ξ, ·)` with `η̄ = η̄'` would give `η̄` multiplicity at least `e + 1` (`mult_add_le`).

The multiplicity `e` is the witness's (`mult_eq_e`), so the hypothesis is one on reduced data at the witnessed points.
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- The roots of a monic integral polynomial are integral. -/
lemma norm_root_le_one (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G) (η : 𝕂) (hη : G.IsRoot η) :
    ‖η‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set d := G.natDegree
  have hd : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    rw [hG.natDegree_eq_zero.1 this] at hη
    simp at hη
  have hev : G.eval η = η ^ d + ∑ i ∈ Finset.range d, G.coeff i * η ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, one_mul, add_comm]
  have hsum : ‖∑ i ∈ Finset.range d, G.coeff i * η ^ i‖ < ‖η‖ ^ d := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖η‖ ^ (d - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      calc ‖G.coeff i‖ * ‖η‖ ^ i ≤ 1 * ‖η‖ ^ i := mul_le_mul_of_nonneg_right (hGi i) (by positivity)
        _ ≤ ‖η‖ ^ (d - 1) := by
          rw [one_mul]; exact pow_le_pow_right₀ hgt.le (by have := Finset.mem_range.1 hi; omega)
    · exact pow_lt_pow_right₀ hgt (by omega)
  have h0 : η ^ d = -∑ i ∈ Finset.range d, G.coeff i * η ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← hev]; exact hη
  have h1 := congrArg norm h0
  rw [norm_neg, norm_pow] at h1
  rw [← h1] at hsum
  exact lt_irrefl _ hsum

/-- **Two roots with the same reduction add up their multiplicities.** -/
lemma mult_add_le (G : 𝕂[X]) (hG : G.Monic) (hGi : Risch.JacK.IntPoly G) (η η' : 𝕂) (hne : η ≠ η')
    (hrd : Risch.JacK.rd η = Risch.JacK.rd η') :
    G.rootMultiplicity η + G.rootMultiplicity η' ≤ (Risch.JacK.redP G).rootMultiplicity (Risch.JacK.rd η) := by
  classical
  have hr : ∀ ξ ∈ G.roots, ‖ξ‖ ≤ 1 := fun ξ hξ =>
    norm_root_le_one G hG hGi ξ (isRoot_of_mem_roots hξ)
  have hred0 : Risch.JacK.redP G ≠ 0 := by
    rw [Risch.AlgC.M1.redP_prod G hG hGi hr]
    exact (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C _).ne_zero
  rw [← count_roots, ← count_roots, ← count_roots, Risch.AlgC.M1.roots_redP G hG hGi hr, Multiset.count_map,
    Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq, ← Multiset.card_add]
  refine Multiset.card_le_card ?_
  have hdisj : Multiset.filter (fun a => a = η ∧ a = η') G.roots = 0 :=
    Multiset.filter_eq_nil.2 fun a _ h => hne (h.1.symm.trans h.2)
  have hadd := Multiset.filter_add_filter (fun a => a = η) (fun a => a = η') G.roots
  rw [hdisj, add_zero] at hadd
  simp only [eq_comm (b := η), eq_comm (b := η')] at hadd ⊢
  rw [hadd]
  refine Multiset.monotone_filter_right _ fun a h => ?_
  rcases h with rfl | rfl
  · rfl
  · exact hrd

/-- **Reduction is injective on the support's points.** `Pi` is monic and integral with separable reduction, and
both `ξᵢ` are its roots; `F` is monic in `y` and integral at `ξ₁`; the multiplicity `e` of `η₁` in `F(ξ₁, ·)` does
not grow under reduction. -/
theorem red_inj_pt (Pi : 𝕂[X]) (hPi : Pi.Monic) (hPii : Risch.JacK.IntPoly Pi)
    (hPis : (Risch.JacK.redP Pi).Separable) (F : 𝕂[X][X]) (ξ₁ η₁ ξ₂ η₂ : 𝕂)
    (hξ₁ : Pi.IsRoot ξ₁) (hξ₂ : Pi.IsRoot ξ₂)
    (hFm : (F.map (evalRingHom ξ₁)).Monic) (hFi : Risch.JacK.IntPoly (F.map (evalRingHom ξ₁)))
    (_h₁ : evalAt F ξ₁ η₁ = 0) (h₂ : evalAt F ξ₂ η₂ = 0) (e : ℕ)
    (he : (F.map (evalRingHom ξ₁)).rootMultiplicity η₁ = e)
    (hred : (Risch.JacK.redP (F.map (evalRingHom ξ₁))).rootMultiplicity (Risch.JacK.rd η₁) ≤ e)
    (hx : Risch.JacK.rd ξ₁ = Risch.JacK.rd ξ₂) (hy : Risch.JacK.rd η₁ = Risch.JacK.rd η₂) :
    ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  have hr : ∀ ξ ∈ Pi.roots, ‖ξ‖ ≤ 1 := fun ξ hξ => norm_root_le_one Pi hPi hPii ξ (isRoot_of_mem_roots hξ)
  have hξ : ξ₁ = ξ₂ := Risch.AlgC.M1.rd_injOn_roots Pi hPi hPii hr hPis
    ((mem_roots hPi.ne_zero).2 hξ₁) ((mem_roots hPi.ne_zero).2 hξ₂) hx
  subst hξ
  refine ⟨rfl, ?_⟩
  by_contra hne
  set H := F.map (evalRingHom ξ₁)
  have hpos : 0 < H.rootMultiplicity η₂ := (rootMultiplicity_pos hFm.ne_zero).2 h₂
  have := mult_add_le H hFm hFi η₁ η₂ hne hy
  omega

end Risch.AlgC.M4.P6
