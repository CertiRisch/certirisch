import Risch.JacK.O2Field
import Risch.JacK.PairDisc

/-!
# ADR 0027 K1b: the `N`-th root of a conjugate-pair zero polynomial

`exists_root_poly2`: the copy of `exists_root_poly` over `𝒪₂`. If `Z` (distinguished over `𝒪₂`) has
roots `N • R`, then `Z = W^N` with `W` distinguished over `𝒪₂` and roots `R` (descent through the field
`K₂`, `descend_pow`; integrality from `mem_R_of_mem_K2`).
-/

open Polynomial

namespace Risch.JacK.O2

open Risch.JacK (descend_pow reverse_pow_of_domain reverse_map_inj prod_X_sub_disc)

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ₂" => algebraMap Q.R (PadicAlgCl p)

theorem exists_root_poly2 {Z : Polynomial Q.R} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    {N : ℕ} (hN : 1 ≤ N) {R : Multiset 𝕂} (hR : (Z.map ψ₂).roots = N • R) :
    ∃ W : Polynomial Q.R, W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) ∧ Z = W ^ N ∧
      (W.map ψ₂).roots = R := by
  have hZne : Z.map ψ₂ ≠ 0 := (hZ.monic.map ψ₂).ne_zero
  have hRdisc : ∀ β ∈ R, ‖β‖ < 1 := by
    intro β hβ
    have : β ∈ (Z.map ψ₂).roots := by
      rw [hR]; exact (Multiset.mem_nsmul_of_ne_zero (by omega)).2 hβ
    exact norm_lt_one_of_root_dist hZ ((mem_roots hZne).1 this)
  set WK := (R.map fun β => X - C β).prod with hWK
  have hWKm : WK.Monic := monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C β
  have hsplitZ : Z.map ψ₂ = WK ^ N := by
    have h1 := (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hZ.monic.map ψ₂)
      IsAlgClosed.card_roots_eq_natDegree).symm
    rw [h1, hR, Multiset.map_nsmul, Multiset.prod_nsmul]
  -- descent: the coefficients of `WK` lie in `ℚ_p`
  set ι := Q.K2.subtype
  set incl : Q.R →+* Q.K2 := (Q.R.toSubsemiring.inclusion Q.R_le_K2 : Q.R →+* Q.K2)
  have hιincl : ι.comp incl = ψ₂ := rfl
  have hdesc : ∀ n, WK.coeff n ∈ Set.range ι := by
    set rev := WK.reverse
    set w : PowerSeries 𝕂 := (rev : PowerSeries 𝕂) - 1
    have hw0 : PowerSeries.constantCoeff w = 0 := by
      rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_reverse, hWKm.leadingCoeff, map_one, sub_self]
    have hz : (1 + w) ^ N = PowerSeries.map ι
        ((Z.reverse.map incl : Polynomial Q.K2) : PowerSeries Q.K2) := by
      rw [add_sub_cancel, ← Polynomial.coe_pow, ← reverse_pow_of_domain, ← hsplitZ,
        reverse_map_inj ψ₂ (show Function.Injective ψ₂ from Subtype.val_injective), ← Polynomial.polynomial_map_coe, Polynomial.map_map,
        hιincl]
    have hc := descend_pow ι hN hw0 hz
    have hrev : ∀ m, rev.coeff m ∈ Set.range ι := by
      intro m
      have h1 := hc m
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_one] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨a + if m = 0 then 1 else 0, ?_⟩
      rw [map_add, ha, apply_ite ι, map_one, map_zero]; ring
    intro n
    by_cases hn : n ≤ WK.natDegree
    · have := hrev (WK.natDegree - n)
      rwa [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn] at this
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]; exact ⟨0, map_zero ι⟩
  have hlift : WK ∈ lifts ψ₂ := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := hdesc n
    have hq1 : ‖(q : 𝕂)‖ ≤ 1 := by
      rw [show (q : 𝕂) = ι q from rfl, hq]; exact (prod_X_sub_disc hRdisc n).1
    refine ⟨⟨q, Q.mem_R_of_mem_K2 q.2 hq1⟩, ?_⟩
    exact hq
  obtain ⟨W, hWmap, -, hWmon⟩ := lifts_and_degree_eq_and_monic hlift hWKm
  have hZW : Z = W ^ N := by
    apply map_injective ψ₂ (show Function.Injective ψ₂ from Subtype.val_injective)
    rw [Polynomial.map_pow, hWmap, hsplitZ]
  have hdeg : W.natDegree = R.card := by
    rw [← natDegree_map_eq_of_injective (show Function.Injective ψ₂ from Subtype.val_injective), hWmap, hWK,
      natDegree_multiset_prod_of_monic _ fun q hq => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hq; exact monic_X_sub_C β]
    simp
  refine ⟨W, ⟨⟨fun {n} hn => ?_⟩, hWmon⟩, hZW, ?_⟩
  · have := (prod_X_sub_disc hRdisc n).2 (by omega)
    rw [← hWK, ← hWmap, coeff_map] at this
    exact (IsLocalRing.mem_maximalIdeal _).2 ((Q.mem_nonunits_iff' _).2 this)
  · rw [hWmap, roots_multiset_prod_X_sub_C]

end Risch.JacK.O2
