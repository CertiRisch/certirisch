import Risch.AlgC.M4.TubeFactor
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-!
# ADR 0062: B3 / Lemma 7 (the Weierstrass count)

For `f ∈ ℤ_p⟦t⟧` with `f mod p ≠ 0`, Mathlib's Weierstrass preparation gives `f = D·u`, `D` distinguished of degree
`ord (f mod p)`, `u` a unit. Re-centring (S1) takes units to units, so `u` has no zero in the open disc; `D`'s roots in
`ℂ_p` all lie in it (ultrametric), and number `deg D` with multiplicity.
-/

open Polynomial

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

theorem order_coe_poly (q : ℂ_[p][X]) (hq : q ≠ 0) :
    PowerSeries.order (q : PowerSeries ℂ_[p]) = q.natTrailingDegree := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_coe]; exact mt trailingCoeff_eq_zero.1 hq
  · rw [Polynomial.coeff_coe]; exact coeff_eq_zero_of_lt_natTrailingDegree hi

theorem orderAt_coe (t₀ : ℂ_[p]) (D : ℤ_[p][X]) (hD : D ≠ 0) :
    orderAt t₀ (D : PowerSeries ℤ_[p]) = (D.map jz).rootMultiplicity t₀ := by
  have hD' : D.map jz ≠ 0 := (Polynomial.map_ne_zero_iff jz_injective').2 hD
  have hcomp : (D.map jz).comp (X + C t₀) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_zero] at this
    have hD0 : D.map jz = C ((D.map jz).coeff 0) := eq_C_of_natDegree_eq_zero this
    rw [hD0, C_comp] at h
    exact hD' (by rw [hD0, h])
  rw [orderAt, recentre_coe, order_coe_poly _ hcomp, rootMultiplicity_eq_natTrailingDegree]

theorem orderAt_mul (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f g : PowerSeries ℤ_[p]) :
    orderAt t₀ (f * g) = orderAt t₀ f + orderAt t₀ g := by
  simp only [orderAt]
  rw [show recentre t₀ (f * g) = recentreHom t₀ ht (f * g) from rfl, map_mul, PowerSeries.order_mul]; rfl

theorem orderAt_unit (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (u : PowerSeries ℤ_[p]) (hu : IsUnit u) : orderAt t₀ u = 0 := by
  have hu' : IsUnit (recentreHom t₀ ht u) := hu.map _
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hu'
  by_contra h
  exact hu' (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h)

/-- The roots in `ℂ_p` of a distinguished polynomial lie in the open unit disc. -/
theorem norm_lt_one_of_root (D : ℤ_[p][X]) (hD : D.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (r : ℂ_[p]) (hr : (D.map jz).IsRoot r) : ‖r‖ < 1 := by
  by_contra h1
  push Not at h1
  set m := D.natDegree
  have hm : (D.map jz).natDegree = m := natDegree_map_eq_of_injective jz_injective' D
  have hsplit : (D.map jz).eval r = r ^ m + ∑ i ∈ Finset.range m, jz (D.coeff i) * r ^ i := by
    rw [eval_eq_sum_range, hm, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [coeff_map, hD.monic.coeff_natDegree, map_one, one_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [coeff_map]
  have hsmall : ∀ i ∈ Finset.range m, ‖jz (D.coeff i) * r ^ i‖ < ‖r ^ m‖ := by
    intro i hi
    have hci : ‖jz (D.coeff i)‖ < 1 := by
      have hmem := hD.mem (Finset.mem_range.1 hi)
      have hn : ‖D.coeff i‖ < 1 := PadicInt.mem_nonunits.1 hmem
      have : ‖jz (D.coeff i)‖ = ‖D.coeff i‖ := by
        unfold jz
        rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
        erw [PadicComplex.norm_extends, PadicAlgCl.norm_extends]; rfl
      rw [this]; exact hn
    rw [norm_mul, norm_pow, norm_pow]
    have hri : ‖r‖ ^ i ≤ ‖r‖ ^ m := pow_le_pow_right₀ h1 (Finset.mem_range.1 hi).le
    have hpos : 0 < ‖r‖ ^ m := pow_pos (lt_of_lt_of_le one_pos h1) m
    calc ‖jz (D.coeff i)‖ * ‖r‖ ^ i ≤ ‖jz (D.coeff i)‖ * ‖r‖ ^ m := by gcongr
      _ < 1 * ‖r‖ ^ m := by gcongr
      _ = ‖r‖ ^ m := one_mul _
  have hsum : ‖∑ i ∈ Finset.range m, jz (D.coeff i) * r ^ i‖ < ‖r ^ m‖ := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Finset.sum_range_zero, norm_zero, norm_pow]; exact pow_pos (lt_of_lt_of_le one_pos h1) _
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range m) (fun i => ‖jz (D.coeff i) * r ^ i‖)
        ⟨0, Finset.mem_range.2 h0⟩
      exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax)
        (hsmall i hi)
  have hne : ‖r ^ m‖ ≠ ‖∑ i ∈ Finset.range m, jz (D.coeff i) * r ^ i‖ := hsum.ne'
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [← hsplit, hr.eq_zero, norm_zero] at this
  have hpos : 0 < ‖r ^ m‖ := by rw [norm_pow]; exact pow_pos (lt_of_lt_of_le one_pos h1) m
  linarith [le_max_left ‖r ^ m‖ ‖∑ i ∈ Finset.range m, jz (D.coeff i) * r ^ i‖]

theorem order_map_eq (f : PowerSeries ℤ_[p]) :
    (PowerSeries.map PadicInt.toZMod f).order = (PowerSeries.map (IsLocalRing.residue ℤ_[p]) f).order := by
  have hz : ∀ a : ℤ_[p], PadicInt.toZMod a = 0 ↔ IsLocalRing.residue ℤ_[p] a = 0 := fun a => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.residue_eq_zero_iff]
  have hc : ∀ n, PowerSeries.coeff n (PowerSeries.map PadicInt.toZMod f) = 0 ↔
      PowerSeries.coeff n (PowerSeries.map (IsLocalRing.residue ℤ_[p]) f) = 0 := fun n => by
    simp only [PowerSeries.coeff_map]; exact hz _
  by_cases h : PowerSeries.map PadicInt.toZMod f = 0
  · have h' : PowerSeries.map (IsLocalRing.residue ℤ_[p]) f = 0 := by
      ext n; rw [map_zero]; exact (hc n).1 (by rw [h, map_zero])
    rw [h, h', PowerSeries.order_zero, PowerSeries.order_zero]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (PowerSeries.order_eq_top.not.2 h)
  rw [← hm]
  symm
  rw [PowerSeries.order_eq_nat]
  have := PowerSeries.order_eq_nat.1 hm.symm
  exact ⟨fun h0 => this.1 ((hc m).2 h0), fun i hi => (hc i).1 (this.2 i hi)⟩

/-- **B3 / Lemma 7.** The order of `f mod p` counts `f`'s zeros in the open unit disc of `ℂ_p`, with multiplicity. -/
theorem weierstrass_count' (f : PowerSeries ℤ_[p]) (hf : PowerSeries.map PadicInt.toZMod f ≠ 0) :
    (PowerSeries.map PadicInt.toZMod f).order = ∑ᶠ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, orderAt t₀.1 f := by
  classical
  have hf' : PowerSeries.map (IsLocalRing.residue ℤ_[p]) f ≠ 0 := by
    intro h; apply hf
    have := order_map_eq f
    rw [h, PowerSeries.order_zero] at this
    exact PowerSeries.order_eq_top.1 this
  obtain ⟨D, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hf'
  have hD0 : D ≠ 0 := H.isDistinguishedAt.monic.ne_zero
  have hDm0 : D.map jz ≠ 0 := (Polynomial.map_ne_zero_iff jz_injective').2 hD0
  have hterm : ∀ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, orderAt t₀.1 f = (D.map jz).rootMultiplicity t₀.1 := by
    intro t₀
    rw [H.eq_mul, orderAt_mul _ t₀.2, orderAt_coe _ _ hD0, orderAt_unit _ t₀.2 _ H.isUnit, add_zero]
  set s := (D.map jz).roots.toFinset
  have hins : ∀ x ∈ s, ‖x‖ < 1 := fun x hx =>
    norm_lt_one_of_root D H.isDistinguishedAt x ((mem_roots hDm0).1 (Multiset.mem_toFinset.1 hx))
  have hsub : Function.support (fun t₀ : {t : ℂ_[p] // ‖t‖ < 1} => orderAt t₀.1 f) ⊆
      ((s.subtype fun t => ‖t‖ < 1 : Finset _) : Set _) := by
    intro t₀ ht
    rw [Function.mem_support, hterm] at ht
    rw [Finset.mem_coe, Finset.mem_subtype, Multiset.mem_toFinset, mem_roots hDm0]
    exact (rootMultiplicity_pos hDm0).1 (Nat.pos_of_ne_zero (by exact_mod_cast ht))
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_subtype_of_mem (fun t => orderAt t f) hins]
  rw [Finset.sum_congr rfl fun t ht => (by simpa using hterm ⟨t, hins t ht⟩ :
    orderAt t f = ((D.map jz).rootMultiplicity t : ℕ∞))]
  rw [← Nat.cast_sum, sum_rootMultiplicity, natDegree_map_eq_of_injective jz_injective',
    H.natDegree_eq_toNat_order_map, order_map_eq, ENat.natCast_toNat (PowerSeries.order_eq_top.not.2 hf')]

/-- The zeros of `f` (nonzero mod `p`) in the open unit disc are finitely many. -/
theorem orderAt_support_finite (f : PowerSeries ℤ_[p]) (hf : PowerSeries.map PadicInt.toZMod f ≠ 0) :
    (Function.support fun t₀ : {t : ℂ_[p] // ‖t‖ < 1} => orderAt t₀.1 f).Finite := by
  classical
  have hf' : PowerSeries.map (IsLocalRing.residue ℤ_[p]) f ≠ 0 := by
    intro h; apply hf
    have := order_map_eq f
    rw [h, PowerSeries.order_zero] at this
    exact PowerSeries.order_eq_top.1 this
  obtain ⟨D, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hf'
  have hD0 : D ≠ 0 := H.isDistinguishedAt.monic.ne_zero
  have hDm0 : D.map jz ≠ 0 := (Polynomial.map_ne_zero_iff jz_injective').2 hD0
  have hterm : ∀ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, orderAt t₀.1 f = (D.map jz).rootMultiplicity t₀.1 := by
    intro t₀
    rw [H.eq_mul, orderAt_mul _ t₀.2, orderAt_coe _ _ hD0, orderAt_unit _ t₀.2 _ H.isUnit, add_zero]
  set s := (D.map jz).roots.toFinset
  refine Set.Finite.subset (s.subtype fun t => ‖t‖ < 1 : Finset _).finite_toSet fun t₀ ht => ?_
  rw [Function.mem_support, hterm] at ht
  rw [Finset.mem_coe, Finset.mem_subtype, Multiset.mem_toFinset, mem_roots hDm0]
  exact (rootMultiplicity_pos hDm0).1 (Nat.pos_of_ne_zero (by exact_mod_cast ht))

end Risch.AlgC.M4
