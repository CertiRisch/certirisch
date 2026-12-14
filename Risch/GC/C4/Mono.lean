import Risch.GC.C4.HermLink

/-!
# ADR 0065 C4-S4/S5, the generic step: D4's two clauses in root form

* `isMonoZ_iff_roots`: for `P` monic, `isMonoZ P` iff every root of `P` in `ℚ̄` is `0`;
* `allLinear_iff_roots`: for `P ≠ 0`, every factor in `factorQ P` is linear iff every root of `P` in `ℚ̄` is rational;
* `eq_pC_of_ev`, `ev_u_iff`: a reduced residue with a rational value is that constant; the reading `v` against
  `u = v/e`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure ℚ

lemma natDegree_cp (P : PQ) : P.natDegree = (tp P).natDegree := CPolynomial.natDegree_toPoly P

lemma tp_pC (q : ℚ) : tp (pC q) = Polynomial.C q := by rw [pC, CPolynomial.C_toPoly]

lemma pC_zero : pC (0 : ℚ) = 0 :=
  CPolynomial.toPoly_injective (by rw [tp_pC, map_zero, CPolynomial.toPoly_zero])

/-- **`isMonoZ` in root form** (`P` monic). -/
theorem isMonoZ_iff_roots {P : PQ} (hP : (tp P).Monic) :
    Risch.AlgC.M1.isMonoZ P = true ↔ ∀ z : Qb, Polynomial.aeval z (tp P) = 0 → z = 0 := by
  classical
  have hP0 : P ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hP; exact not_monic_zero hP
  simp only [Risch.AlgC.M1.isMonoZ, Bool.and_eq_true, bne_iff_ne, ne_eq, hP0, not_false_eq_true, true_and,
    List.all_eq_true, List.mem_range, beq_iff_eq, natDegree_cp, CPolynomial.coeff_toPoly]
  constructor
  · intro h z hz
    have hX : tp P = X ^ (tp P).natDegree := by
      ext k
      rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy k (tp P).natDegree with hk | hk | hk
      · rw [h k hk, if_neg hk.ne]
      · rw [if_pos hk, hk]; exact hP.coeff_natDegree
      · rw [if_neg hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    rw [hX, map_pow, Polynomial.aeval_X] at hz
    exact pow_eq_zero_iff'.1 hz |>.1
  · intro h i hi
    set Q := (tp P).map (algebraMap ℚ Qb)
    have hQm : Q.Monic := hP.map _
    have hroots : Q.roots = Multiset.replicate Q.natDegree 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ?_⟩
      rw [Polynomial.mem_roots hQm.ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hb
      exact hb
    have hQ := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero, hP.natDegree_map] at hQ
    have hc := congrArg (fun p => p.coeff i) hQ
    simp only [Polynomial.coeff_X_pow, if_neg hi.ne] at hc
    rw [Polynomial.coeff_map] at hc
    exact (map_eq_zero_iff _ (algebraMap ℚ Qb).injective).1 hc.symm

/-- **The linear-factors clause in root form** (`P ≠ 0`). -/
theorem allLinear_iff_roots {P : PQ} (hP : P ≠ 0) :
    ((Risch.AlgC.factorQ P).all fun fe => fe.1.natDegree == 1) = true ↔
      ∀ z : Qb, Polynomial.aeval z (tp P) = 0 → ∃ r : ℚ, z = algebraMap ℚ Qb r := by
  classical
  simp only [List.all_eq_true, beq_iff_eq, natDegree_cp]
  constructor
  · intro h z hz
    obtain ⟨qe, hqe, hqz⟩ := exists_factor_root hP hz
    obtain ⟨a, ha, b, hab⟩ := Polynomial.natDegree_eq_one.1 (h qe hqe)
    rw [← hab, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hqz
    refine ⟨-b / a, ?_⟩
    have ha' : algebraMap ℚ Qb a ≠ 0 := (_root_.map_ne_zero _).2 ha
    rw [map_div₀, map_neg]
    field_simp
    linear_combination hqz
  · intro h qe hqe
    obtain ⟨-, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hP).2.2 qe hqe
    have hdvd := dvd_of_mem_factorQ hP hqe
    have hdeg : ((tp qe.1).map (algebraMap ℚ Qb)).degree ≠ 0 := by
      rw [degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hz
    obtain ⟨r, rfl⟩ := h z (by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, map_mul, hz, zero_mul])
    rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℚ Qb).injective] at hz
    have := Polynomial.degree_eq_one_of_irreducible_of_root hirr (x := r) hz
    exact Polynomial.natDegree_eq_of_degree_eq_some this

/-- **A reduced residue with a rational value is that constant.** -/
theorem eq_pC_of_ev {μ v : PQ} (hμm : (tp μ).Monic) (hdeg : 0 < (tp μ).natDegree)
    (hv : v = 0 ∨ ∃ x, v = nred μ x) {r : ℚ} (h : Risch.GC.K.ev μ v = algebraMap ℚ _ r) : v = pC r := by
  obtain ⟨x, rfl⟩ : ∃ x, v = nred μ x := by
    rcases hv with rfl | hv
    · exact ⟨0, CPolynomial.toPoly_injective (by
        rw [nred, toPoly_mod_monic hμm, CPolynomial.toPoly_zero, EuclideanDomain.zero_mod])⟩
    · exact hv
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.K.ev_nred hμm] at h
  rw [nred, toPoly_mod_monic hμm, Polynomial.mod_def, hμm.leadingCoeff, inv_one, map_one, mul_one, tp_pC]
  have hd : tp μ ∣ tp x - Polynomial.C r := by
    rw [← AdjoinRoot.mk_eq_mk, ← Risch.GC.K.ev_apply, h, AdjoinRoot.mk_C]; rfl
  rw [Polynomial.modByMonic_eq_of_dvd_sub hμm hd, (Polynomial.modByMonic_eq_self_iff hμm).2]
  exact lt_of_le_of_lt Polynomial.degree_C_le (Polynomial.natDegree_pos_iff_degree_pos.1 hdeg)

/-- `ev(nred(c·v)) = c·ev v`. -/
lemma ev_u {μ : PQ} (hμm : (tp μ).Monic) (c : ℚ) (v : PQ) :
    Risch.GC.K.ev μ (nred μ (pC c * v)) = algebraMap ℚ _ c * Risch.GC.K.ev μ v := by
  rw [Risch.GC.K.ev_nred hμm, map_mul]
  congr 1
  rw [Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C]; rfl

/-- **The reading against `u = v/e`:** `u` is the rational `r` iff `v = e·r` (for `v` reduced). -/
theorem ev_u_iff {μ v : PQ} (hμm : (tp μ).Monic) (hdeg : 0 < (tp μ).natDegree)
    (hv : v = 0 ∨ ∃ x, v = nred μ x) {e : ℕ} (he : e ≠ 0) (r : ℚ) :
    Risch.GC.K.ev μ (nred μ (pC (1 / (e : ℚ)) * v)) = algebraMap ℚ _ r ↔ v = pC (e * r) := by
  have he' : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.2 he
  rw [ev_u hμm]
  constructor
  · intro h
    refine eq_pC_of_ev hμm hdeg hv ?_
    have h2 := congrArg (algebraMap ℚ (Risch.GC.K.Kμ μ) e * ·) h
    rw [← mul_assoc, ← map_mul, mul_one_div_cancel he', map_one, one_mul] at h2
    rw [h2, map_mul]
  · rintro rfl
    rw [Risch.GC.K.ev_apply, tp_pC, AdjoinRoot.mk_C]
    change algebraMap ℚ _ (1 / (e : ℚ)) * algebraMap ℚ _ (e * r) = _
    rw [← map_mul, ← mul_assoc, one_div_mul_cancel he', one_mul]

end Risch.GC.C4
