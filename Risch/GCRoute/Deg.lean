import Risch.GCRoute.Eisen

/-!
# ADR 0045 (R1): the degree of a superelliptic realization

For `x` transcendental over `C`, `wⁿ = T(x)` and `K = C⟮x, w⟯`: if `Yⁿ − T` is irreducible over
`C(x)` (GC-S5), then `[K : C⟮x⟯] = n` (`finrank_adjoin_x_eq`), ADR 0032's `GReal.deg` for the bridge.
`C(x) ≃ C⟮x⟯` by `x`'s transcendence; the polynomial moved along it is `w`'s minimal polynomial.
-/

set_option linter.unusedSectionVars false

open Polynomial

namespace Risch.GCRoute

/-- **`[K : C⟮x⟯] = n`** for a superelliptic generator. -/
theorem finrank_adjoin_x_eq {C K : Type*} [Field C] [Field K] [Algebra C K] {x w : K}
    (htr : Transcendental C x) {n : ℕ} (hn : 1 ≤ n) {T : C[X]}
    (hirr : Irreducible ((X : (RatFunc C)[X]) ^ n -
      Polynomial.C (algebraMap C[X] (RatFunc C) T)))
    (hw : w ^ n = aeval x T) (hgen : IntermediateField.adjoin C ({x, w} : Set K) = ⊤) :
    Module.finrank (IntermediateField.adjoin C ({x} : Set K)) K = n := by
  classical
  set F := IntermediateField.adjoin C ({x} : Set K) with hF
  have hxF : x ∈ F := IntermediateField.subset_adjoin C _ (Set.mem_singleton x)
  -- `σ : C(x) → K`, `X ↦ x`
  let σ : RatFunc C →+* K :=
    RatFunc.liftRingHom (Polynomial.aeval x).toRingHom fun p hp => by
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] at hp ⊢
      exact fun h => htr ⟨_, hp, h⟩
  have hσp : ∀ p : C[X], σ (algebraMap C[X] (RatFunc C) p) = aeval x p := fun p => by
    simp [σ]
  have haeF : ∀ p : C[X], aeval x p ∈ F := fun p => by
    induction p using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact F.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
    | monomial k c _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact F.mul_mem (F.algebraMap_mem c) (_root_.pow_mem hxF _)
  have hσF : ∀ a, σ a ∈ F := fun a => by
    rw [← RatFunc.num_div_denom a, map_div₀, hσp, hσp]
    exact F.div_mem (haeF _) (haeF _)
  let φ₀ : RatFunc C →+* F := σ.codRestrict F.toSubfield hσF
  have hφ₀ : ∀ a, ((φ₀ a : F) : K) = σ a := fun _ => rfl
  have hφinj : Function.Injective φ₀ := φ₀.injective
  have hφsurj : Function.Surjective φ₀ := by
    have hle : F ≤ (σ.fieldRange).toIntermediateField (fun c => ⟨RatFunc.C c, by
        rw [← RatFunc.algebraMap_C, hσp, aeval_C]⟩) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨RatFunc.X, by rw [← RatFunc.algebraMap_X, hσp, aeval_X]⟩
    rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := hle hz
    exact ⟨a, Subtype.ext ha⟩
  let φ := RingEquiv.ofBijective φ₀ ⟨hφinj, hφsurj⟩
  set P : (RatFunc C)[X] := X ^ n - Polynomial.C (algebraMap C[X] (RatFunc C) T) with hP
  set Q : F[X] := P.map φ₀ with hQ
  have hQirr : Irreducible Q := by
    have hmap : Polynomial.mapEquiv φ P = Q := rfl
    rw [← hmap, MulEquiv.irreducible_iff (Polynomial.mapEquiv φ)]
    exact hirr
  have hn0 : n ≠ 0 := by omega
  have hQmon : Q.Monic := by
    rw [hQ, hP]
    exact (monic_X_pow_sub_C _ hn0).map φ₀
  have hQdeg : Q.natDegree = n := by
    rw [hQ, hP, Polynomial.natDegree_map_eq_of_injective hφinj, natDegree_X_pow_sub_C]
  have hQw : aeval w Q = 0 := by
    rw [hQ, hP, aeval_def, eval₂_map]
    have : (algebraMap F K).comp φ₀ = σ := by ext a; rfl
    rw [this, eval₂_sub, eval₂_X_pow, eval₂_C, hσp, hw, sub_self]
  have hint : IsIntegral F w := ⟨Q, hQmon, hQw⟩
  have hmin : minpoly F w = Q := (minpoly.eq_of_irreducible_of_monic hQirr hQw hQmon).symm
  have htop : IntermediateField.adjoin F ({w} : Set K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective C
    rw [IntermediateField.restrictScalars_top, eq_top_iff, ← hgen]
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact (IntermediateField.adjoin F ({w} : Set K)).algebraMap_mem ⟨z, hxF⟩
    · exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, hmin, hQdeg]

/-- **The minimal polynomial has degree `n`** (the same hypotheses). -/
theorem natDegree_minpoly_eq {C K : Type*} [Field C] [Field K] [Algebra C K] {x w : K}
    (htr : Transcendental C x) {n : ℕ} (hn : 1 ≤ n) {T : C[X]}
    (hirr : Irreducible ((X : (RatFunc C)[X]) ^ n -
      Polynomial.C (algebraMap C[X] (RatFunc C) T)))
    (hw : w ^ n = aeval x T) (hgen : IntermediateField.adjoin C ({x, w} : Set K) = ⊤) :
    IsIntegral (IntermediateField.adjoin C ({x} : Set K)) w ∧
      (minpoly (IntermediateField.adjoin C ({x} : Set K)) w).natDegree = n := by
  set F := IntermediateField.adjoin C ({x} : Set K)
  have hfin := finrank_adjoin_x_eq htr hn hirr hw hgen
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by rw [hfin]; omega)
  have hint : IsIntegral F w := IsIntegral.of_finite F w
  have hxF : x ∈ F := IntermediateField.subset_adjoin C _ (Set.mem_singleton x)
  have htop : IntermediateField.adjoin F ({w} : Set K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective C
    rw [IntermediateField.restrictScalars_top, eq_top_iff, ← hgen]
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact (IntermediateField.adjoin F ({w} : Set K)).algebraMap_mem ⟨z, hxF⟩
    · exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  refine ⟨hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', hfin]

/-- **Independence of `1, …, wⁿ⁻¹`** over a field `F` in which `w`'s minimal polynomial has
degree `n`. -/
theorem coeffs_zero_of_sum {F K : Type*} [Field F] [Field K] [Algebra F K] {w : K} {n : ℕ}
    (hint : IsIntegral F w) (hdeg : (minpoly F w).natDegree = n) (f : ℕ → F)
    (h : ∑ i ∈ Finset.range n, algebraMap F K (f i) * w ^ i = 0) : ∀ i < n, f i = 0 := by
  classical
  set q : F[X] := ∑ i ∈ Finset.range n, Polynomial.C (f i) * X ^ i with hq
  have hqw : aeval w q = 0 := by
    rw [hq, map_sum]
    simpa [aeval_C, aeval_X_pow] using h
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hfi⟩ := hne
  have hq0 : q ≠ 0 := by
    intro h0
    have := congrArg (fun r => Polynomial.coeff r i) h0
    simp only [hq, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj)])
      (fun h' => absurd (Finset.mem_range.2 hi) h'), ite_eq_left rfl] at this
    exact hfi this
  have hle := minpoly.degree_le_of_ne_zero F w hq0 hqw
  have hlt : q.degree < n := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hq, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_range.1 hj
      rw [ite_eq_right (by omega)]
  have hmdeg : (minpoly F w).degree = n := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
  rw [hmdeg] at hle
  exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)

end Risch.GCRoute
