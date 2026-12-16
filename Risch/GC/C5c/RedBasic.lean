import Risch.GC.C5c.RedInst
import Risch.GC.C5c.Reduced

/-!
# ADR 0065 C5c-3: basic facts about the reduced curve and `redPlace` (§19.6, §19.21)

* `accept_red`: `goodRedC p` makes `C̄` an accepted curve over `𝔽̄_p` (the reduced `checkAccept`, mapped by
  `checkAccept_map`), so C5c-2's L1/L2 apply on `C̄`.
* `elemR_zero_of_accept`: on any accepted curve `w₀ = 1`.
* `redPlace` reads each place in the charts that contain it (§19.21): no affine factors at a place at infinity
  (`redPlace_inr_inl`); a finite place with `x ≠ 0` gets both charts (`redPlace_inl_of_not_mem`); a finite place over
  a point `x = 1/p·u` with `x` not `p`-integral has no affine factors (`redIdeal_eq_top_of_mem`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.C5 Risch.GC.K IsDedekindDomain Polynomial

/-! ## `w₀ = 1` on an accepted curve, over any field -/

section W0

variable {F : Type} [Field F] [DecidableEq F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma n_pos_of_acceptF (hA : AC.checkAccept C B mc Bi mci δ = true) : 0 < C.n := by
  have h := hA
  unfold AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hlen : δ.length = C.n := h.1.1.1.1.1.2
  have h0 : δ.getD 0 1 = 0 := h.1.1.1.1.2
  rcases δ with _ | ⟨a, L⟩
  · simp at h0
  · simp at hlen; omega

/-- `w₀ = 1`. -/
theorem elemR_zero_of_accept (hA : AC.checkAccept C B mc Bi mci δ = true) :
    B.elemR C ⟨0, n_pos_of_acceptF hA⟩ = 1 := by
  have h := hA
  unfold AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, -⟩, -⟩, -⟩, -⟩, -⟩, hone0⟩, hone⟩, -⟩ := h
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hf := (KR.checkMaxAt_basis hmax.1.1).order
  have hden : CPolynomial.toPoly (lget B.den 0) ≠ 0 := fun h0 =>
    hf.den_ne 0 (n_pos_of_acceptF hA) (CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact h0))
  rw [OrderBasis.elemR, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, hone0]
    rw [map_inv₀, mul_inv_cancel₀]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc F) (FF C)).injective).2
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).2 hden)
  · intro r hr hr0
    rcases hone r (Finset.mem_range.1 hr) with h0 | h0
    · exact absurd h0 hr0
    · simp only [h0, CPolynomial.toPoly_zero, map_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.2 (n_pos_of_acceptF hA)) h0

end W0

/-! ## The reduced curve is accepted -/

section Accept

variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}

/-- **`C̄` is accepted over `𝔽̄_p`**, with the mapped reductions of the certificate. -/
theorem accept_red (h : goodRedC p C B mc Bi mci δ = true) :
    ∃ mc' mci' : MaxCert (Kbar p),
      AC.checkAccept (redCurve p C) (redBasis p B) mc' (redBasis p Bi) mci' δ = true := by
  have h0 := h
  unfold goodRedC at h
  rcases hC : redC p C with _ | C' <;> rcases hB : redB p B with _ | B' <;> rcases hmc : redMC p mc with _ | mc' <;>
    rcases hBi : redB p Bi with _ | Bi' <;> rcases hmci : redMC p mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨CM.mapMC (algebraMap (ZMod p) (Kbar p)) mc', CM.mapMC (algebraMap (ZMod p) (Kbar p)) mci', ?_⟩
  simp only [redCurve, redBasis, hC, hB, hBi]
  rw [AC.checkAccept_map]
  exact h

end Accept

/-! ## `redPlace` by charts -/

section Charts

variable {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc T) (FF D)]

lemma sum_apply_eq_zero (P : K.Place D) :
    ∀ M : Multiset (K.Divisor D), (∀ f ∈ M, f P = 0) → M.sum P = 0 := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; rfl
  | cons f M ih =>
    intro h
    rw [Multiset.sum_cons, Finsupp.add_apply, h f (Multiset.mem_cons_self _ _),
      ih fun g hg => h g (Multiset.mem_cons_of_mem hg), add_zero]

lemma factorsInf_inl (J : Ideal (K.OC D.atInf)) (v : HeightOneSpectrum (K.OC D)) :
    factorsInf D J (.inl v) = 0 := by
  classical
  apply sum_apply_eq_zero
  intro f hf
  obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.1 hf
  split_ifs
  · exact Finsupp.single_apply_eq_zero.2 fun h => absurd h Sum.inl_ne_inr
  · rfl

lemma factorsFin_inr (J : Ideal (K.OC D)) (w : K.InfPlace D) : factorsFin D J (.inr w) = 0 := by
  classical
  apply sum_apply_eq_zero
  intro f hf
  obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.1 hf
  split_ifs <;> simp

lemma factorsFin_top : factorsFin D (⊤ : Ideal (K.OC D)) = 0 := by
  unfold factorsFin
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.sum_zero]

end Charts

variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis ℚ)
  [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]

/-- A place at infinity has no affine factors (§19.21). -/
theorem redPlace_inr_inl (w : K.InfPlace C) (v : HeightOneSpectrum (K.OC (redCurve p C))) :
    redPlace p C B Bi (.inr w) (.inl v) = 0 :=
  factorsInf_inl _ v

/-- A finite place with `x ≠ 0` is read in both charts. -/
theorem redPlace_inl_of_not_mem (v : HeightOneSpectrum (K.OC C))
    (hx : algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∉ v.asIdeal) :
    redPlace p C B Bi (.inl v) =
      factorsFin (redCurve p C) (redIdeal p C B (.inl v)) + factorsInf (redCurve p C) (redIdealInf p C Bi (.inl v)) := by
  simp only [redPlace, if_neg hx]

/-- A finite place with `x = 0` is read in the affine chart only. -/
theorem redPlace_inl_of_mem (v : HeightOneSpectrum (K.OC C))
    (hx : algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal) :
    redPlace p C B Bi (.inl v) = factorsFin (redCurve p C) (redIdeal p C B (.inl v)) := by
  simp only [redPlace, if_pos hx, add_zero]

end Risch.GC.C5c

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.C5 Risch.GC.K IsDedekindDomain Polynomial

variable (p : ℕ) [Fact p.Prime] (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar p)) (FF (redCurve p C))]

lemma redCurve_n (hg : goodRedC p C B mc Bi mci δ = true) : (redCurve p C).n = C.n := by
  unfold goodRedC at hg
  rcases hC : redC p C with _ | C'
  · simp [hC] at hg
  · simp only [redCurve, hC, CM.mapC]
    simp only [redC] at hC
    revert hC
    cases redL p C.low <;> simp
    rintro rfl; rfl

/-- **A finite place over `x = 1/p` has no affine factors**: `p·x − 1` lies in the lattice, vanishes at the place,
and reduces to `−1`. -/
theorem redIdeal_eq_top_of_mem (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC p C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C))
    (hv : algebraMap (Polynomial ℚ) (K.OC C) (Polynomial.C (p : ℚ) * X - 1) ∈ v.asIdeal) :
    redIdeal p C B (.inl v) = ⊤ := by
  classical
  have hn := n_pos_of_acceptF hA
  have hnr : 0 < (redCurve p C).n := by rw [redCurve_n p C hg]; exact hn
  obtain ⟨mc', mci', hA'⟩ := accept_red p C hg
  let c : Fin C.n → Polynomial ℤ := fun i => if (i : ℕ) = 0 then Polynomial.C (p : ℤ) * X - 1 else 0
  have hQ : latQ C B c = algebraMap (Polynomial ℚ) (FF C) (Polynomial.C (p : ℚ) * X - 1) := by
    rw [latQ, Finset.sum_eq_single ⟨0, hn⟩]
    · have hm : (Polynomial.mapRingHom (Int.castRingHom ℚ)) (Polynomial.C (p : ℤ) * X - 1) =
          Polynomial.C (p : ℚ) * X - 1 := by simp
      simp only [c, if_pos rfl, hm, elemR_zero_of_accept hA, mul_one]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latK p C B c = -1 := by
    rw [latK, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]
      have h1 := elemR_zero_of_accept hA'
      have hm : (Polynomial.mapRingHom (Int.castRingHom (Kbar p))) (Polynomial.C (p : ℤ) * X - 1) = -1 := by
        simp [CharP.cast_eq_zero]
      simp only [c, if_pos rfl, hm, map_neg, map_one, neg_one_mul]
      rw [show (⟨0, hnr⟩ : Fin (redCurve p C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, h1]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨c, ?_, ?_⟩) (isUnit_one.neg (α := K.OC (redCurve p C)))
  · rw [hQ]
    change v.valuation (FF C) _ < 1
    rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (K.OC C) (FF C)]
    exact (v.valuation_lt_one_iff_mem _).2 hv
  · rw [hK]; rfl

end Risch.GC.C5c
