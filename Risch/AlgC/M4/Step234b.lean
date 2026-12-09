import Risch.AlgC.M4.Step234a
import Risch.AlgC.M4.TubeCount

/-!
# ADR 0062 PK′, steps 2–4: the points of `A` and of `E`

* the only point over `v_A` is `(x_A, y_A)`;
* the points over the places of `E` form a finite set, and `Σ_P Σ_v E(v)·[P over v] = Σ_v E(v)·[κ(v) : K] = d`
  (Lemma 8's count; `d = deg normCoord(E, x)` by check (i)).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- `y − y_A` as a coordinate vector. -/
noncomputable def bYA (yA : K) : Fin C.n → K[X] := fun k =>
  if (k : ℕ) = 0 then -Polynomial.C yA else if (k : ℕ) = 1 then 1 else 0

omit [DecidableEq K] [CharZero K] in
theorem inRK_bYA (hn : 2 ≤ C.n) (yA : K) : Risch.G5.K.InRK C (yF C - algebraMap K (FF C) yA) (bYA C yA) := by
  rw [Risch.G5.K.InRK, Finset.sum_eq_add (⟨0, by omega⟩ : Fin C.n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
  · simp only [bYA, ↓reduceIte, one_ne_zero, pow_zero, mul_one, pow_one, map_neg, map_one, one_mul]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K K[X] (FF C), Polynomial.algebraMap_eq]
    ring
  · intro k _ hk
    have h0 : (k : ℕ) ≠ 0 := fun h => hk.1 (Fin.ext h)
    have h1 : (k : ℕ) ≠ 1 := fun h => hk.2 (Fin.ext h)
    simp [bYA, h0, h1]
  · simp
  · simp

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evK_bXA (xA : K) (ξ η : ℂ_[p]) (hn : 1 ≤ C.n) :
    Risch.G5.K.evKσ (embC σ) (bXA C xA) ξ η = ξ - embC σ xA := by
  rw [Risch.G5.K.evKσ, Finset.sum_eq_single (⟨0, by omega⟩ : Fin C.n)]
  · simp [bXA]
  · intro k _ hk
    have h0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [bXA, h0]
  · simp

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evK_bYA (yA : K) (ξ η : ℂ_[p]) (hn : 2 ≤ C.n) :
    Risch.G5.K.evKσ (embC σ) (bYA C yA) ξ η = η - embC σ yA := by
  rw [Risch.G5.K.evKσ, Finset.sum_eq_add (⟨0, by omega⟩ : Fin C.n) ⟨1, by omega⟩ (by simp [Fin.ext_iff])]
  · simp [bYA]; ring
  · intro k _ hk
    have h0 : (k : ℕ) ≠ 0 := fun h => hk.1 (Fin.ext h)
    have h1 : (k : ℕ) ≠ 1 := fun h => hk.2 (Fin.ext h)
    simp [bYA, h0, h1]
  · simp
  · simp

/-- **The only point over `v_A` is `(x_A, y_A)`.** -/
theorem pt_of_overA (hn : 2 ≤ C.n) (xA yA : K) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (ξ η : ℂ_[p]) (hP : OverPlC σ C vA ξ η) : ξ = embC σ xA ∧ η = embC σ yA := by
  constructor
  · have hlt : Place.val C (.inl vA) (xF C - algebraMap K (FF C) xA) < 1 := by
      rw [xsub_eq]; exact (vA.valuation_lt_one_iff_mem _).2 hvA.1
    have := hP.2 _ _ (inRK_bXA C (by omega) xA) hlt
    rw [evK_bXA C σ xA ξ η (by omega)] at this
    exact sub_eq_zero.1 this
  · have hlt : Place.val C (.inl vA) (yF C - algebraMap K (FF C) yA) < 1 := by
      have : yF C - algebraMap K (FF C) yA = algebraMap (OC C) (FF C)
          (yOC C - algebraMap (Polynomial K) (OC C) (Polynomial.C yA)) := by
        rw [RingHom.map_sub, ← IsScalarTower.algebraMap_apply, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]; rfl
      rw [this]; exact (vA.valuation_lt_one_iff_mem _).2 hvA.2
    have := hP.2 _ _ (inRK_bYA C hn yA) hlt
    rw [evK_bYA C σ yA ξ η hn] at this
    exact sub_eq_zero.1 this

section Counts

variable (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))

theorem finrank_pos_kappa (v : HeightOneSpectrum (OC C)) : 0 < Module.finrank K (OC C ⧸ v.asIdeal) := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  exact Module.finrank_pos

include hsm in
/-- **`(x_A, y_A)` lies over `v_A`.** -/
theorem overA (hn : 2 ≤ C.n) (xA yA : K) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA) :
    OverPlC σ C vA (embC σ xA) (embC σ yA) := by
  obtain ⟨hcard, hfin⟩ := ncard_overPlC C σ vA hsm
  have hne : {q : ℂ_[p] × ℂ_[p] | OverPlC σ C vA q.1 q.2}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [hcard]; exact (finrank_pos_kappa C vA).ne'
  obtain ⟨⟨ξ, η⟩, hq⟩ := hne
  obtain ⟨rfl, rfl⟩ := pt_of_overA C σ hn xA yA vA hvA ξ η hq
  exact hq

open Classical in
/-- The points over the places of `E`. -/
noncomputable def ptsE (E : Divisor C) : Finset (ℂ_[p] × ℂ_[p]) :=
  (E.support.preimage Sum.inl Sum.inl_injective.injOn).biUnion fun v =>
    (ncard_overPlC C σ v hsm).2.toFinset

open Classical in
theorem sum_ptsE (E : Divisor C) :
    ∑ P ∈ ptsE C σ hsm E, ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      (E (.inl v)).toNat * (if OverPlC σ C v P.1 P.2 then 1 else 0) =
    ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      (E (.inl v)).toNat * Module.finrank K (OC C ⧸ v.asIdeal) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.mul_sum, Finset.sum_boole]
  congr 1
  obtain ⟨hcard, hfin⟩ := ncard_overPlC C σ v hsm
  rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  apply congrArg Finset.card
  ext P
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ptsE, Finset.mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨v, hv, by simpa using h⟩, h⟩⟩

theorem ptsE_over (E : Divisor C) (P : ℂ_[p] × ℂ_[p]) (hP : P ∈ ptsE C σ hsm E) :
    ∃ v, E (.inl v) ≠ 0 ∧ OverPlC σ C v P.1 P.2 := by
  classical
  simp only [ptsE, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_preimage,
    Finsupp.mem_support_iff] at hP
  obtain ⟨v, hv, hPv⟩ := hP
  exact ⟨v, hv, hPv⟩

end Counts

/-- `d = deg normCoord(E, x) = Σ_v E(v)·[κ(v) : K]`. -/
theorem d_eq (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (E : Divisor C) (xA : K) (d : ℕ) (hix : CheckI R (normCoord C E (xOC C)) xA d) :
    d = ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
      (E (.inl v)).toNat * Module.finrank K (OC C ⧸ v.asIdeal) := by
  have hU : (normCoord C E (xOC C)).Monic := normCoord_monic C E _
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  have hres1 : R.res 1 = 1 := by
    rw [← hR.res_eq 1 (by simp)]
    have : (⟨σ 1, by simp⟩ : ℤ_[R.p]) = 1 := Subtype.ext (by simp)
    rw [this]; exact map_one _
  have hdegres : (resPoly R (normCoord C E (xOC C))).natDegree = (normCoord C E (xOC C)).natDegree := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_resPoly R hres0, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), hres0]
    · rw [coeff_resPoly R hres0, hU.coeff_natDegree, hres1]; exact one_ne_zero
  have hd : (resPoly R (normCoord C E (xOC C))).natDegree = d := by
    rw [hix.2, natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [← hd, hdegres, normCoord, natDegree_prod_of_monic _ _ fun v _ => (charpolyAt_monic C v _).pow _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natDegree_pow, natDegree_charpolyAt]

end Risch.AlgC.M4
