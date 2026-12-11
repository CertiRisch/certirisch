import Risch.AlgC.M4.P6.RedDivP
import Risch.AlgC.M4.P6.InfLink

/-!
# ADR 0062 P6 (C, the reduction): the reduced divisor at the reduction of a point at infinity

`redDivσP_at_inf`: at `.inr ū`, the reduction of a point `.inr u` over a place `w` at infinity listed in `s.inf`,
`D̄` is `w`'s multiplicity. The points at infinity are the roots of `F_n(1, ·)^σ` (P6-D11), so with `F̄_n(1, ·)`
separable, reduction is injective on them (`rd_injOn_roots`); a root lies over one place (the link at infinity,
`overPlσP_inf_iff_P`, and `place_uniqueP` on the curve at infinity, smooth by `smoothProjP_atInf`); and the points over
listed finite places are integral (`pt_factsP`), so they reduce to affine points.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M3 (PtK3)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma topF_monic (hC : ClassPShape C) : (topF C.n C.toPoly).Monic := by
  have hlc : (topF C.n C.toPoly).coeff C.n = 1 := by
    rw [topF, finsetSum_coeff, Finset.sum_eq_single C.n (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), coeff_monomial, if_pos rfl, Nat.sub_self]
    have := Risch.GC.K.coeff_toPoly_curve C hC.2.1 C.n
    rw [if_pos rfl] at this; rw [this]; simp
  have hdeg : (topF C.n C.toPoly).natDegree ≤ C.n := by
    rw [topF]
    refine (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hi; omega)
  exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one C.n hdeg hlc

open Classical in
/-- The points over a place at infinity are finitely many. -/
lemma overPlσP_finite_inr (hC : ClassPShape C) (w : InfPlace C) :
    {P : PtK3 𝕂 | OverPlσP (embσ σ₀) C (.inr w) P}.Finite := by
  have hne : (topF C.n (C.toPoly.map (mapRingHom (embσ σ₀)))) ≠ 0 := by
    rw [topF_mapP]; exact ((topF_monic C hC).map _).ne_zero
  refine (((topF C.n (C.toPoly.map (mapRingHom (embσ σ₀)))).roots.toFinset.finite_toSet).image Sum.inr).subset
    fun P hP => ?_
  rcases P with q | u
  · exact (show False from hP).elim
  · refine ⟨u, ?_, rfl⟩
    simpa using (mem_roots hne).2 hP.1

variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)

include hR in
open Classical in
/-- **The reduced divisor at the reduction of a point at infinity** is its place's multiplicity. -/
theorem redDivσP_at_inf (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hF : ∀ i j, ‖σ₀ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsmCp : SmoothCp (bivσ σ₀ C.toPoly))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hπi : ∀ fw ∈ s.fins, polyIntK R fw.π = true)
    (hT : (Risch.JacK.redP ((topF C.n C.toPoly).map (embσ σ₀))).Separable)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (j : Fin s.inf.places.length) (w : InfPlace C)
    (hw : PlaceIs C.atInf (s.inf.places.get j) w.1.asIdeal) (u : 𝕂)
    (hP : OverPlσP (embσ σ₀) C (.inr w) (.inr u)) :
    redDivσP σ₀ C D (.inr (Risch.JacK.rd u)) = m.inf.getD j 0 := by
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set G := (topF C.n C.toPoly).map (embσ σ₀) with hG
  have hGm : G.Monic := (topF_monic C hC).map _
  have hGi : Risch.JacK.IntPoly G := fun k => by
    rw [hG, coeff_map]
    rw [topF, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · rw [norm_embσ]; exact hF _ _
    · simp
  have hGr : ∀ x ∈ G.roots, ‖x‖ ≤ 1 := fun x hx => norm_root_le_one G hGm hGi x (isRoot_of_mem_roots hx)
  have hroot : ∀ (w' : InfPlace C) (u' : 𝕂), OverPlσP (embσ σ₀) C (.inr w') (.inr u') → u' ∈ G.roots :=
    fun w' u' h => by
      rw [mem_roots hGm.ne_zero, hG, ← topF_mapP]; exact h.1
  have hsmI := smoothProjP_atInf C hC hsq hsm
  have key : ∀ (u' : Place C) (P' : PtK3 𝕂), D u' ≠ 0 → OverPlσP (embσ σ₀) C u' P' →
      redPtP P' = .inr (Risch.JacK.rd u) → u' = .inr w ∧ P' = .inr u := by
    intro u' P' hDu hP' hrP
    rcases u' with v' | w'
    · exfalso
      rcases P' with ⟨ξ', η'⟩ | u''
      · have hne : wdivFun C s m (.inl v') ≠ 0 := by rw [← hD]; exact hDu
        have hex : ∃ fw ∈ s.fins, ∃ w ∈ fw.places, PlaceIs C w v'.asIdeal := by
          by_contra hno
          push Not at hno
          exact hne (wdivFun_inl_zero C v' fun fw hfw w hw hPl => hno fw hfw w hw hPl)
        obtain ⟨fw, hfw, w₀, hw₀, hPl⟩ := hex
        obtain ⟨-, hξ1, -, -⟩ := pt_factsP R hR C B mc Bi mci s hn hsF hF hsmCp fw hfw (hπi _ hfw) w₀ hw₀
          v' hPl ξ' η' hP'
        rw [redPtP_int ξ' η' hξ1] at hrP
        exact Sum.inl_ne_inr hrP
      · exact hP'
    · rcases P' with ⟨ξ', η'⟩ | u'
      · exact (show False from hP').elim
      · rw [redPtP_inr] at hrP
        have huu : u' = u := Risch.AlgC.M1.rd_injOn_roots G hGm hGi hGr hT (hroot w' u' hP') (hroot w u hP)
          (Sum.inr_injective hrP)
        subst huu
        have h1 := (overPlσP_inf_iff_P (embσ σ₀) C hC hsq w' u').1 hP'
        have h2 := (overPlσP_inf_iff_P (embσ σ₀) C hC hsq w u').1 hP
        exact ⟨congrArg Sum.inr (Subtype.ext (place_uniqueP C.atInf (embσ σ₀) hsmI _ _ 0 u' h1 h2)), rfl⟩
  have hDv : D (.inr w) = m.inf.getD j 0 := by
    rw [hD]; exact wdivFun_inr_of C hsF hm j j.2 w hw
  rw [redDivσP_apply R C D _ (insert (.inr w) D.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single (.inr w)]
  · by_cases h0 : D (.inr w) = 0
    · rw [h0, zero_mul, ← hDv, h0]
    · rw [ptsRedσP_apply R C _ (overPlσP_finite_inr R (σ₀ := σ₀) C hC w), hDv]
      have hc : ((overPlσP_finite_inr R (σ₀ := σ₀) C hC w).toFinset.filter
          fun P' => redPtP P' = .inr (Risch.JacK.rd u)) = {.inr u} := by
        ext P'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (key _ _ h0 h1 h2).2
        · rintro rfl; exact ⟨hP, redPtP_inr u⟩
      rw [hc, Finset.card_singleton, Nat.cast_one, mul_one]
  · intro u' _ hu
    by_cases hDu : D u' = 0
    · rw [hDu, zero_mul]
    · rw [ptsRedσP_eq_zero R C u' _ fun P' h1 h2 => hu (key _ _ hDu h1 h2).1, mul_zero]
  · intro h0; exact absurd (Finset.mem_insert_self _ _) h0

end Risch.AlgC.M4.P6
