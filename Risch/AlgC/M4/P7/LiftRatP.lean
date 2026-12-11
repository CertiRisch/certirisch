import Risch.AlgC.M4.P7.LiftDegP
import Risch.AlgC.M4.P6.Riemann
import Risch.AlgC.M4.P6.RedDivInfP

/-!
# ADR 0062 P7 (A2, step 6): the lift over `K̄` is rational over `K`

`ratK3_liftDivP`: for `τ = algebraMap K K̄`, a `K`-embedding of `K(ξ, η)` into `K̄` moves a point over a place to a
point over the same place, and back (it is injective and fixes `K`), so the lift of a divisor is invariant (`RatK3 K`),
as Riemann's inequality (`riemann_P`) needs.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 RatK3)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "Kb" => AlgebraicClosure K

/-- `evKσ` through a `K`-algebra map. -/
theorem evKσ_algHom {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L'] (g : L →ₐ[K] L')
    {n : ℕ} (b : Fin n → K[X]) (ξ η : L) :
    evKσ (algebraMap K L') b (g ξ) (g η) = g (evKσ (algebraMap K L) b ξ η) := by
  simp only [evKσ, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have := Polynomial.hom_eval₂ (b k) (algebraMap K L) (g : L →+* L') ξ
  rw [g.comp_algebraMap] at this
  exact this.symm

theorem evalAt_algHom {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L'] (g : L →ₐ[K] L')
    (P : K[X][X]) (ξ η : L) :
    evalAt (P.map (mapRingHom (algebraMap K L'))) (g ξ) (g η) =
      g (evalAt (P.map (mapRingHom (algebraMap K L))) ξ η) := by
  rw [evalAt_map_eqτ, evalAt_map_eqτ]
  have := Polynomial.hom_eval₂ P (eval₂RingHom (algebraMap K L) ξ) (g : L →+* L') η
  have hc : (g : L →+* L').comp (eval₂RingHom (algebraMap K L) ξ) = eval₂RingHom (algebraMap K L') (g ξ) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [hc] at this
  exact this.symm

/-- A point mapped coordinatewise. -/
def mapPt {L L' : Type} (g : L → L') : PtK3 L → PtK3 L'
  | .inl (ξ, η) => .inl (g ξ, g η)
  | .inr u => .inr (g u)

theorem overPlσP_algHom_iff {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L'] (g : L →ₐ[K] L')
    (v : Place C) (P : PtK3 L) :
    OverPlσP (algebraMap K L') C v (mapPt g P) ↔ OverPlσP (algebraMap K L) C v P := by
  have hinj : Function.Injective g := g.toRingHom.injective
  rcases v with v | w <;> rcases P with ⟨ξ, η⟩ | u
  · show (evalAt _ (g ξ) (g η) = 0 ∧ _) ↔ (evalAt _ ξ η = 0 ∧ _)
    rw [evalAt_algHom, map_eq_zero_iff _ hinj]
    refine and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun b => forall_congr' fun _ =>
      forall_congr' fun _ => ?_)
    rw [evKσ_algHom, map_eq_zero_iff _ hinj]
  · exact Iff.rfl
  · exact Iff.rfl
  · show ((topF C.n _).IsRoot (g u) ∧ _) ↔ ((topF C.n _).IsRoot u ∧ _)
    have he : ∀ Q : K[X], Q.eval₂ (algebraMap K L') (g u) = g (Q.eval₂ (algebraMap K L) u) := fun Q => by
      have := Polynomial.hom_eval₂ Q (algebraMap K L) (g : L →+* L') u
      rw [g.comp_algebraMap] at this
      exact this.symm
    rw [topF_mapP, topF_mapP, IsRoot, IsRoot, eval_map, eval_map, he, map_eq_zero_iff _ hinj]
    refine and_congr Iff.rfl (forall_congr' fun P => forall_congr' fun _ => ?_)
    rw [he, map_eq_zero_iff _ hinj]

theorem finite_overτ {T : Type} [Field T] [IsAlgClosed T] (τ : K →+* T) (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (v : Place C) :
    {P : PtK3 T | OverPlσP τ C v P}.Finite := by
  classical
  rcases v with v | w
  · refine ((ncard_overPlσP C τ v hsm).2.image Sum.inl).subset fun P hP => ?_
    rcases P with q | u
    · exact ⟨q, hP, rfl⟩
    · exact (show False from hP).elim
  · have hne : topF C.n (C.toPoly.map (mapRingHom τ)) ≠ 0 := by
      rw [topF_mapP]; exact ((topF_monic C hC).map _).ne_zero
    refine ((topF C.n (C.toPoly.map (mapRingHom τ))).roots.toFinset.finite_toSet.image Sum.inr).subset
      fun P hP => ?_
    rcases P with q | u
    · exact (show False from hP).elim
    · exact ⟨u, by simpa [Multiset.mem_toFinset, mem_roots hne] using hP.1, rfl⟩

open Classical in
theorem liftDivP_apply_sum {T : Type} [Field T] (τ : K →+* T)
    (hfin : ∀ u, {P | OverPlσP τ C u P}.Finite) (X : Divisor C) (P : PtK3 T) :
    liftDivP C τ X P = ∑ u ∈ X.support, X u * if OverPlσP τ C u P then 1 else 0 := by
  rw [liftDivP, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ptsP_apply C τ u (hfin u)]

/-- **The lift over `K̄` is rational over `K`.** -/
theorem ratK3_liftDivP (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (X : Divisor C) :
    RatK3 K (liftDivP C (algebraMap K Kb) X) := by
  classical
  have hfin := finite_overτ C (algebraMap K Kb) hC hsm
  refine ⟨fun ξ η σ' => ?_, fun u σ' => ?_⟩
  · have hξ : ξ ∈ IntermediateField.adjoin K ({ξ, η} : Set Kb) := IntermediateField.subset_adjoin K _ (by simp)
    have hη : η ∈ IntermediateField.adjoin K ({ξ, η} : Set Kb) := IntermediateField.subset_adjoin K _ (by simp)
    have h1 : ∀ v, OverPlσP (algebraMap K Kb) C v (.inl (σ' ⟨ξ, hξ⟩, σ' ⟨η, hη⟩)) ↔
        OverPlσP (algebraMap K Kb) C v (.inl (ξ, η)) := fun v => by
      have a := overPlσP_algHom_iff C σ' v (.inl (⟨ξ, hξ⟩, ⟨η, hη⟩))
      have b := overPlσP_algHom_iff C (IntermediateField.adjoin K ({ξ, η} : Set Kb)).val v (.inl (⟨ξ, hξ⟩, ⟨η, hη⟩))
      exact a.trans b.symm
    rw [liftDivP_apply_sum C _ hfin, liftDivP_apply_sum C _ hfin]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [if_congr (h1 v) rfl rfl]
  · have hu : u ∈ IntermediateField.adjoin K ({u} : Set Kb) := IntermediateField.subset_adjoin K _ (by simp)
    have h1 : ∀ v, OverPlσP (algebraMap K Kb) C v (.inr (σ' ⟨u, hu⟩)) ↔
        OverPlσP (algebraMap K Kb) C v (.inr u) := fun v => by
      have a := overPlσP_algHom_iff C σ' v (.inr ⟨u, hu⟩)
      have b := overPlσP_algHom_iff C (IntermediateField.adjoin K ({u} : Set Kb)).val v (.inr ⟨u, hu⟩)
      exact a.trans b.symm
    rw [liftDivP_apply_sum C _ hfin, liftDivP_apply_sum C _ hfin]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [if_congr (h1 v) rfl rfl]

end Risch.AlgC.M4.P7
