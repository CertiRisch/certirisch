import Risch.AlgC.M4.P7.LiftRatP

/-!
# ADR 0062 P7 (A2, step 7): point counts and degrees independent of the point field

Over any algebraically closed `T ⊇ K`, the points over a finite place `v` number `[κ(v) : K]` (P6's `ncard_overPlσP`),
and the points over a place at infinity `w` are the points `(0, u)` of `C.atInf` over `w`, so they number `[κ(w) : K]`.
So `deg X_T = Σ_v X(v)·cnt(v)` with `cnt` independent of `T` (`degK3_liftDivP_eq`), and every place has a point.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The number of points over a place (a residue degree). -/
noncomputable def cntP : Place C → ℕ
  | .inl v => Module.finrank K (OC C ⧸ v.asIdeal)
  | .inr w => Module.finrank K (OC C.atInf ⧸ w.1.asIdeal)

theorem cntP_pos (v : Place C) : 0 < cntP C v := by
  rcases v with v | w
  · have := v.isMaximal
    letI := Ideal.Quotient.field v.asIdeal
    haveI := kappa_finite C v
    exact Module.finrank_pos
  · have : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
    have := w.1.isMaximal
    letI := Ideal.Quotient.field w.1.asIdeal
    haveI := kappa_finite C.atInf w.1
    exact Module.finrank_pos

variable {T : Type} [Field T] [IsAlgClosed T] (τ : K →+* T)

theorem ncard_over (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (v : Place C) :
    {P : PtK3 T | OverPlσP τ C v P}.ncard = cntP C v := by
  classical
  rcases v with v | w
  · have hset : {P : PtK3 T | OverPlσP τ C (.inl v) P} = Sum.inl '' {q : T × T | OverPlσP τ C (.inl v) (.inl q)} := by
      ext P; rcases P with q | u
      · simp
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun h => (show False from h).elim, fun ⟨_, _, h⟩ => (Sum.inl_ne_inr h).elim⟩
    rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, (ncard_overPlσP C τ v hsm).1]; rfl
  · have : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
    have hsmI := smoothProjP_atInf C hC hsq hsm
    -- points over `w` ↔ points of `C.atInf` over `w.1`, which all have `t = 0`
    have ht : ∀ q : T × T, OverPlσP τ C.atInf (.inl w.1) (.inl q) → q.1 = 0 := by
      rintro ⟨ξ, η⟩ hq
      have hX : algebraMap K[X] (OC C.atInf) X ∈ w.1.asIdeal := w.2
      obtain ⟨h, hK, hx, -⟩ := exists_hom_of_overPlσP C.atInf τ w.1 hsmI ξ η hq
      show ξ = 0
      rw [← hx]
      have : xOC C.atInf = algebraMap K[X] (OC C.atInf) X := rfl
      rw [this, Ideal.Quotient.eq_zero_iff_mem.2 hX, map_zero]
    have hset : {P : PtK3 T | OverPlσP τ C (.inr w) P} =
        (fun q : T × T => (Sum.inr q.2 : PtK3 T)) '' {q : T × T | OverPlσP τ C.atInf (.inl w.1) (.inl q)} := by
      ext P; rcases P with q | u
      · simp only [Set.mem_setOf_eq, Set.mem_image]
        exact ⟨fun h => (show False from h).elim, fun ⟨_, _, h⟩ => (Sum.inr_ne_inl h).elim⟩
      · simp only [Set.mem_setOf_eq, Set.mem_image, Sum.inr.injEq]
        constructor
        · intro h
          exact ⟨(0, u), (overPlσP_inf_iff_P τ C hC hsq w u).1 h, rfl⟩
        · rintro ⟨⟨ξ, η⟩, hq, rfl⟩
          have h0 : ξ = 0 := ht _ hq
          subst h0
          exact (overPlσP_inf_iff_P τ C hC hsq w η).2 hq
    have hinj : Set.InjOn (fun q : T × T => (Sum.inr q.2 : PtK3 T))
        {q : T × T | OverPlσP τ C.atInf (.inl w.1) (.inl q)} := fun a ha b hb hab => by
      have h1 := ht a ha; have h2 := ht b hb
      simp only [Sum.inr.injEq] at hab
      exact Prod.ext (h1.trans h2.symm) hab
    rw [hset, hinj.ncard_image, (ncard_overPlσP C.atInf τ w.1 hsmI).1]; rfl

theorem degK3_liftDivP_eq (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (X : Divisor C) :
    degK3 (liftDivP C τ X) = X.sum fun v m => m * (cntP C v : ℤ) := by
  classical
  rw [liftDivP, Finsupp.sum, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfin := finite_overτ C τ hC hsm v
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK3, degK3_ptsP C τ v hfin,
    ← Set.ncard_eq_toFinset_card _ hfin, ncard_over C τ hC hsq hsm v]

end Risch.AlgC.M4.P7
