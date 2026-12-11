import Risch.AlgC.M4.P7.LiftInfP
import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M4.P6.RedDivP
import Risch.AlgC.M3.ReducedK3

/-!
# ADR 0062 P7 (A2, step 3): points over places

`exists_place_of_pt`: on a curve smooth over `K̄`, a point `(ξ, η)` of `F^τ` whose `ξ` is a root of a nonzero
`q(x)^τ` lies over a finite place: the kernel of evaluation `OC C ≅ K[x,y]/(F) → T` at the point is a nonzero prime
(it contains `q(x)`), hence a height-one prime of the Dedekind domain `OC C`, and P6's `overPlσP_of_hom` applies.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 degK3_add degK3_zsmul)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {T : Type} [Field T] (τ : K →+* T)

theorem exists_place_of_pt
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (ξ η : T) (h0 : evalAt (C.toPoly.map (mapRingHom τ)) ξ η = 0) (q : K[X]) (hq : q ≠ 0)
    (hqξ : q.eval₂ τ ξ = 0) :
    ∃ v : HeightOneSpectrum (OC C), OverPlσP τ C (.inl v) (.inl (ξ, η)) ∧
      ∀ r : K[X], r.eval₂ τ ξ = 0 → algebraMap K[X] (OC C) r ∈ v.asIdeal := by
  classical
  have h0' : eval₂ (eval₂RingHom τ ξ) η C.toPoly = 0 := by rw [← evalAt_map_eqτ]; exact h0
  set ev : AdjoinRoot C.toPoly →+* T := AdjoinRoot.lift (eval₂RingHom τ ξ) η h0'
  set e := RingEquiv.ofBijective (psiD C) ⟨psiD_injective C, psiD_surjective C hsm⟩
  have he : ∀ b, e.symm (psiD C b) = b := fun b => e.symm_apply_apply b
  set g : OC C →+* T := ev.comp e.symm.toRingHom with hg
  -- `q(x)` is in the kernel, and nonzero
  have hqO : algebraMap K[X] (OC C) q = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C q)) := by
    rw [psiD, AdjoinRoot.lift_mk, eval₂_C]
  have hgq : g (algebraMap K[X] (OC C) q) = 0 := by
    change ev (e.symm (algebraMap K[X] (OC C) q)) = 0
    rw [hqO, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, hqξ]
  have hq0 : algebraMap K[X] (OC C) q ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap (OC C) (FF C)) h
    rw [map_zero, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)] at h'
    exact hq ((map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1
      ((map_eq_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective).1 h'))
  -- the height-one prime
  have hprime : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hne : RingHom.ker g ≠ ⊥ := fun hb => hq0 (by
    have : algebraMap K[X] (OC C) q ∈ RingHom.ker g := hgq
    rw [hb] at this; exact this)
  set v : HeightOneSpectrum (OC C) := ⟨RingHom.ker g, hprime, hne⟩
  have hgr : ∀ r : K[X], r.eval₂ τ ξ = 0 → algebraMap K[X] (OC C) r ∈ v.asIdeal := fun r hr => by
    show g (algebraMap K[X] (OC C) r) = 0
    have hrO : algebraMap K[X] (OC C) r = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C r)) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C]
    change ev (e.symm (algebraMap K[X] (OC C) r)) = 0
    rw [hrO, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, hr]
  refine ⟨v, ?_, hgr⟩
  set h : (OC C ⧸ v.asIdeal) →+* T := Ideal.Quotient.lift v.asIdeal g (fun z hz => hz)
  have hK : ∀ c : K, h (Ideal.Quotient.mk v.asIdeal (algebraMap K (OC C) c)) = τ c := fun c => by
    change ev (e.symm (algebraMap K (OC C) c)) = τ c
    have : algebraMap K (OC C) c = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C (Polynomial.C c))) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, eval₂_C]
  have hx : h (Ideal.Quotient.mk v.asIdeal (xOC C)) = ξ := by
    change ev (e.symm (xOC C)) = ξ
    have : xOC C = psiD C (AdjoinRoot.mk C.toPoly (Polynomial.C X)) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_C]; rfl
    rw [this, he, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom, eval₂_X]
  have hy : h (Ideal.Quotient.mk v.asIdeal (yOC C)) = η := by
    change ev (e.symm (yOC C)) = η
    have : yOC C = psiD C (AdjoinRoot.mk C.toPoly X) := by
      rw [psiD, AdjoinRoot.lift_mk, eval₂_X, yOD_eq]
    rw [this, he, AdjoinRoot.lift_mk, eval₂_X]
  have := overPlσP_of_hom C τ v h hK
  rwa [hx, hy] at this

section Lift

/-- The points of `T` over a place (`0` if infinitely many). -/
noncomputable def ptsP (v : Place C) : PtK3 T →₀ ℤ :=
  open Classical in
  if h : {P | OverPlσP τ C v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- **The lift of a divisor to points over `T`.** -/
noncomputable def liftDivP (X : Divisor C) : PtK3 T →₀ ℤ := X.sum fun v m => m • ptsP C τ v

theorem liftDivP_add (X Y : Divisor C) : liftDivP C τ (X + Y) = liftDivP C τ X + liftDivP C τ Y :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem liftDivP_neg (X : Divisor C) : liftDivP C τ (-X) = -liftDivP C τ X := by
  rw [eq_neg_iff_add_eq_zero, ← liftDivP_add, neg_add_cancel]; rfl

theorem liftDivP_sub (X Y : Divisor C) : liftDivP C τ (X - Y) = liftDivP C τ X - liftDivP C τ Y := by
  rw [sub_eq_add_neg, liftDivP_add, liftDivP_neg, ← sub_eq_add_neg]

theorem liftDivP_smul_single (r : ℤ) (A : Place C) :
    liftDivP C τ (r • Finsupp.single A 1) = r • ptsP C τ A := by
  rw [liftDivP, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]
  exact zero_smul _ _

theorem degK3_ptsP (v : Place C) (h : {P | OverPlσP τ C v P}.Finite) :
    degK3 (ptsP C τ v) = (h.toFinset.card : ℤ) := by
  classical
  rw [ptsP, dif_pos h, degK3, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

open Classical in
theorem ptsP_apply (v : Place C) (h : {P | OverPlσP τ C v P}.Finite) (P : PtK3 T) :
    ptsP C τ v P = if OverPlσP τ C v P then 1 else 0 := by
  classical
  rw [ptsP, dif_pos h, Finsupp.finsetSum_apply]
  by_cases hP : OverPlσP τ C v P
  · rw [if_pos hP, Finset.sum_eq_single P (fun Q _ hQ => by rw [Finsupp.single_apply, if_neg hQ])
      (fun hn => absurd ((Set.Finite.mem_toFinset h).2 hP) hn), Finsupp.single_apply, if_pos rfl]
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hP ((Set.Finite.mem_toFinset h).1 hQ)

/-- The lift at a point over a unique place `v`. -/
theorem liftDivP_apply_over (hfin : ∀ u, {P | OverPlσP τ C u P}.Finite) (X : Divisor C) (P : PtK3 T)
    (v : Place C) (hv : OverPlσP τ C v P) (huniq : ∀ u, OverPlσP τ C u P → u = v) :
    liftDivP C τ X P = X v := by
  classical
  rw [liftDivP, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, ptsP_apply C τ _ (hfin _)]
  by_cases hvs : v ∈ X.support
  · rw [Finset.sum_eq_single v (fun u _ hu => by rw [if_neg (fun h => hu (huniq u h)), mul_zero])
      (fun h => absurd hvs h), if_pos hv, mul_one]
  · rw [Finsupp.notMem_support_iff.1 hvs]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [if_neg (fun h => hvs (huniq u h ▸ hu)), mul_zero]

/-- The lift at a point over no place. -/
theorem liftDivP_apply_none (hfin : ∀ u, {P | OverPlσP τ C u P}.Finite) (X : Divisor C) (P : PtK3 T)
    (h : ∀ u, ¬ OverPlσP τ C u P) : liftDivP C τ X P = 0 := by
  classical
  rw [liftDivP, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finsupp.smul_apply, ptsP_apply C τ _ (hfin _), if_neg (h u), smul_zero]

end Lift

end Risch.AlgC.M4.P7
