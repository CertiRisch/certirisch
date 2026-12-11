import Risch.AlgC.M4.P7.LiftInfP
import Risch.AlgC.M4.P6.PointsP

/-!
# ADR 0062 P7 (A2, step 3): points over places

`exists_place_of_pt`: on a curve smooth over `K̄`, a point `(ξ, η)` of `F^τ` whose `ξ` is a root of a nonzero
`q(x)^τ` lies over a finite place: the kernel of evaluation `OC C ≅ K[x,y]/(F) → T` at the point is a nonzero prime
(it contains `q(x)`), hence a height-one prime of the Dedekind domain `OC C`, and P6's `overPlσP_of_hom` applies.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {T : Type} [Field T] (τ : K →+* T)

theorem exists_place_of_pt
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (ξ η : T) (h0 : evalAt (C.toPoly.map (mapRingHom τ)) ξ η = 0) (q : K[X]) (hq : q ≠ 0)
    (hqξ : q.eval₂ τ ξ = 0) :
    ∃ v : HeightOneSpectrum (OC C), OverPlσP τ C (.inl v) (.inl (ξ, η)) := by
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
  refine ⟨v, ?_⟩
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

end Risch.AlgC.M4.P7
