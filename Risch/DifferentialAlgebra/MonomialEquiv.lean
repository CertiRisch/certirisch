import Risch.DifferentialAlgebra.MonomialExt

/-!
# Every `K(t)` is the model (ADR 0004, T3)

* `isLiouville_of_algEquiv`: `IsLiouville` transfers along a `K`-algebra
  isomorphism that commutes with the derivations. Mathlib's
  `IsLiouville.equiv` needs the target to be algebraic, to deduce the
  commutation; here it is a hypothesis.
* `exists_monomialExt_equiv` (H1): if `t ∈ E` is transcendental over `K`,
  generates `E`, and `t′ = η(t)`, then `E` is differentially isomorphic to
  `MonomialExt K η`, with `t` matching `t`. This is the uniqueness half of
  Bronstein SI-I Thm 3.2.2 (p.81), via `monomialDerivation_unique`.
-/

namespace Risch

open Polynomial
open scoped Differential

section Transfer

variable {F K K' : Type*} [Field F] [Field K] [Field K'] [Differential F] [Differential K]
  [Differential K'] [Algebra F K] [Algebra F K']

/-- **`IsLiouville` transfer** along an isomorphism of differential
`F`-algebras. -/
theorem isLiouville_of_algEquiv [inst : IsLiouville F K] (e : K ≃ₐ[F] K')
    (he : ∀ x, e x′ = (e x)′) : IsLiouville F K' where
  isLiouville a ι _ c hc u v h := by
    have hs : ∀ y, e.symm y′ = (e.symm y)′ := fun y => by
      apply e.injective
      rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    apply inst.isLiouville a ι c hc (e.symm ∘ u) (e.symm v)
    apply_fun e.symm at h
    simpa [AlgEquiv.commutes, map_add, map_sum, map_mul, Differential.logDeriv, map_div₀, hs]
      using h

end Transfer

section Lift

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E]

/-- The `K`-algebra map `K(t) → E` sending `t` to `t`, for `t` transcendental. -/
noncomputable def monomialExtLift {η : K[X]} (t : E) (htr : Transcendental K t) :
    MonomialExt K η →ₐ[K] E :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp htr))

lemma monomialExtLift_injective {η : K[X]} (t : E) (htr : Transcendental K t) :
    Function.Injective (monomialExtLift (η := η) t htr) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp htr)

lemma monomialExtLift_algebraMap {η : K[X]} (t : E) (htr : Transcendental K t) (p : K[X]) :
    monomialExtLift (η := η) t htr (algebraMap K[X] (RatFunc K) p) = aeval t p := by
  have h := RatFunc.liftAlgHom_apply_div (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp htr)) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

lemma monomialExtLift_t {η : K[X]} (t : E) (htr : Transcendental K t) :
    monomialExtLift (η := η) t htr MonomialExt.t = t := by
  have := monomialExtLift_algebraMap (η := η) t htr X
  rw [RatFunc.algebraMap_X, aeval_X] at this
  exact this

lemma monomialExtLift_surjective {η : K[X]} (t : E) (htr : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) :
    Function.Surjective (monomialExtLift (η := η) t htr) := by
  have hle : IntermediateField.adjoin K {t} ≤ (monomialExtLift (η := η) t htr).fieldRange := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨MonomialExt.t, monomialExtLift_t t htr⟩
  intro y
  have hy : y ∈ (monomialExtLift (η := η) t htr).fieldRange := hle (hgen ▸ trivial)
  exact hy

end Lift

section H1

variable {K : Type*} [Field K] [Differential K]
  {E : Type*} [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]

/-- **H1** (Bronstein SI-I Thm 3.2.2, p.81, uniqueness half): every `K(t)`
with `t` transcendental and `t′ = η(t)` is the model. -/
theorem exists_monomialExt_equiv {η : K[X]} (t : E) (htr : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) (ht : t′ = aeval t η) :
    ∃ e : MonomialExt K η ≃ₐ[K] E, e MonomialExt.t = t ∧ ∀ x, e x′ = (e x)′ := by
  let e : MonomialExt K η ≃ₐ[K] E := AlgEquiv.ofBijective (monomialExtLift t htr)
    ⟨monomialExtLift_injective t htr, monomialExtLift_surjective t htr hgen⟩
  have het : e MonomialExt.t = t := monomialExtLift_t t htr
  -- the derivation of `E`, pulled back to `K(t)`, through `e` seen on `RatFunc K`
  let e' : RatFunc K ≃ₐ[K] E := e
  let D : @Derivation ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K)) :=
    @Derivation.mk ℤ (RatFunc K) (RatFunc K) _ _ _
      (Ring.toIntAlgebra (RatFunc K)) (Semiring.toModule)
      (AddCommGroup.toIntModule (RatFunc K))
      (AddMonoidHom.toIntLinearMap
        { toFun := fun x => e'.symm (e' x)′
          map_zero' := by simp
          map_add' := fun x y => by simp })
      (by change e'.symm (e' 1)′ = 0; simp) (by
        intro x y
        change e'.symm (e' (x * y))′ = x • e'.symm (e' y)′ + y • e'.symm (e' x)′
        rw [map_mul, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, AlgEquiv.symm_apply_apply])
  have hD : D = monomialDerivation (algebraMap K[X] (RatFunc K) η) := by
    refine monomialDerivation_unique _ D (fun c => ?_) ?_
    · change e'.symm (e' (algebraMap K (RatFunc K) c))′ = _
      rw [AlgEquiv.commutes, deriv_algebraMap, AlgEquiv.commutes]
    · have het' : e' RatFunc.X = t := het
      change e'.symm (e' RatFunc.X)′ = _
      rw [het', ht, ← het', Polynomial.aeval_algHom_apply e', AlgEquiv.symm_apply_apply,
        ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  refine ⟨e, het, fun x => ?_⟩
  have hx : x′ = D x := by
    rw [hD]
    rfl
  rw [hx]
  change e' (e'.symm (e' x)′) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

end H1

end Risch
