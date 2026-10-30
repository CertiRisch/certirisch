import Risch.Monomial.Normal
import Risch.DifferentialAlgebra.MonomialEquiv
import Risch.DifferentialAlgebra.Monomial

/-!
# From the model to any `E` (ADR 0004, T5)

For `t ∈ E` transcendental over `K` with `t′ = η(t)`, the `K`-algebra map
`ratFuncLift : K(t) → E` commutes with the derivations
(`ratFuncLift_deriv`) and has image `K⟮t⟯` (`adjoin_eq_fieldRange`). So
`t` adds no new constants in `E` iff the model has none
(`noNewConstants_iff_model`). No `hgen` (`K⟮t⟯ = E`) is needed, which is
why H2a and H2b can be proved on the model.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E]
  (t : E) (htr : Transcendental K t)

/-- The `K`-algebra map `K(X) → E`, `X ↦ t` (`monomialExtLift` on `RatFunc K`). -/
noncomputable def ratFuncLift : RatFunc K →ₐ[K] E :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp htr))

local notation "f" => ratFuncLift t htr

lemma ratFuncLift_injective : Function.Injective f :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp htr)

lemma ratFuncLift_div (p q : K[X]) :
    f (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) = aeval t p / aeval t q :=
  RatFunc.liftAlgHom_apply_div _ _ p q

lemma ratFuncLift_algebraMap (p : K[X]) : f (algebraMap K[X] (RatFunc K) p) = aeval t p := by
  simpa using ratFuncLift_div t htr p 1

lemma ratFuncLift_X : f RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap, aeval_X]

variable [Differential K] [Differential E] [DifferentialAlgebra K E] {η : K[X]}

/-- **The lift commutes with the derivations.** -/
theorem ratFuncLift_deriv (ht : t′ = aeval t η) (x : RatFunc K) :
    f (monomialDerivation (algebraMap K[X] (RatFunc K) η) x) = (f x)′ := by
  induction x using RatFunc.induction_on' with
  | _ p q _ =>
    rw [RatFunc.mk_eq_div, Derivation.leibniz_div, monomialDerivation_algebraMap_eq_implicitDeriv,
      monomialDerivation_algebraMap_eq_implicitDeriv, ratFuncLift_div t htr,
      Derivation.leibniz_div]
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, ratFuncLift_algebraMap,
      Differential.deriv_aeval_eq_implicitDeriv t η ht]

omit [Differential K] [Differential E] [DifferentialAlgebra K E] in
/-- `K⟮t⟯` is the image of the lift. -/
theorem adjoin_eq_fieldRange :
    IntermediateField.adjoin K {t} = (ratFuncLift t htr).fieldRange := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨RatFunc.X, ratFuncLift_X t htr⟩
  · rintro _ ⟨x, rfl⟩
    induction x using RatFunc.induction_on' with
    | _ p q _ =>
      change ratFuncLift t htr (RatFunc.mk p q) ∈ _
      rw [RatFunc.mk_eq_div, ratFuncLift_div t htr]
      exact div_mem
        (IntermediateField.algebra_adjoin_le_adjoin K {t} (aeval_mem_adjoin_singleton K t))
        (IntermediateField.algebra_adjoin_le_adjoin K {t} (aeval_mem_adjoin_singleton K t))

include htr in
/-- **`t` adds no new constants iff the model has none.** -/
theorem noNewConstants_iff_model (ht : t′ = aeval t η) :
    NoNewConstants K t ↔ ModelNoNewConstants η := by
  constructor
  · intro h y hy
    obtain ⟨c, hc⟩ := h (f y) (by rw [adjoin_eq_fieldRange t htr]; exact ⟨y, rfl⟩)
      (by rw [← ratFuncLift_deriv t htr ht, hy, map_zero])
    refine ⟨c, ratFuncLift_injective t htr ?_⟩
    rw [← hc]
    exact AlgHom.commutes _ c
  · intro h y hy hy0
    rw [adjoin_eq_fieldRange t htr] at hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨c, hc⟩ := h x (ratFuncLift_injective t htr (by
      rw [ratFuncLift_deriv t htr ht, map_zero]
      exact hy0))
    exact ⟨c, by rw [← hc]; exact (AlgHom.commutes _ c).symm⟩

end Risch
