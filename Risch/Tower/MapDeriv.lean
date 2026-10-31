import Risch.DifferentialAlgebra.MonomialDerivation
import Risch.Rational.Transport

/-!
# Mapping monomial derivations along field homs (ADR 0005, P3)

For a field hom `φ : K →+* L` between differential fields that commutes with the
derivations, the induced map `ratFuncMap φ : RatFunc K →+* RatFunc L` (Phase 1, `Risch/Rational/Transport.lean`) carries
`monomialDeriv w` to `monomialDeriv (ratFuncMap φ w)`
(`ratFuncMap_monomialDeriv`). This is what moves a tower's derivation from the
executable levels to a model over any field of constants.
-/

namespace Risch

open Polynomial
open scoped Differential nonZeroDivisors

variable {K L : Type*} [Field K] [Field L]

lemma ratFuncMap_div (φ : K →+* L) (p q : K[X]) :
    ratFuncMap φ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap L[X] (RatFunc L) (p.map φ) / algebraMap L[X] (RatFunc L) (q.map φ) :=
  by rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]

lemma ratFuncMap_X (φ : K →+* L) : ratFuncMap φ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

theorem ratFuncMap_injective (φ : K →+* L) : Function.Injective (ratFuncMap φ) :=
  (ratFuncMap φ).injective

theorem ratFuncMap_surjective (φ : K →+* L) (hφ : Function.Surjective φ) :
    Function.Surjective (ratFuncMap φ) := by
  intro r
  induction r using RatFunc.induction_on with
  | _ p q _ =>
    obtain ⟨p', rfl⟩ := Polynomial.map_surjective φ hφ p
    obtain ⟨q', rfl⟩ := Polynomial.map_surjective φ hφ q
    exact ⟨_, ratFuncMap_div φ p' q'⟩

variable [Differential K] [Differential L]

lemma map_mapCoeffs (φ : K →+* L) (hφ : ∀ k, φ k′ = (φ k)′) (p : K[X]) :
    (Differential.mapCoeffs p).map φ = Differential.mapCoeffs (p.map φ) := by
  ext i
  simp [Differential.coeff_mapCoeffs, Polynomial.coeff_map, hφ]

lemma ratFuncMap_monomialPolyDeriv (φ : K →+* L) (hφ : ∀ k, φ k′ = (φ k)′) (w : RatFunc K)
    (p : K[X]) :
    ratFuncMap φ (monomialPolyDeriv w p) = monomialPolyDeriv (ratFuncMap φ w) (p.map φ) := by
  rw [monomialPolyDeriv, monomialPolyDeriv, map_add, map_mul, ratFuncMap_algebraMap,
    ratFuncMap_algebraMap, map_mapCoeffs φ hφ, Polynomial.derivative_map]

/-- **Transport.** A field hom commuting with the derivations carries
`monomialDeriv w` to `monomialDeriv (ratFuncMap φ w)`. -/
theorem ratFuncMap_monomialDeriv (φ : K →+* L) (hφ : ∀ k, φ k′ = (φ k)′) (w f : RatFunc K) :
    ratFuncMap φ (monomialDeriv w f) = monomialDeriv (ratFuncMap φ w) (ratFuncMap φ f) := by
  induction f using RatFunc.induction_on with
  | _ p q hq =>
    have hq' : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
    rw [← RatFunc.mk_eq_div, monomialDeriv_mk, RatFunc.mk_eq_div, ratFuncMap_div,
      ← RatFunc.mk_eq_div, monomialDeriv_mk, monomialDerivAux, monomialDerivAux, map_div₀,
      map_sub, map_mul, map_mul, map_pow, ratFuncMap_algebraMap, ratFuncMap_algebraMap,
      ratFuncMap_monomialPolyDeriv φ hφ, ratFuncMap_monomialPolyDeriv φ hφ]

end Risch
