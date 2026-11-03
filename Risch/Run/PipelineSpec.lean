import Risch.Run.Pipeline

/-!
# The pipeline is sound (ADR 0005 P10b; row 7 on `Lvl`, one level)

`pipeline_spec`: an answer the pipeline returns, mapped to any model `k(t)` along a differential
`φ : K →+* k` (then `ψ = ratFuncMap φ ∘ toRF` on `Frac K`), passes `Check` and **spans**, provided
the level-below oracle's answers (mapped) span. The proof goes as follows:
- `Check` comes from the executable `ansCheckX` and `check_map_iff` (A17);
- `Spans` comes from `chain_hsound` on the model chain built from the checked witnesses, through
  A1–A19.

`paramAns_spec` (the induction on the tower) instantiates it.
-/

namespace Risch.Run

open Polynomial Risch.Rde CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

section Helpers

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k]

/-- The map `Frac K → k(t)`. -/
noncomputable def psiF (φ : K →+* k) : Frac K →+* RatFunc k := (ratFuncMap φ).comp Frac.toRFHom

theorem psiF_apply (φ : K →+* k) (a : Frac K) : psiF φ a = rm φ a.1 := rfl

theorem psiF_C (φ : K →+* k) (x : K) : psiF φ (Frac.C x) = algebraMap k (RatFunc k) (φ x) := by
  change ratFuncMap φ (Frac.toRF (Frac.C x)) = _
  rw [Frac.toRF_C, ratFuncMap_C, RatFunc.algebraMap_eq_C]

theorem psiF_mk (φ : K →+* k) (f : RatFn K) : psiF φ (Frac.mk f) = rm φ f := by
  change ratFuncMap φ (Frac.toRF (Frac.mk f)) = _
  rw [Frac.toRF_mk]; rfl

theorem psiF_deriv [Differential K] [Differential k] (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′)
    (η₀ : K) (a : Frac K) :
    psiF φ (Frac.derivation (CPolynomial.C η₀) a) =
      monomialDerivation (RatFunc.C (φ η₀)) (psiF φ a) := by
  change ratFuncMap φ (Frac.toRF (Frac.derivation _ a)) = _
  erw [Frac.toRF_derivation]
  rw [ratFuncMap_monomialDeriv _ hD, Frac.tpRF_C, ratFuncMap_C]
  rfl

variable [DecidableEq k]

theorem polyRowsX_map (φ : K →+* k) {m : ℕ} (v : Fin m → Poly K) :
    (polyRowsX v).map (fun w j => φ (w j)) = polyRows (fun i => pm φ (v i)) := by
  simp only [polyRowsX, polyRows, List.map_map, natDegree_pm]
  refine List.map_congr_left fun j _ => ?_
  funext i
  simp [coeff_pm]

end Helpers

end Risch.Run
