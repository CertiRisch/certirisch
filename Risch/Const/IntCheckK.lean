import Risch.Const.TotalK
import Risch.Run.IntCheck

/-!
# ADR 0039 M2: the run's `int` answers over `K₀` are checked certificates

Today's `Risch/Run/IntCheck.lean` (P10c) re-typed over `K₀`: the base level's polynomial part
(`derivative_polyIntK`, `deriv_polyIntK`: `polyIntQ`'s with `ℚ ↦ K₀`).
-/

namespace Risch.S2

open Risch Risch.Run Polynomial
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- `polyIntK` integrates `p` (`d/dx`; `derivative_polyIntQ` over `K₀`). -/
theorem derivative_polyIntK (p : Poly K₀) :
    derivative (CompPoly.CPolynomial.toPoly (polyIntK p)) = CompPoly.CPolynomial.toPoly p := by
  ext i
  have hz : ∀ j, p.natDegree < j → p.coeff j = 0 := fun j hj => by
    rw [CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hj
  rw [coeff_derivative, ← CompPoly.CPolynomial.coeff_toPoly, ← CompPoly.CPolynomial.coeff_toPoly,
    polyIntK, CompPoly.CPolynomial.coeff_ofArray]
  generalize hc : CompPoly.CPolynomial.coeff p = c at hz ⊢
  generalize p.natDegree = N at hz ⊢
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases hi : i + 1 < N + 2
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    push_cast
    field_simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none, zero_mul]
    exact (hz i (by omega)).symm

/-- At level 0 over `K₀`, `(∫p)′ = p` (`deriv_polyIntQ` over `K₀`). -/
theorem deriv_polyIntK (p : Poly K₀) :
    letI : Differential K₀ := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C (1 : K₀)) (Frac.mk (RatFn.ofPoly (polyIntK p))) =
      Frac.mk (RatFn.ofPoly p) := by
  let _ : Differential K₀ := ⟨0⟩
  apply (psiF (RingHom.id K₀)).injective
  rw [psiF_deriv (RingHom.id K₀) (fun _ => rfl) 1, psiF_mk, psiF_mk, rm_ofPoly, rm_ofPoly,
    RingHom.id_apply, ← RatFunc.algebraMap_C, monomialDerivation_ι,
    Risch.Rde.implicitDeriv_of_isDdt ⟨Polynomial.C_1, fun c => Derivation.zero_apply c⟩]
  simp only [pm, Polynomial.map_id]
  rw [derivative_polyIntK]

end Risch.S2
