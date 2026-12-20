import Risch.GC.C6c5.Defs
import Risch.AlgC.M4.P4.S23

/-!
# ADR 0065 C6c-5 (part 2): S12 `exists_algReal_C` (signed text, draft v2)

Statement and docstring verbatim from the signed draft v2 (`~/scratch/adr65/c6c/d5/v2/Draft.lean`). Proved as P4's
`exists_algReal_P`: GI-S9 `exists_gReal_of`, whose hypothesis (irreducibility over `ℚ̄(x)`) comes from `SC`'s
absolute irreducibility (`AbsIrr`: irreducible over `ℚ̄[x]`) by Gauss's lemma for the monic `f`. (The draft's
docstring names C6c-1+2's `chyp_of_accept`; `SC` carries `AbsIrr` itself, which is what that lemma would supply.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.D5

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Polynomial
open scoped Differential Risch

section Run

/-- **C6c-5-S12 `exists_algReal_C` (non-vacuity, checklist item 10).** Every `SC` input has a realization over
`ℚ̄` (as P4's `exists_algReal_P`: GI-S9 `exists_gReal_of` with C6c-1+2's `chyp_of_accept`), so S1/S2's
"in every realization" is not vacuous. -/
theorem exists_algReal_C {inp : AlgInput} (hS : SC inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L) (_ : CharZero L),
      Nonempty (AlgReal inp (AlgebraicClosure ℚ) L) := by
  obtain ⟨-, habs⟩ := hS
  have hirr : Irreducible (inp.C.toPoly.map ((algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ))).comp
      (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) := by
    rw [← Polynomial.map_map]
    exact (Monic.irreducible_iff_irreducible_map_fraction_map (M4.P4.FCk_monic _ inp.C)).1 habs
  obtain ⟨L, i1, i2, i3, i4, ⟨G⟩⟩ := Risch.GCInt.exists_gReal_of (inp := M1.gin inp) hirr
  exact ⟨L, i1, i2, i3, i4, ⟨⟨G.x, G.y, G.x_deriv, G.curve, G.const, G.constants, G.gen⟩⟩⟩

end Run

end Risch.GC.C6c.D5
