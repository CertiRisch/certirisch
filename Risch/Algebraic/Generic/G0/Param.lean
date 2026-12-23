import Mathlib.FieldTheory.RatFunc.IntermediateField
import Risch.DifferentialAlgebra.Elementary
import Risch.Structure.Switch
import Risch.Tower.ModelOver

universe u

/-!
# Generic declarations from `Param`

The declarations of `Risch.G0.Param` (G0-Q: the certificate's meaning (ADR 0009, stage S2: G1, G1b, G8)) that do not
depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the
generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

namespace Risch.G0
open Polynomial
open scoped Differential
section Core
variable {k : Type*} [Field k]
variable {A : RatFunc k}

/-- A subfield of `k(t)` containing the constants and `t` is everything. -/
lemma subfield_top (S : Subfield (RatFunc k)) (hC : ∀ c, RatFunc.C c ∈ S)
    (hX : RatFunc.X ∈ S) : S = ⊤ :=
  subfield_eq_top_of_C_X S hC hX

end Core
end Risch.G0

namespace Risch.G0
open Polynomial
open scoped Differential
section Core
variable {k : Type*} [Field k]

/-- Two ring homs out of `k(t)` that agree on the constants and on `t` are equal. -/
lemma ringHom_ext_RF {L : Type*} [Field L] {f g : RatFunc k →+* L}
    (hC : ∀ c, f (RatFunc.C c) = g (RatFunc.C c)) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have h := subfield_top (f.eqLocusField g) hC hX
  ext z
  have : z ∈ f.eqLocusField g := h ▸ Subfield.mem_top z
  exact this

end Core
end Risch.G0
