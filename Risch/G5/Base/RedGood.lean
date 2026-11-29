import Risch.G5.Base.RedFibre
import Risch.G5.Base.RootSep
import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Risch.G5.HoloCount
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant
import Risch.GC.Places.Ideal
import Risch.JacK.ResAlgClosed

/-! Moved verbatim from `Risch.G5.RedGood` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- Over an algebraically closed field, `sF + tF′ = 1` and `deg F ≥ 1` give a simple root. -/
lemma exists_simple_root {K : Type*} [Field K] [IsAlgClosed K] (F s t : K[X])
    (hst : s * F + t * derivative F = 1) (hdeg : 1 ≤ F.natDegree) :
    ∃ a : K, X - C a ∣ F ∧ ¬ (X - C a) ^ 2 ∣ F := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root F (by
    rw [degree_eq_natDegree (by rintro rfl; simp at hdeg)]; exact_mod_cast (by omega : F.natDegree ≠ 0))
  refine ⟨a, dvd_iff_isRoot.2 ha, fun ⟨g, hg⟩ => ?_⟩
  have hd : (derivative F).eval a = 0 := by
    rw [hg, derivative_mul, derivative_pow]; simp
  have := congrArg (eval a) hst
  rw [eval_add, eval_mul, eval_mul, ha.eq_zero, hd, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

end Risch.G5
