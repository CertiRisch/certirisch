import Risch.G5.Base.RedMul
import Risch.G5.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Risch.G5.HoloCount
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.GC.Places.Valuation
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Discriminant

/-! Moved verbatim from `Risch.G5.RedCoords` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιK" => algebraMap ℚ[X] (RatFunc ℚ)

lemma sumCX_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (b : Fin n → R) :
    (sumCX b).map φ = sumCX (fun k => φ (b k)) := by
  simp only [sumCX, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

end Risch.G5
