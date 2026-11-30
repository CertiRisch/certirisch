import Risch.G5.Base.RiemCore
import Risch.G5.Base.RedMul
import Risch.G5.Base.RedNorm
import Risch.G5.RiemDefs
import Risch.G5.Base.RedInfDeg
import Risch.G5.Base.DivSheet
import Risch.GC.Div.G4b
import Risch.G5.Base.RedNormNe
import Risch.G5.Base.SheetInt
import Risch.JacK.Unram
import Risch.G5.Base.EvQ
import Risch.JacK.DistRoots
import Risch.JacK.UnramLift

/-! Moved verbatim from `Risch.G5.RiemTorsAux` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial IntermediateField

section Iter

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

end Iter

section Frob

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p]

variable [IsAlgClosed K]

end Frob

section DegDiv

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Proof-internal: the affine points over the roots of `N`. -/
noncomputable def fibOver (n : ℕ) (F N : K[X]) : Finset (PtK K) :=
  N.roots.toFinset.biUnion fun ξ => (nthRoots n (F.eval ξ)).toFinset.image fun η => (some (ξ, η) : PtK K)

omit [IsAlgClosed K] in
lemma mem_fibOver (n : ℕ) (hn : 0 < n) (F N : K[X]) (hN : N ≠ 0) (P : PtK K) :
    P ∈ fibOver n F N ↔ ∃ ξ η, P = some (ξ, η) ∧ η ^ n = F.eval ξ ∧ N.eval ξ = 0 := by
  simp only [fibOver, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image, mem_roots hN,
    IsRoot.def, mem_nthRoots hn]
  constructor
  · rintro ⟨ξ, hξ, η, hη, rfl⟩; exact ⟨ξ, η, rfl, hη, hξ⟩
  · rintro ⟨ξ, η, rfl, hη, hξ⟩; exact ⟨ξ, hξ, η, hη, rfl⟩

/-- **The orders over the roots of the norm add up to its degree** (`deg div b = 0` with `∞`). -/
lemma sum_ordK_fibOver (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (b : Fin n → K[X])
    (hN : nrmK n F b ≠ 0) :
    ∑ P ∈ fibOver n F (nrmK n F b), ordK n F b P = (((nrmK n F b).natDegree : ℤ) : WithTop ℤ) := by
  rw [fibOver, Finset.sum_biUnion]
  · have : ∀ ξ ∈ (nrmK n F b).roots.toFinset,
        ∑ P ∈ (nthRoots n (F.eval ξ)).toFinset.image (fun η => (some (ξ, η) : PtK K)), ordK n F b P =
          (((nrmK n F b).rootMultiplicity ξ : ℤ) : WithTop ℤ) := by
      intro ξ _
      rw [Finset.sum_image fun η₁ _ η₂ _ h => by simpa using h]
      exact sum_fibre n hn F b hN ξ
    rw [Finset.sum_congr rfl this, ← WithTop.coe_sum, ← Nat.cast_sum]
    congr 2
    rw [show (∑ ξ ∈ (nrmK n F b).roots.toFinset, (nrmK n F b).rootMultiplicity ξ) =
        ∑ ξ ∈ (nrmK n F b).roots.toFinset, (nrmK n F b).roots.count ξ from
        Finset.sum_congr rfl fun ξ _ => (count_roots _).symm,
      Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  · intro ξ₁ _ ξ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    obtain ⟨η₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨η₂, -, h⟩ := Finset.mem_image.1 h₂
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hne h.1.symm

end DegDiv

section Periodic

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [ExpChar K p] [DecidableEq K]

end Periodic

end Risch.G5
