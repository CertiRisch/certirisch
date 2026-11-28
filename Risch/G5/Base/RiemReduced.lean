import Risch.G5.Base.RiemCore
import Risch.G5.Base.RiemClass
import Risch.G5.Base.RedInfDeg
import Risch.G5.Base.RedBridge
import Mathlib.RingTheory.Jacobson.Ring
import Risch.G5.Base.RiemTors
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! Moved verbatim from `Risch.G5.RiemReduced` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

section SumZero

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

open Classical in
/-- **`deg div c = 0`** on a finite set containing the fibres over the roots of `N(c)` and `∞`. -/
lemma sum_ordZ_zero (n : ℕ) (hn0 : 0 < n) (hnK : (n : K) ≠ 0) (F : K[X]) (c : Fin n → K[X])
    (hc : nrmK n F c ≠ 0) (T : Finset (PtK K)) (hsub : fibOver n F (nrmK n F c) ∪ {none} ⊆ T) :
    ∑ P ∈ T, (if onCurveK n F P then ordZ n F c P else 0) = 0 := by
  classical
  rw [← Finset.sum_subset hsub fun P _ hP => ?_]
  · rw [Finset.sum_union (Finset.disjoint_singleton_right.2 fun h => by
        obtain ⟨ξ, η, he, -⟩ := (mem_fibOver n hn0 F _ hc _).1 h; cases he)]
    rw [Finset.sum_singleton, if_pos (show onCurveK n F none from trivial)]
    have h1 := sum_ordK_fibOver n hnK F c hc
    have h2 : ∑ P ∈ fibOver n F (nrmK n F c), (if onCurveK n F P then ordZ n F c P else 0) =
        (nrmK n F c).natDegree := by
      have : ∀ P ∈ fibOver n F (nrmK n F c), ordK n F c P =
          (((if onCurveK n F P then ordZ n F c P else 0 : ℤ)) : WithTop ℤ) := by
        intro P hP
        obtain ⟨ξ, η, rfl, hon, -⟩ := (mem_fibOver n hn0 F _ hc _).1 hP
        rw [if_pos (show onCurveK n F (some (ξ, η)) from hon)]
        exact ordK_eq_ordZ n hnK F c hc _ hon
      rw [Finset.sum_congr rfl this, ← WithTop.coe_sum] at h1
      exact WithTop.coe_injective h1
    rw [h2]
    have h3 : ordZ n F c none = -((nrmK n F c).natDegree : ℤ) := by
      simp only [ordZ, ordK, if_neg hc]
      exact WithTop.untopD_coe _ _
    rw [h3]; ring
  · rcases P with _ | ⟨ξ, η⟩
    · exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hP
    · split_ifs with hon
      · have hξ : (nrmK n F c).eval ξ ≠ 0 := fun h0 =>
          hP (Finset.mem_union_left _ ((mem_fibOver n hn0 F _ hc _).2 ⟨ξ, η, rfl, hon, h0⟩))
        simp [ordZ, ordK_eq_zero_of_not_root n hnK F c hc ξ η hon hξ]
      · rfl

end SumZero

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Coords

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

end Coords

section Bound

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)

end Bound

lemma degK_zsmul {K : Type*} (r : ℤ) (A : PtK K →₀ ℤ) : degK (r • A) = r * degK A := by
  rw [degK, degK, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp

end Risch.G5
