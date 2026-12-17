import Risch.GC.C6.C5c5.BranchA
import Risch.GC.C5c.RiemannDivOf

/-!
# ADR 0065 C6-7de-E3: the place at a point (§25.3; signed draft `a64cde01…`)

A point `(x_A, a)` passing `checkPtAK` is a place: the kernel of its character `chiA : O → K` (S11′, ported in
`BranchA`) is a prime (its target is a field), nonzero (it contains `x − x_A`), and contains `x − x_A` and every
`wᵢ − aᵢ`: `IsPlaceAK`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial IsDedekindDomain

/-- **C6-7de-E3 (`exists_placeAK`).** A point passing `checkPtAK` is a place: the kernel of its character
`O → K` (S11′'s `chiA`, ported). -/
theorem exists_placeAK {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) :
    ∃ vA : HeightOneSpectrum (Risch.GC.K.OC C), IsPlaceAK C B vA xA a := by
  classical
  set χ := chiA hA xA a hPA
  have hxmem : algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, chiA_algebraMap]; simp
  have hne : RingHom.ker χ ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hxmem
    have h0 := congrArg (fun z : Risch.GC.K.OC C => (z : FF C)) hxmem
    simp only [ZeroMemClass.coe_zero] at h0
    have h1 : algebraMap K[X] (FF C) (X - Polynomial.C xA) = 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]; exact h0
    exact Risch.GC.C5c.algebraMap_poly_ne_zero (C := C) (X_sub_C_ne_zero xA) h1
  refine ⟨⟨RingHom.ker χ, RingHom.ker_isPrime χ, hne⟩, hxmem, fun i z hz => ?_⟩
  change χ z = 0
  have hz' : z = ⟨B.elemR C i, elemR_mem_OC hA i⟩ - algebraMap K[X] (Risch.GC.K.OC C) (Polynomial.C (a.getD i 0)) := by
    apply Subtype.ext
    rw [hz, AddSubgroupClass.coe_sub]
    congr 1
  rw [hz', χ.map_sub, chiA_elemR, chiA_algebraMap, Polynomial.eval_C, sub_self]

end Risch.GC.C5c.OverK
