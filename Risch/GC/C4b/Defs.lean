import Risch.GC.C4b.FinBound
import Risch.AlgC.M4.P5.Lin
import Risch.AlgC.M1.PrinInvOf

/-!
# ADR 0065 C4b: the residue-free system (D1–D4, signed off 2026-12-14, ADR §16.9)

Verbatim from the signed-off draft (`~/scratch/adr65/c4b/draft-v1-frozen/Draft.lean`, sha256 `f4a1a452…`), namespace
changed.
* **C4b-D1 `kC`**: `K = max(0, max_j (deg A_j + δ_j) − deg V + 1)`.
* **C4b-D2 `unkC`**: the unknowns `(i, j)`, `j < n`, `i ≤ K − δ_j`.
* **C4b-D3 `sysC`**: M4's P5 columns over `unkC`, solved by `solveF` (a solution or an inconsistency vector).
* **C4b-D4 `algPartC`**: `w = Σ c_{ij} xⁱ B_j`.
-/

open CompPoly Risch.GC Risch.GCInt Risch.GC.C3 Risch.GC.C4

namespace Risch.GC.C4b

/-- C4b-D1: `K = max(0, max_j (deg A_j + δ_j) − deg V + 1)`. -/
def kC (n : ℕ) (r : BElt) (δ : List ℤ) : ℕ :=
  ((((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0).foldl max 0)
    - r.d.natDegree + 1).toNat

/-- C4b-D2: the unknowns `(i, j)`, `j < n`, `i ≤ K − δ_j`. -/
def unkC (n K : ℕ) (δ : List ℤ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (((K : ℤ) - δ.getD j 0 + 1).toNat)).map fun i => (i, j)

/-- C4b-D3: P5's columns over `unkC`, solved by `solveF`. -/
def sysC (n : ℕ) (D : DerivW) (r : BElt) (δ : List ℤ) : LinW × List (ℕ × ℕ) :=
  let us := unkC n (kC n r δ) δ
  let cols := us.map (Risch.AlgC.M4.P5.colP n r.d D)
  let rhs := (List.range n).map fun l => D.E * lget r.c l
  let M := Risch.AlgC.M1.linBound cols rhs
  (match Risch.Linear.solveF (n * M) cols.length (Risch.AlgC.M1.linMat n M cols) (Risch.AlgC.M1.linVec n M rhs) with
  | .inl x => .sol ((List.finRange cols.length).map x)
  | .inr y => .incons ((List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0), us)

/-- C4b-D4: `w = Σ c_{ij} xⁱ B_j` in `FF C`. -/
noncomputable def algPartC (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (us : List (ℕ × ℕ)) (cs : List ℚ) : FF C :=
  ((us.zip cs).map fun ⟨ij, c⟩ =>
    algebraMap (Polynomial ℚ) (FF C) (Polynomial.C c * Polynomial.X ^ ij.1) * Risch.GC.K.bE C B ij.2).sum

end Risch.GC.C4b
