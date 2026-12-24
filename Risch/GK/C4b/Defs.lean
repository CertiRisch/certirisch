import Risch.GK.M4.P5.Lin
import Risch.Algebraic.Generic.GC.C4b.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): C4b's residue-free system (D1–D4)

Ported from `Risch/GC/C4b/Defs.lean` (ADR 0065 §28.49, route R): `kC`, `sysC`, `algPartC` with a constant field `K` for
`ℚ`; same bodies (`solveF` over `K`, coefficients `List K`). `unkC` has no field in it and is reused
(`Risch.GC.C4b.unkC`). The ℚ file is unchanged. Its original description follows.

* **C4b-D1 `kC`**: `K = max(0, max_j (deg A_j + δ_j) − deg V + 1)`.
* **C4b-D2 `unkC`**: the unknowns `(i, j)`, `j < n`, `i ≤ K − δ_j`.
* **C4b-D3 `sysC`**: M4's P5 columns over `unkC`, solved by `solveF` (a solution or an inconsistency vector).
* **C4b-D4 `algPartC`**: `w = Σ c_{ij} xⁱ B_j`.
-/

set_option autoImplicit false

open CompPoly Risch.GC Risch.GK.GCInt

namespace Risch.GK.C4b

open Risch.GC.C4b (unkC)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- C4b-D1: `K = max(0, max_j (deg A_j + δ_j) − deg V + 1)`. -/
def kC (n : ℕ) (r : BElt K) (δ : List ℤ) : ℕ :=
  ((((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0).foldl max 0)
    - r.d.natDegree + 1).toNat

/-- C4b-D3: P5's columns over `unkC`, solved by `solveF`. -/
def sysC (n : ℕ) (D : DerivW K) (r : BElt K) (δ : List ℤ) : LinW K × List (ℕ × ℕ) :=
  let us := unkC n (kC n r δ) δ
  let cols := us.map (Risch.GK.M4.P5.colP n r.d D)
  let rhs := (List.range n).map fun l => D.E * lget r.c l
  let M := Risch.GK.M1.linBound cols rhs
  (match Risch.Linear.solveF (n * M) cols.length (Risch.GK.M1.linMat n M cols) (Risch.GK.M1.linVec n M rhs) with
  | .inl x => .sol ((List.finRange cols.length).map x)
  | .inr y => .incons ((List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0), us)

/-- C4b-D4: `w = Σ c_{ij} xⁱ B_j` in `FF C`. -/
noncomputable def algPartC (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (us : List (ℕ × ℕ))
    (cs : List K) : FF C :=
  ((us.zip cs).map fun ⟨ij, c⟩ =>
    algebraMap (Polynomial K) (FF C) (Polynomial.C c * Polynomial.X ^ ij.1) * Risch.GC.K.bE C B ij.2).sum

end Risch.GK.C4b
