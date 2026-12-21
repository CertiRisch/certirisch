import Risch.AlgC.M2.RB.RemDefs

/-!
# ADR 0065 C7a speed-up: `remBlocks` with the `z`-norm matrix's entries computed once (`@[csimp]`)

Compiled code only (the lead, 2026-12-20; known debt `2026-12-19-c7a-pseudoelliptic-time`). In the
signed body M2-D18 `remBlocks` (ADR 0058 part B), each term's `ldTr` reads the matrix `zMat μ N`
through Mathlib's `Matrix.det` and `Matrix.adjugate` (sums over permutations), and `zMat` is a function:
every read of an entry recomputes `(zʲ·N) mod μ`. `ldTrF` computes the `d` columns `(zʲ·N) mod μ` once
into an array (`zCols`) and reads the entries from it, for both the determinant and the adjugate's
column. `remBlocks_eq_F` proves `remBlocks = remBlocksF`, so the signed definition, its statements and
its proofs are unchanged; the `@[csimp]` changes only the compiled code of definitions compiled after
this file is imported. The determinant itself is unchanged (still Mathlib's).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1

/-- The columns `(zʲ·N) mod μ`, `j < deg μ`, in an array. -/
def zCols (μ : PQ) (N : ZQ) : Array ZQ :=
  ((List.range μ.natDegree).map fun j => (CPolynomial.X ^ j * N).modByMonic (zLift μ)).toArray

theorem zMat_eq_cols (μ : PQ) (N : ZQ) :
    zMat μ N = (fun (i j : Fin μ.natDegree) => ((zCols μ N).getD (j : ℕ) 0).coeff (i : ℕ) :
      Matrix (Fin μ.natDegree) (Fin μ.natDegree) PQ) := by
  funext i j
  simp only [zMat, zCols, Risch.GC.array_getD_toArray', List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]

/-- `ldTr` with the `z`-norm matrix read from `zCols` (computed once per term). -/
def ldTrF (n : ℕ) (T μ c : PQ) (X : Fin n → ZQ) : BElt :=
  if hn : 0 < n then
    if hd : 0 < μ.natDegree then
      let M := mulMatG n (CPolynomial.C T) X
      let N := M.det
      let w : Fin n → ZQ := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatG n (CPolynomial.C T) (yDer n T X)).mulVec w
      let cs := zCols μ N
      let Z : Matrix (Fin μ.natDegree) (Fin μ.natDegree) PQ := fun i j => (cs.getD (j : ℕ) 0).coeff (i : ℕ)
      let S : ZQ := ∑ i : Fin μ.natDegree, CPolynomial.C (Z.adjugate i ⟨0, hd⟩) * CPolynomial.X ^ (i : ℕ)
      ⟨(List.range n).map (fun k => if h : k < n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        pC (n : ℚ) * T * Z.det⟩
    else bZero n
  else bZero n

theorem ldTr_eq_F : @ldTr = @ldTrF := by
  funext n T μ c X
  simp only [ldTr, ldTrF, zInv]
  rw [zMat_eq_cols]

/-- `ldTerms` through `ldTrF`. -/
def ldTermsF (n : ℕ) (T μ : PQ) (cu : PQ × AElt) : List (BElt × ℚ) :=
  [(ldTrF n T μ cu.1 (yCoords n T cu.2.num), 1), (ldTrF n T μ cu.1 (yConst n (zqOf cu.2.den)), -1)]

/-- `remBlocks` through `ldTermsF`. -/
def remBlocksF (J : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  let n := J.C.n
  let T := (superF J.C).getD 0
  let start := bsub n (gFull J) (ratB n (ratLd2 J)) 1
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsF n T fe.1 cu).foldl
      (fun g ta => bsub n g ta.1 ta.2) g) start

/-- **`remBlocks = remBlocksF`** (compiled code only). -/
@[csimp] theorem remBlocks_eq_F : @remBlocks = @remBlocksF := by
  funext J blocks
  simp only [remBlocks, remBlocksF, ldTerms, ldTermsF, ldTr_eq_F]

end Risch.AlgC.M2
