import Risch.AlgC.M4.P3.DerivP

/-!
# ADR 0062 P3: P3-D2 `hermP`, Trager's Hermite reduction for class P (signed off 2026-12-09)

Trager's iteration modulo `V` (Trager pp. 44–48), with the admissible choice `U = 1`, `V = rad(g.d·E)` (squarefree,
`E ∣ V`, so condition (4) holds): write `g = A/V^N` (`g.d ∣ V^N`, `N = deg g.d + 1`), and for `k = N − 1, …, 1` solve
system (11) modulo `V` (`Aᵢ ≡ −kV′Bᵢ + T·Σⱼ Bⱼ Mⱼᵢ`, `T = V/E`) by Cramer's rule with the inverse of `det` modulo `V`
(coprime by H3), subtract `(Σ Bᵢ yⁱ / V^k)′`, and divide the numerator by `V`. Then `h = Σₖ Bₖ/V^k` and `r = A/V`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P3

open CompPoly Risch.GC Risch.GCInt

/-- `V = rad(g.d·E)`, made monic (CompPoly's `%` by a non-monic divisor carries `lc⁻¹`). -/
def hermV (C : Curve) (gd : PQ) : PQ :=
  let R := radP (gd * (derivP C).E)
  pC (R.leadingCoeff)⁻¹ * R

/-- System (11)'s matrix for step `k` (`U = 1`): rows `j`, columns `i`, `−kV′·δᵢⱼ + T·Mᵢⱼ`. -/
def sysMat (n k : ℕ) (V T : PQ) (M : Mat) : Mat :=
  (List.range n).map fun j => (List.range n).map fun i =>
    (if i = j then -(pC (k : ℚ) * CPolynomial.derivative V) else 0) + T * mget M i j

/-- `A` with column `i` replaced by the vector `v`. -/
def colReplV (A : Mat) (n i : ℕ) (v : List PQ) : Mat :=
  (List.range n).map fun r => (List.range n).map fun c => if c = i then lget v r else mget A r c

/-- Cramer modulo `V`: `Bᵢ = det(N with column i := A)·det(N)⁻¹ mod V`. -/
def solveModV (n : ℕ) (Nm : Mat) (A : List PQ) (V : PQ) : List PQ :=
  let dinv := (CPolynomial.normXgcd (mdet Nm n) V).2.1
  (List.range n).map fun i => (mdet (colReplV Nm n i A) n * dinv) % V

/-- One step: from the numerator `A` over `V^{k+1}`, the `B` of `(Σ Bᵢ yⁱ/V^k)′` and the new numerator over `V^k`. -/
def hermStep (n : ℕ) (V T : PQ) (M : Mat) (k : ℕ) (A : List PQ) : List PQ × List PQ :=
  let B := solveModV n (sysMat n k V T M) A V
  let S : List PQ := (List.range n).map fun i =>
    V * CPolynomial.derivative (lget B i) - pC (k : ℚ) * CPolynomial.derivative V * lget B i +
      T * ((List.range n).map fun j => lget B j * mget M j i).sum
  (B, (List.range n).map fun i => (lget A i - lget S i) / V)

/-- The loop: steps `k = K, K − 1, …, 1`, accumulating `h`'s numerator over `V^K` (`h = Σₖ Bₖ/V^k`). -/
def hermLoop (n : ℕ) (V T : PQ) (M : Mat) : ℕ → List PQ → List PQ × List PQ
  | 0, A => ([], A)
  | K + 1, A =>
    let st := hermStep n V T M (K + 1) A
    let rest := hermLoop n V T M K st.2
    -- `h = B/V^{K+1} + h'/V^K = (B + V·h')/V^{K+1}`
    (ladd st.1 (lscale V rest.1), rest.2)

/-- **P3-D2 (top-level).** Trager's Hermite reduction on class P: `g = h′ + r`, `r.d` squarefree. -/
def hermP (C : Curve) (g : BElt) : HermW :=
  let n := C.n
  let w := derivP C
  let V := hermV C g.d
  let T := V / w.E
  let N := g.d.natDegree + 1
  let A0 := g.c.map fun c => c * (V ^ N / g.d)
  let L := hermLoop n V T w.M (N - 1) A0
  let bz := CPolynomial.normXgcd V (CPolynomial.derivative V)
  ⟨⟨L.1, V ^ (N - 1)⟩, ⟨L.2, V⟩, bz.2.1, bz.2.2⟩

end Risch.AlgC.M4.P3
