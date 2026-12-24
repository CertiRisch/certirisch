import Risch.AlgC.M4.P3.HermP
import Risch.GK.M4.P3.DerivP

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0062 P3: P3-D2 `hermP`, Trager's Hermite reduction for class P (signed off 2026-12-09)

Ported from `Risch/AlgC/M4/P3/HermP.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class
C's class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same
bodies and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

Trager's iteration modulo `V` (Trager pp. 44–48), with the admissible choice `U = 1`, `V = rad(g.d·E)` (squarefree,
`E ∣ V`, so condition (4) holds): write `g = A/V^N` (`g.d ∣ V^N`, `N = deg g.d + 1`), and for `k = N − 1, …, 1` solve
system (11) modulo `V` (`Aᵢ ≡ −kV′Bᵢ + T·Σⱼ Bⱼ Mⱼᵢ`, `T = V/E`) by Cramer's rule with the inverse of `det` modulo `V`
(coprime by H3), subtract `(Σ Bᵢ yⁱ / V^k)′`, and divide the numerator by `V`. Then `h = Σₖ Bₖ/V^k` and `r = A/V`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P3

open Risch.AlgC.M4.P3 hiding colReplV hermLoop hermStep solveModV sysMat

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open CompPoly Risch.GC.K Risch.GK.GCInt
open Risch.GC

/-- System (11)'s matrix for step `k` (`U = 1`): rows `j`, columns `i`, `−kV′·δᵢⱼ + T·Mᵢⱼ`. -/
def sysMat (n k : ℕ) (V T : (Poly K)) (M : Mat K) : Mat K :=
  (List.range n).map fun j => (List.range n).map fun i =>
    (if i = j then -(pCK (k : K) * CPolynomial.derivative V) else 0) + T * mget M i j

/-- `A` with column `i` replaced by the vector `v`. -/
def colReplV (A : Mat K) (n i : ℕ) (v : List (Poly K)) : Mat K :=
  (List.range n).map fun r => (List.range n).map fun c => if c = i then lget v r else mget A r c

/-- Cramer modulo `V`: `Bᵢ = det(N with column i := A)·det(N)⁻¹ mod V`. -/
def solveModV (n : ℕ) (Nm : Mat K) (A : List (Poly K)) (V : (Poly K)) : List (Poly K) :=
  let dinv := (CPolynomial.normXgcd (mdet Nm n) V).2.1
  (List.range n).map fun i => (mdet (colReplV Nm n i A) n * dinv) % V

/-- One step: from the numerator `A` over `V^{k+1}`, the `B` of `(Σ Bᵢ yⁱ/V^k)′` and the new numerator over `V^k`. -/
def hermStep (n : ℕ) (V T : (Poly K)) (M : Mat K) (k : ℕ) (A : List (Poly K)) : List (Poly K) × List (Poly K) :=
  let B := solveModV n (sysMat n k V T M) A V
  let S : List (Poly K) := (List.range n).map fun i =>
    V * CPolynomial.derivative (lget B i) - pCK (k : K) * CPolynomial.derivative V * lget B i +
      T * ((List.range n).map fun j => lget B j * mget M j i).sum
  (B, (List.range n).map fun i => (lget A i - lget S i) / V)

/-- The loop: steps `k = Kc, Kc − 1, …, 1`, accumulating `h`'s numerator over `V^Kc` (`h = Σₖ Bₖ/V^k`). -/
def hermLoop (n : ℕ) (V T : (Poly K)) (M : Mat K) : ℕ → List (Poly K) → List (Poly K) × List (Poly K)
  | 0, A => ([], A)
  | Kc + 1, A =>
    let st := hermStep n V T M (Kc + 1) A
    let rest := hermLoop n V T M Kc st.2
    -- `h = B/V^{Kc+1} + h'/V^Kc = (B + V·h')/V^{Kc+1}`
    (ladd st.1 (lscale V rest.1), rest.2)

end Risch.GK.M4.P3
