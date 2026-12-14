import Risch.AlgC.M4.P3.HermP
import Risch.GC.R2Prod

/-!
# ADR 0065 C3: the producers (D-C3-1, signed off 2026-12-14; untrusted, checked by GI-D1's `checkDeriv`/`checkHerm`)

* **C3-D1 `derivC`**: the derivative matrix on any basis: `E` the least common denominator of the `w_j′` coordinates,
  `M = E·coordinates` (Trager p. 45, "Let `E` be the least common denominator of `wᵢ′`").
* **C3-D2 `hermC`**: P3's Hermite loop (`hermLoop`, `U = 1`, `V = rad(g.d·E)`) with `derivC`.

Verbatim from the signed-off draft (`~/scratch/adr65/c3/draft/Draft.lean`, sha256 `8fd1e205…`), namespace changed.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC.M4.P3

namespace Risch.GC.C3


/-- `P_j`: the power-basis coordinates of `R·d_j²·w_j′` (`F_y·Q ≡ R mod F`, so `y′ = −F_x·Q/R`). -/
def wnum (C : Curve) (B : OrderBasis) (j : ℕ) : List PQ :=
  let N := B.num.getD j []
  let d := lget B.den j
  let fxQ := yreduce C.n C.low (lmul (ldx (fL C)) (qP C))
  yreduce C.n C.low (ladd (lscale (resP C) (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
    (lscale (-d) (lmul (ldy N) fxQ)))

/-- `(Nmᵀ)`, `Nm_{kl}` the `y^l`-coefficient of `num_k`. -/
def nmT (B : OrderBasis) (n : ℕ) : Mat :=
  (List.range n).map fun l => (List.range n).map fun k => lget (B.num.getD k []) l

/-- Monic normalization. -/
def monicP (p : PQ) : PQ := pC (p.leadingCoeff)⁻¹ * p

/-- The coordinate `(num, den)` of `w_j′` on `w_k` (Cramer), reduced by the gcd. -/
def coord (C : Curve) (B : OrderBasis) (j k : ℕ) : PQ × PQ :=
  let n := C.n
  let num := lget B.den k * mdet (colReplV (nmT B n) n k (wnum C B j)) n
  let den := resP C * lget B.den j * lget B.den j * mdet (nmT B n) n
  let g := (CPolynomial.normXgcd num den).1
  if num = 0 then (0, 1) else (num / g, den / g)

def lcmP (a b : PQ) : PQ := monicP (a * b / (CPolynomial.normXgcd a b).1)

/-- **C3-D1 (draft).** `E` = the least common denominator of the `w_j′` coordinates, `M = E·coordinates`. -/
def derivC (C : Curve) (B : OrderBasis) : DerivW :=
  let n := C.n
  let cs := (List.range n).map fun j => (List.range n).map fun k => coord C B j k
  let E := cs.foldl (fun acc row => row.foldl (fun a c => lcmP a c.2) acc) 1
  ⟨E, cs.map fun row => row.map fun c => c.1 * E / c.2⟩

def hermVw (E gd : PQ) : PQ := monicP (radP (gd * E))

/-- **C3-D2 (draft).** `hermP` with `derivC`: the same loop (`hermLoop`, `U = 1`, `V = rad(g.d·E)`). -/
def hermC (C : Curve) (B : OrderBasis) (g : BElt) : HermW :=
  let n := C.n
  let w := derivC C B
  let V := hermVw w.E g.d
  let T := V / w.E
  let N := g.d.natDegree + 1
  let A0 := g.c.map fun c => c * (V ^ N / g.d)
  let L := hermLoop n V T w.M (N - 1) A0
  let bz := CPolynomial.normXgcd V (CPolynomial.derivative V)
  ⟨⟨L.1, V ^ (N - 1)⟩, ⟨L.2, V⟩, bz.2.1, bz.2.2⟩

end Risch.GC.C3
