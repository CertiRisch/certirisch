import Risch.GC.C3.Defs
import Risch.GK.M4.P3.HermP
import Risch.GK.GCInt.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3: the producers (D-C3-1, signed off 2026-12-14; untrusted, checked by GI-D1's `checkDeriv`/`checkHerm`)

Ported from `Risch/GC/C3/Defs.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's run
`integrateMCc` and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* **C3-D1 `derivC`**: the derivative matrix on any basis: `E` the least common denominator of the `w_j′` coordinates,
  `M = E·coordinates` (Trager p. 45, "Let `E` be the least common denominator of `wᵢ′`").
* **C3-D2 `hermC`**: P3's Hermite loop (`hermLoop`, `U = 1`, `V = rad(g.d·E)`) with `derivC`.

Verbatim from the signed-off draft (`~/scratch/adr65/c3/draft/Draft.lean`, sha256 `8fd1e205…`), namespace changed.
-/

open CompPoly Risch.GC.K Risch.GK.GCInt Risch.GK.M4.P3
open Risch.GC
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding coord derivC hermC hermVw lcmP monicP nmT wnum


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `P_j`: the power-basis coordinates of `R·d_j²·w_j′` (`F_y·Q ≡ R mod F`, so `y′ = −F_x·Q/R`). -/
def wnum (C : Curve K) (B : OrderBasis K) (j : ℕ) : List (Poly K) :=
  let N := B.num.getD j []
  let d := lget B.den j
  let fxQ := yreduce C.n C.low (lmul (ldx (fL C)) (qP C))
  yreduce C.n C.low (ladd (lscale (resP C) (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
    (lscale (-d) (lmul (ldy N) fxQ)))

/-- `(Nmᵀ)`, `Nm_{kl}` the `y^l`-coefficient of `num_k`. -/
def nmT (B : OrderBasis K) (n : ℕ) : Mat K :=
  (List.range n).map fun l => (List.range n).map fun k => lget (B.num.getD k []) l

/-- Monic normalization. -/
def monicP (p : (Poly K)) : (Poly K) := pCK (p.leadingCoeff)⁻¹ * p

/-- The coordinate `(num, den)` of `w_j′` on `w_k` (Cramer), reduced by the gcd. -/
def coord (C : Curve K) (B : OrderBasis K) (j k : ℕ) : (Poly K) × (Poly K) :=
  let n := C.n
  let num := lget B.den k * mdet (colReplV (nmT B n) n k (wnum C B j)) n
  let den := resP C * lget B.den j * lget B.den j * mdet (nmT B n) n
  let g := (CPolynomial.normXgcd num den).1
  if num = 0 then (0, 1) else (num / g, den / g)

def lcmP (a b : (Poly K)) : (Poly K) := monicP (a * b / (CPolynomial.normXgcd a b).1)

/-- **C3-D1 (draft).** `E` = the least common denominator of the `w_j′` coordinates, `M = E·coordinates`. -/
def derivC (C : Curve K) (B : OrderBasis K) : DerivW K :=
  let n := C.n
  let cs := (List.range n).map fun j => (List.range n).map fun k => coord C B j k
  let E := cs.foldl (fun acc row => row.foldl (fun a c => lcmP a c.2) acc) 1
  ⟨E, cs.map fun row => row.map fun c => c.1 * E / c.2⟩

def hermVw (E gd : (Poly K)) : (Poly K) := monicP (radP (gd * E))

/-- **C3-D2 (draft).** `hermP` with `derivC`: the same loop (`hermLoop`, `U = 1`, `V = rad(g.d·E)`). -/
def hermC (C : Curve K) (B : OrderBasis K) (g : BElt K) : HermW K :=
  let n := C.n
  let w := derivC C B
  let V := hermVw w.E g.d
  let T := V / w.E
  let N := g.d.natDegree + 1
  let A0 := g.c.map fun c => c * (V ^ N / g.d)
  let L := hermLoop n V T w.M (N - 1) A0
  let bz := CPolynomial.normXgcd V (CPolynomial.derivative V)
  ⟨⟨L.1, V ^ (N - 1)⟩, ⟨L.2, V⟩, bz.2.1, bz.2.2⟩

end Risch.GK.C3
