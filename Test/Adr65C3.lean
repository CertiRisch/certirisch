import Risch.GC.C3.HermC

/-!
# ADR 0065 C3: Hermite reduction on C1's basis, run and checked

`derivC` and `hermC` (C3-D1/D2) on C1's bases (`Risch.GC.R2.finite`) of the cusp `y² = x³`, the tacnode
`y⁴ + y² − x⁴`, the triple-point cubic and the smooth cubic `y³ = x³ + 1`. Every output passes the real `checkDeriv`
and `checkHerm` (GI-D1), and `E` is squarefree and nonconstant (Trager's Lemma [1]). On the cusp `E = x` exactly.
Degenerate integrands: zero numerator, constant denominator, a denominator coprime to `E`, a square factor.

Negative controls (rule 9): `M` perturbed, `E·x`, `h` perturbed, `r.d²` are rejected by the checkers.
-/

namespace Adr65C3
open Risch.GC Risch.GCInt Risch.GC.C3 CompPoly
def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def Ccusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def Ctac : Curve := ⟨4, [oz [0, 0, 0, 0, -1], 0, 1, 0]⟩
def Ctri : Curve := ⟨3, [oz [0, 0, 0, 0, -6, 1, 10, 0, -4, -1], 0, 0]⟩
def CF : Curve := ⟨3, [oz [-1, 0, 0, -1], 0, 0]⟩
def sqf (p : PQ) : Bool := (CPolynomial.normXgcd p (CPolynomial.derivative p)).1.natDegree == 0
def e (n i : ℕ) (d : PQ) (c : PQ := 1) : BElt := ⟨(List.range n).map fun k => if k = i then c else 0, d⟩
def ok (C : Curve) (gs : List BElt) : Bool :=
  match Risch.GC.R2.finite C with
  | some (B, _) => let w := derivC C B
      checkDeriv C B w && sqf w.E && w.E.natDegree > 0 && gs.all fun g => checkHerm C B w g (hermC C B g)
  | none => false
#guard ok Ccusp [e 2 1 (oz [0,0,0,1]), e 2 0 (oz [0,0,1]) (oz [1,1]), ⟨[0, 0], oz [0, 0, 1]⟩, e 2 1 1,
  e 2 1 (oz [2, 0, 1] * oz [2, 0, 1])]
#guard ok Ctac [e 4 3 (oz [0,0,0,1]), e 4 1 (oz [0,1] * oz [2,1])]
#guard ok Ctri [e 3 2 (oz [0,0,1]), e 3 1 (oz [0,1] * oz [0,1] * oz [-1,1])]
#guard ok CF [e 3 2 (oz [1,1] * oz [1,1])]
-- the minimal E: on the cusp `E = x`
#guard match Risch.GC.R2.finite Ccusp with | some (B, _) => (derivC Ccusp B).E == oz [0, 1] | none => false
-- negative controls (the real checkers reject perturbed witnesses)
#guard match Risch.GC.R2.finite Ctac with
  | some (B, _) => let w := derivC Ctac B
      let g := e 4 3 (oz [0,0,0,1]); let h := hermC Ctac B g
      !checkDeriv Ctac B ⟨w.E, w.M.modifyHead fun r => r.modifyHead (· + 1)⟩ &&
      !checkDeriv Ctac B ⟨w.E * oz [0, 1], w.M⟩ &&
      !checkHerm Ctac B w g { h with h := { h.h with c := h.h.c.modifyHead (· + 1) } } &&
      !checkHerm Ctac B w g { h with r := { h.r with d := h.r.d * h.r.d } }
  | none => false
end Adr65C3
