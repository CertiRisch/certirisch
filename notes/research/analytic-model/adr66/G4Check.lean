import Risch
open Risch Risch.Run Risch.Build CompPoly CPolynomial
def PQ (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def PL {n : ℕ} (l : List (Lvl n)) : Poly (Lvl n) := CPolynomial.ofArray l.toArray
def e2x : Expr := .mul (.rat 2) (.inv (.add (.mul .x .x) (.rat 1)))
/-- `R = z² + 1`, `S = x² + x·z`: contributes `2/(x² + 1)`. -/
def rsQ (n : ℕ) : RootSumX n :=
  let x := Lvl.x n
  ⟨PQ [1, 0, 1], PL [x * x, x], PQ [1], PQ [0, -1/2], PL [x, -1], x * x * x + x, PL [-x], 1,
    PL [x, 2 * x * x + 1], PL [-x, -1]⟩
def ctlQ : Bool :=
  match integrateExpr e2x with
  | .ran _ o _ (.integral _ _) => checkTowerIntegral o.T o.top ⟨0, [], [rsQ o.n]⟩
  | _ => false
/-- negative control: the same with `g` forged to `0`. -/
def ctlQbad : Bool :=
  match integrateExpr e2x with
  | .ran _ o _ (.integral _ _) =>
      checkTowerIntegral o.T o.top ⟨0, [], [{ rsQ o.n with g := 0, H := 0 }]⟩
  | _ => false
#guard ctlQ
#guard !ctlQbad
theorem ctlQ_ok : ctlQ = true := by decide +kernel
theorem ctlQbad_rej : ctlQbad = false := by decide +kernel
#print axioms ctlQ_ok
