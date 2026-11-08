import Risch

/-!
# B1 (ADR 0007, signed off 2026-11-07): sanity tests and checklist controls (evaluated, `#guard`)

Appendix B of ADR 0007 (the draft's tests), run against the library (`Risch/B1/`, stage P1).

Then (stage P4) the sanity guards of P4's stage statements, Appendix G of the ADR, verbatim
(namespace `Risch.B1.P4Sanity`); R1a–R1g and R1 are proved in `Risch/B1/RootComplete.lean`.

Expected answers come from machine-checked facts where cited (`Test/UnknownIffControl.lean`,
`Test/UnknownIffExample.lean`). Since the D3-branch change (ADR 0007, "D3: no root found
answers no"), "no root found" is `no` (R2 with R1 proved); under the lead's earlier condition it
was `undecided`. The condition's `b1Core` is kept below as the test-local `b1CoreCond`, so the
changed answers are checked both ways.
-/

namespace Risch.Test.B1Tests

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def t : Lvl 1 := Lvl.t 0
-- ℚ(x)(e^{x²})
def G1 : Tower 1 := T0.snoc (.exp (x ^ 2))
def XG : Lvl 1 := Lvl.up x
def g : Lvl 1 := Lvl.t 0
-- the §10 tower ℚ(x)(eˣ)(φ), φ = exp(x/2 + e^{−x})
def P2 : Tower 2 := T1.snoc (.exp (X / 2 + t⁻¹))
def X2 : Lvl 2 := Lvl.up X
def φ : Lvl 2 := Lvl.t 1

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}"
  | .no => "no"
  | .undecided => "undecided"

/-! ## D1 root extraction: positive and negative controls -/
#guard (nthRootC 0 2 ((x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 (4 * (x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 x).isNone
#guard (nthRootC 0 3 ((x + 1) ^ 2)).isNone
#guard (nthRootC 1 2 (t ^ 2 * (X + 1) ^ 2 / X ^ 4)).isSome
#guard (nthRootC 1 2 t).isNone
#guard (nthRootC 1 2 t⁻¹).isNone
-- degenerate: N = 0, u = 0
#guard (nthRootC 0 0 (x + 1)).isNone
#guard (nthRootC 0 2 0).isNone

/-! ## D3/D4: the plan's inputs, the condition, and one control per exit -/
-- degenerate: α = 0 is `yes 0` (z = 1)
#guard ans (b1At 0 T0 1 0) == "yes 0"
-- §10: m = −1/2 (the m ∉ ℤ exit): no
#guard ans (b1At 0 T0 1 (-1 / 2)) == "no"
-- honest control for the m ∉ ℤ exit, §12: yes, m = 1
#guard ans (b1At 0 T0 1 1) == "yes 1"
-- M-1: yes, m = 1;  M-1 variant α = x: m = 1/2, no
#guard ans (b1At 1 T1 (2 * X) (2 * X)) == "yes 1"
#guard ans (b1At 1 T1 (2 * X) X) == "no"
-- spanQ-none exit: α = 1/x², ∫ = −1/x: no;  honest control α = 1/(x+1): yes 0 (z = x + 1)
#guard ans (b1At 0 T0 1 (1 / x ^ 2)) == "no"
#guard ans (b1At 0 T0 1 (1 / (x + 1))) == "yes 0"
-- THE D3-BRANCH CHANGE: no root found is `no` (R2, R1 proved). qT4 (proved unsolvable,
-- `Test/UnknownIffExample.lean`): no; ½·log(x+1) (z = √(x+1) ∉ ℚ(x)): no.
-- (Under the lead's condition both were `undecided`: `b1CoreCond` below.)
#guard ans (b1At 1 T1 (2 * X) (-1 / 2)) == "no"
#guard ans (b1At 0 T0 1 (1 / (2 * (x + 1)))) == "no"
-- the same with η = 1 + 1/(2(x+1)): α − η = 1/(2(x+1)), N = 2, u = x + 1, no root: no
#guard ans (b1At 0 T0 (1 + 1 / (2 * (x + 1))) (1 + 1 / (x + 1))) == "no"
-- honest control for the no-root exit, N = 2 with a root: α = η + 1/(x+1),
-- u = (x+1)³·(x+1)⁻¹ = (x+1)², z = x + 1: yes 1 (not no)
#guard ans (b1At 0 T0 (1 + 1 / (2 * (x + 1))) (1 + 3 / (2 * (x + 1)))) == "yes 1"
-- degenerate input outside the spec (checklist item 2): at a radical's log-derivative
-- η = 1/(2x) (2η = Dx/x) the question α = η is solved by m = 1, z = 1, yet B1 alone now answers
-- `no`. The spec (`OracleCorrectAt`, S3, R2) excludes such η by `¬ IsLogDerivRadical η`
-- (review H-1, `R2Refute.lean`); the run asks only at regular η. The combined family answers
-- `yes 1` here because the shipped oracle decides first.
#guard ans (b1At 0 T0 (1 / (2 * x)) (1 / (2 * x))) == "no"
#guard ans (combFam T0 (1 / (2 * x)) (1 / (2 * x))) == "yes 1"
-- root sums: undecided
#guard ans (b1At 0 T0 1 (1 / (x ^ 2 + 1))) == "undecided"
-- not-elementary exit: over ℚ(x)(e^{x²}) with η = 1, α = e^{x²}: ∫ not elementary, no
#guard ans (b1At 1 G1 1 g) == "no"
-- honest control: α = 2x = D(e^{x²})/e^{x²}: yes 0
#guard ans (b1At 1 G1 1 (2 * XG)) == "yes 0"

/-! ## Recursion (D4) over P2 (v2: `#guard`s, review L-5)
One level down, `∫ φ` is decided either way: the shipped run already answers it (`notElementary`),
so the recursive and the non-recursive B1 both answer **no**. (v1's comment said the non-recursive
one leaves it undecided; its recorded output was `no` twice, so that claim was wrong.) A question
whose answer **needs** the recursion is T4b's (the path test, Appendix C, and the native test,
checklist item 8): recursive `no`, non-recursive `undecided`. -/
#guard ans (b1At 2 P2 (P2.D (X2 ^ 3)) φ) == "no"
#guard ans (b1Core P2 (P2.D (X2 ^ 3)) φ (integrateWith expFam P2 (P2.D (X2 ^ 3)))
  (integrateWith expFam P2 φ)) == "no"

/-! ## D4c, the combined family (v2; review M-1) -/
-- the shipped oracle decides, B1 does not (root sums; the condition): the combined family gives
-- the shipped answer (the review's Mono.lean rows, plus the condition's ½·log(x+1))
#guard ans (b1At 0 T0 (1 / (x ^ 2 + 1)) (1 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 (1 / (x ^ 2 + 1)) (1 / (x ^ 2 + 1))) == "yes 1"
#guard ans (b1At 0 T0 (1 / (x ^ 2 + 1)) (2 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 (1 / (x ^ 2 + 1)) (2 / (x ^ 2 + 1))) == "yes 2"
#guard ans (b1At 0 T0 1 (1 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 1 (1 / (x ^ 2 + 1))) == "no"
#guard ans (b1At 0 T0 (1 + 1 / (x ^ 2 - 2)) (1 + 1 / (x ^ 2 - 2))) == "undecided"
#guard ans (combFam T0 (1 + 1 / (x ^ 2 - 2)) (1 + 1 / (x ^ 2 - 2))) == "yes 1"
#guard ans (combFam T0 1 (1 / (2 * (x + 1)))) == "no"
-- B1 decides, the shipped oracle does not (M-1's variant, m = 1/2): the combined family gives B1's
#guard ans (expFam T1 (2 * X) X) == "undecided"
#guard ans (combFam T1 (2 * X) X) == "no"
-- qT4: the shipped oracle does not decide; B1 decides it since the D3-branch change (no root):
-- the combined family answers no (under the condition: undecided, neither decided)
#guard ans (expFam T1 (2 * X) (-1 / 2)) == "undecided"
#guard ans (combFam T1 (2 * X) (-1 / 2)) == "no"
-- neither decides: B1's root-sum case (S5, A4), tested directly (lead, D3 sign-off). Over ℚ(x)
-- with η = 1 the shipped oracle decides α = 1/(x²−2) (no), so the combined family's undecided
-- needs the same α one level up, over ℚ(x)(eˣ) with η = Dx = 1. The true answer is no (∫α has the
-- irrational residues ±1/(2√2)). The run never asks this question on the corpus or the probe
-- (`scripts/probe_unknown.py`; ADR 0007, "D3: open conjecture").
#guard ans (b1At 0 T0 1 (1 / (x ^ 2 - 2))) == "undecided"
#guard ans (combFam T0 1 (1 / (x ^ 2 - 2))) == "no"
#guard ans (b1At 1 T1 1 (1 / (X ^ 2 - 2))) == "undecided"
#guard ans (expFam T1 1 (1 / (X ^ 2 - 2))) == "undecided"
#guard ans (combFam T1 1 (1 / (X ^ 2 - 2))) == "undecided"
-- both decide and agree
#guard ans (combFam T0 1 (-1 / 2)) == "no"
#guard ans (combFam T1 (2 * X) (2 * X)) == "yes 1"

/-! ## The lead's condition, kept for comparison (test-local)
`b1CoreCond` is `b1Core` as signed off in ADR 0007 v3 and shipped until the D3-branch change:
the same text except that "no root found" answers `undecided`. The guards show the changed
answers above are exactly that branch: the condition's version answers `undecided` where the
library's answers `no`, and agrees on the honest `yes` control. -/
def b1CoreCond {j : ℕ} (T : Tower j) (η α : Lvl j) (iη : IntOut T η) (iα : IntOut T α) :
    ExpLogDerivAns (Lvl j) :=
  if α = 0 then .yes 0 1 else
  match iη with
  | .int cη =>
    if cη.roots ≠ [] then .undecided else
    match iα with
    | .no => .no
    | .int cα =>
      if cα.roots ≠ [] then .undecided else
      match b1Target T cη cα with
      | none => .no
      | some (m, N, u) =>
        match nthRootC j N u with
        | some z => if z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z then .yes m z else .undecided
        | none => .undecided
    | .other => .undecided
  | _ => .undecided

/-- Both versions on the same integrations (level 0: `b1At 0` is `b1Core` with `b1Below 0`). -/
def both (η α : Lvl 0) : String × String :=
  (ans (b1Core T0 η α (integrateWith (b1Below 0) T0 η) (integrateWith (b1Below 0) T0 α)),
   ans (b1CoreCond T0 η α (integrateWith (b1Below 0) T0 η) (integrateWith (b1Below 0) T0 α)))

#guard both 1 (1 / (2 * (x + 1))) == ("no", "undecided")
#guard both (1 + 1 / (2 * (x + 1))) (1 + 1 / (x + 1)) == ("no", "undecided")
#guard both (1 + 1 / (2 * (x + 1))) (1 + 3 / (2 * (x + 1))) == ("yes 1", "yes 1")
#guard both (1 / (2 * x)) (1 / (2 * x)) == ("no", "undecided")
-- the other exits are unchanged: m ∉ ℤ, spanQ none, root sums
#guard both 1 (-1 / 2) == ("no", "no")
#guard both 1 (1 / x ^ 2) == ("no", "no")
#guard both 1 (1 / (x ^ 2 + 1)) == ("undecided", "undecided")
-- qT4 at level 1, with the same one-level-down integrations as `b1At 1`
#guard ans (b1Core T1 (2 * X) (-1 / 2) (integrateWith (b1Below 1) T1 (2 * X))
  (integrateWith (b1Below 1) T1 (-1 / 2))) == "no"
#guard ans (b1CoreCond T1 (2 * X) (-1 / 2) (integrateWith (b1Below 1) T1 (2 * X))
  (integrateWith (b1Below 1) T1 (-1 / 2))) == "undecided"

end Risch.Test.B1Tests

/-! ## P4: sanity instances of R1's stage statements (ADR 0007 Appendix G, verbatim; each with a
negative control) -/

namespace Risch.B1.P4Sanity

open Risch Risch.Exp Risch.Run Risch.B1 CompPoly.CPolynomial

def x : Lvl 0 := Lvl.x 0
def z : Lvl 0 := (x + 1) / (x + 2)

-- R1b: monic roots found (N = 2, 3, a repeated factor); a non-power refused
#guard monicRoot 2 ((X + C 1) ^ 2 : Poly ℚ) == some (X + C 1)
#guard monicRoot 3 ((X ^ 2 + X + C 1) ^ 3 : Poly ℚ) == some (X ^ 2 + X + C 1)
#guard monicRoot 2 (((X + C 1) ^ 2 * (X - C 3)) ^ 2 : Poly ℚ) == some ((X + C 1) ^ 2 * (X - C 3))
#guard monicRoot 2 (X ^ 2 + C 1 : Poly ℚ) == none
-- R1b's hypotheses are needed: N = 0, and a non-monic power
#guard monicRoot 0 (C 1 : Poly ℚ) == none
#guard monicRoot 2 ((C 2 * X) ^ 2 : Poly ℚ) == none
-- R1c: (z³) = (x+1)³/(x+2)³ in reduced form; negative control: not (x+2)²
#guard (ofL0 (z ^ 3)).1.num == (X + C 1) ^ 3 && (ofL0 (z ^ 3)).1.den == (X + C 2) ^ 3
#guard !((ofL0 (z ^ 3)).1.den == (X + C 2) ^ 2)
-- R1d: 3·z = 3(x+1)/(x+2); negative control: the numerator is not x+1
#guard (Frac.cst (3 : ℚ) * ofL0 z).1.num == C 3 * (X + C 1) &&
  (Frac.cst (3 : ℚ) * ofL0 z).1.den == X + C 2
#guard !((Frac.cst (3 : ℚ) * ofL0 z).1.num == X + C 1)
-- R1e at level 0: 4·z² has a root (up to a constant); z itself (not a square) has none
#guard (rootFrac 2 (fun _ => some 1) (ofL0 (4 * z ^ 2))).isSome
#guard (rootFrac 2 (fun _ => some 1) (ofL0 z)).isNone
-- R1e's u ≠ 0 is needed: rootFrac refuses 0
#guard (rootFrac 2 (fun _ => some 1) (ofL0 0)).isNone
-- R1e's hbase is needed: with a base that finds nothing, rootFrac finds nothing on 4·z²
#guard (rootFrac 2 (fun _ => none) (ofL0 (4 * z ^ 2))).isNone
-- R1b's CharZero is needed: over 𝔽₂, (X+1)² = X²+1 and the top-down step divides by N = 2 = 0
#guard monicRoot 2 ((X + C 1) ^ 2 : Poly (ZMod 2)) == none
-- R1 at level 1, through the recursion (B1Tests has more): a square up to a rational constant
#guard (nthRootC 1 2 (((3 : ℚ) : Lvl 1) * (Lvl.t 0) ^ 2 * (Lvl.up x + 1) ^ 2)).isSome
#guard (nthRootC 1 2 (((2 : ℚ) : Lvl 1) * (Lvl.t 0) ^ 2)).isSome
-- negative control: x·t² is not a rational multiple of a square in ℚ(x)(eˣ) (x is not a square)
#guard (nthRootC 1 2 (Lvl.up x * (Lvl.t 0) ^ 2)).isNone
-- R1g: constants at level 0. Every nonzero rational is `c·1²` for some `c ∈ ℚ*`, so the answer is
-- `some 1`: for a non-square (2), a negative rational with even N (−1), and a perfect power (4)
-- alike; no root in ℚ is extracted. Negative control: 2x is not a rational multiple of a square
#guard nthRootC 0 2 (2 : Lvl 0) == some 1
#guard nthRootC 0 2 (-1 : Lvl 0) == some 1
#guard nthRootC 0 2 (4 : Lvl 0) == some 1
#guard nthRootC 0 3 (4 : Lvl 0) == some 1
#guard (nthRootC 0 2 (-(x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 (2 * x)).isNone

end Risch.B1.P4Sanity
