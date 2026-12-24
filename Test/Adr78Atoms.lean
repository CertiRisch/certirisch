import Risch.Display.AtomsSound

/-!
# Tests of `checkA` (ADR 0078)

Accepted formulas, wrong twins, forged certificates, degenerate inputs and the examples of the three reviews, by group.
`yes`/`no` try the check at a point the test finds; `never` at every point tried; `steps` is the certificate's steps alone
(so a refusal is shown to come from the guard it tests).
-/

namespace Risch.Display.Atoms.Test
open Risch Risch.Printed Risch.Display Risch.Display.Atoms CPoly
abbrev ix (A : List DExpr) (n : ℕ) (h : n < A.length := by decide) : Fin A.length := ⟨n, h⟩
abbrev V (A : List DExpr) (n : ℕ) (h : n < A.length := by decide) : Pol A.length := CMvPolynomial.X ⟨n, h⟩
def q (r : ℚ) : DExpr := .rat r
def sq (a : DExpr) : DExpr := .rpow a (1 / 2)
def sub (a b : DExpr) : DExpr := .add a (.neg b)
def dv (a b : DExpr) : DExpr := .mul a (.inv b)
def p2 (a : DExpr) : DExpr := .zpow a 2
def x : DExpr := .x
/-- points tried by the tests -/
def pts : List (ℚ × List ℚ) := [1, 1/2, 2, 3, -1, 1/3, -2, 10, 1/10].flatMap fun x => [(x, [1, 1, 1]), (x, [2, 3, 5]), (x, [-1, 2, 1])]
def pt? (d f : DExpr) : Option (ℚ × List ℚ) := pts.find? fun p => pointAt p.1 p.2 d f
/-- accepted, with a point -/
def yes (A : List DExpr) (B : List (Pol A.length)) (d f : DExpr) (c : Cert A.length) : Bool :=
  match pt? d f with | some p => checkA A B ⟨d, []⟩ f c p.1 p.2 | none => false
/-- refused, although a point exists -/
def no (A : List DExpr) (B : List (Pol A.length)) (d f : DExpr) (c : Cert A.length) : Bool :=
  match pt? d f with | some p => !checkA A B ⟨d, []⟩ f c p.1 p.2 | none => false
/-- refused with every point tried: there is none -/
def never (A : List DExpr) (B : List (Pol A.length)) (d f : DExpr) (c : Cert A.length) : Bool :=
  (pt? d f).isNone && pts.all fun p => !checkA A B ⟨d, []⟩ f c p.1 p.2
/-- the steps alone, without the conditions and the point: shows that they would accept -/
def steps (A : List DExpr) (B : List (Pol A.length)) (d f : DExpr) (c : Cert A.length) : Bool :=
  (run A B (condsA d f) (.add (derivD d) (.neg f)) [] c W).isSome
/-! 1. `∫√(1 − x²) = ½x√(1 − x²) + ½arcsin x`; a sign changed; the root's rule left out. -/
def y := sq (sub (q 1) (p2 x))
abbrev A1 : List DExpr := [.x, .rpow (.add (.rat 1) (.neg (.zpow .x 2))) (1 / 2)]
def B1 : List (Pol A1.length) := [V A1 1]
#guard yes A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
#guard no A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.neg (.mul (q (1/2)) (.arcsin x)))) y (.root (ix A1 1) .done)
#guard no A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y .done
#guard no A1 [] (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
/-! 2. `∫sin 2x = −cos² x`: pointwise, but only with the relation between `2x` and `x`; a wrong multiple; a wrong sign. -/
abbrev A2 : List DExpr := [.sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def s2 : DExpr := .sin (.mul (q 2) x)
#guard yes A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard no A2 [] (.neg (p2 (.cos x))) s2 .done
#guard no A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 3)] .done)
#guard no A2 [] (p2 (.cos x)) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard no A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 2, ix A2 1, 2)] .done)
/-! 3. `sin² + cos² = 1` is needed for `∫ (sin² x + cos² x) = x`; the pair must be of one argument. -/
#guard yes A2 [] x (.add (p2 (.sin x)) (p2 (.cos x))) (.pyth (ix A2 1) (ix A2 2) .done)
#guard no A2 [] x (.add (p2 (.sin x)) (p2 (.cos x))) .done
#guard no A2 [] x (.add (p2 s2) (p2 (.cos x))) (.pyth (ix A2 0) (ix A2 2) .done)
/-! 4. `∫e^{2x} = ½(e^x)²`; the exponent wrong. -/
abbrev A4 : List DExpr := [.exp (.mul (.rat 2) .x), .exp .x, .x]
#guard yes A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 2)] .done)
#guard no A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
#guard no A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) .done
/-! 5. Parameters: `∫1/(a·x + b) = log|x + b/a|/a`; the missing-parentheses misprint `log|x + b/a|/a·c^2` for `/(a·c²)`. -/
abbrev A5 : List DExpr := [.x, .param 0, .param 1, .param 2, .log (.abs (.add .x (.mul (.param 1) (.inv (.param 0)))))]
def B5 : List (Pol A5.length) := [V A5 1, V A5 3, V A5 0 * V A5 1 + V A5 2]
def l5 : DExpr := .log (.abs (.add x (dv (.param 1) (.param 0))))
def f5 : DExpr := .inv (.add (.mul (.param 0) x) (.param 1))
#guard yes A5 B5 (dv l5 (.param 0)) f5 .done
#guard no A5 B5 l5 f5 .done
#guard yes A5 B5 (dv l5 (.mul (.param 0) (p2 (.param 2)))) (dv f5 (p2 (.param 2))) .done
#guard no A5 B5 (.mul (dv l5 (.param 0)) (p2 (.param 2))) (dv f5 (p2 (.param 2))) .done
/-! 6. `√63 = 3√7`, not `2√7`, and not `−3√7` (the squares agree: only `nn` refuses it). -/
abbrev A6 : List DExpr := [.x, .rpow (.rat 7) (1 / 2), .rpow (.rat 63) (1 / 2)]
def B6 : List (Pol A6.length) := [V A6 1, V A6 2]
def c6 (w : DExpr) : Cert A6.length := .root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) w 2 .done))
def d6 (r : ℚ) : DExpr := .mul (.mul (q r) (sq (q 7))) x
#guard yes A6 B6 (d6 3) (sq (q 63)) (c6 (.mul (q 3) (sq (q 7))))
#guard no A6 B6 (d6 2) (sq (q 63)) (c6 (.mul (q 2) (sq (q 7))))
#guard no A6 B6 (d6 (-3)) (sq (q 63)) (c6 (.mul (q (-3)) (sq (q 7))))
-- the 0-th powers always agree
#guard no A6 B6 (d6 2) (sq (q 63)) (.root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) (.mul (q 2) (sq (q 7))) 0 .done)))
/-! 7. `√(x²) = |x|` and not `x`; a claim true for both signs; one true for one sign only. -/
abbrev A7 : List DExpr := [.x, .abs .x, .rpow (.zpow .x 2) (1 / 2)]
def B7 : List (Pol A7.length) := [V A7 0, V A7 1, V A7 2]
def r7 : DExpr := sq (p2 x)
def rr (k : Cert A7.length) : Cert A7.length := .abs (ix A7 1) (.root (ix A7 2) k)
#guard yes A7 B7 (.mul (.mul (q (1/2)) x) (.abs x)) r7 (rr (.pow (ix A7 2) (.abs x) 2 .done))
#guard no A7 B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.pow (ix A7 2) x 2 .done))
#guard no A7 B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.split (ix A7 2) x .done .done))
abbrev A7b : List DExpr := [.x, .rpow (.zpow .x 2) (1 / 2)]
def B7b : List (Pol A7b.length) := [V A7b 0, V A7b 1]
#guard yes A7b B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
-- the same without the root's own rule: `atom² = x²` is then unproved
#guard no A7b B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.split (ix A7b 1) x .done .done)
-- right only where `x > 0`: refused, in each order of the branches
#guard no A7b B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
#guard no A7b B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) (.neg x) .done .done))
-- `w = x^1`, `w = 1/(1/x)`: not visibly nonnegative
#guard no A7b B7b (.mul (q (1/2)) (p2 x)) r7 (.root (ix A7b 1) (.pow (ix A7b 1) (.zpow x 1) 2 .done))
#guard no A7b B7b (.mul (q (1/2)) (p2 x)) (.mul r7 (dv (.inv x) (.inv x))) (.root (ix A7b 1) (.pow (ix A7b 1) (.inv (.inv x)) 2 .done))
#guard no A7 B7 (.mul (.mul (q (1/2)) x) (.abs x)) (.mul r7 (dv (.inv x) (.inv x)))
  (rr (.pow (ix A7 2) (.inv (.inv (.abs x))) 2 .done))
-- `√(log² x) = log x` is refused, and so is the converse, `log x = |log x|`
abbrev A7l : List DExpr := [.x, .log .x, .rpow (.zpow (.log .x) 2) (1 / 2)]
def B7l : List (Pol A7l.length) := [V A7l 0, V A7l 1, V A7l 2]
def lx : DExpr := .log x
#guard no A7l B7l (.mul (q (1/2)) (p2 lx)) (dv (sq (p2 lx)) x) (.root (ix A7l 2) (.pow (ix A7l 2) lx 2 .done))
#guard yes A7l B7l (.mul (q (1/3)) (.zpow lx 3)) (dv (p2 (sq (p2 lx))) x) (.root (ix A7l 2) .done)
abbrev A7m : List DExpr := [.x, .log .x, .abs (.log .x)]
def B7m : List (Pol A7m.length) := [V A7m 0, V A7m 1, V A7m 2]
#guard no A7m B7m (.mul (q (1/2)) (p2 lx)) (dv (.abs lx) x) (.abs (ix A7m 2) (.pow (ix A7m 1) (.abs lx) 2 .done))
-- the integral of `|log x|/x` is right, but at `x = 1`, where both sides are defined, no step proves it: refused; with
-- `1/log x` in the integrand, `x = 1` is excluded
#guard no A7m B7m (.mul (.mul (q (1/2)) lx) (.abs lx)) (dv (.abs lx) x) (.abs (ix A7m 2) .done)
#guard yes A7m B7m (.add (.mul (.mul (q (1/2)) lx) (.abs lx)) (.log (.abs lx))) (.add (dv (.abs lx) x) (dv (.inv lx) x)) (.abs (ix A7m 2) .done)
/-! 8. Positivity comes from the formulas' own conditions: `√((x + 1)²) = x + 1` once `log(x + 1)` is there (`x + 1 > 0`),
and is refused without it, with the other sign, or with only `x + 1 ≠ 0` (`log|x + 1|`). -/
abbrev A8 : List DExpr := [.x, .rpow (.zpow (.add .x (.rat 1)) 2) (1 / 2)]
def w8 : DExpr := .add x (q 1)
def d8 : DExpr := .add (.mul (q (1/2)) (p2 x)) x
def c8 (w : DExpr) : Cert A8.length := .root (ix A8 1) (.pow (ix A8 1) w 2 .done)
def B8 : List (Pol A8.length) := [V A8 0 + 1, V A8 1]
def f8 : DExpr := .add (sq (p2 w8)) (.inv w8)
#guard yes A8 B8 (.add d8 (.log w8)) f8 (c8 w8)
#guard no A8 B8 d8 (sq (p2 w8)) (c8 w8)
#guard no A8 B8 (.add d8 (.log (.abs w8))) f8 (c8 w8)
#guard no A8 B8 (.add (.neg d8) (.log w8)) f8 (c8 (.neg w8))
#guard yes A8 B8 (.add (.neg d8) (.log (.neg w8))) f8 (c8 (.neg w8))
-- the review's example: `∫log x·√(x²) = ½x² log x − ¼x²`
abbrev A8b : List DExpr := [.x, .rpow (.zpow .x 2) (1 / 2), .log .x]
def d8b (r : ℚ) : DExpr := sub (.mul (.mul (q (1/2)) (p2 x)) lx) (.mul (q r) (p2 x))
#guard yes A8b [V A8b 0, V A8b 1] (d8b (1/4)) (.mul lx r7) (.root (ix A8b 1) (.pow (ix A8b 1) x 2 .done))
#guard no A8b [V A8b 0, V A8b 1] (d8b (1/2)) (.mul lx r7) (.root (ix A8b 1) (.pow (ix A8b 1) x 2 .done))
/-! 9. Atoms must be defined where the formulas are: `√(−1)` and `log(−1)` are refused even when unused, and so is a
`w` that is not (`1/(x − 5)`). -/
#guard yes [.x] [] x (q 1) .done
#guard no [.x, .rpow (.rat (-1)) (1 / 2)] [] x (q 1) .done
#guard no [.x, .log (.rat (-1))] [] x (q 1) .done
#guard no [.x, .inv (.rat 0)] [] x (q 1) .done
def h9 : DExpr := .inv (sub x (q 5))
def w9 : DExpr := .mul (.mul (sub x (q 5)) h9) x
def B9 : List (Pol A7b.length) := B7b ++ [V A7b 0 - 5]
#guard no A7b B9 (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) w9 .done .done))
-- the same in `pow`: `√(x²) = |x|·((x − 5)/(x − 5))²`, visibly nonnegative but undefined at `5`
#guard no A7 (B7 ++ [V A7 0 - 5]) (.mul (.mul (q (1/2)) x) (.abs x)) r7 (rr (.pow (ix A7 2) (.mul (.abs x) (p2 (.mul (sub x (q 5)) h9))) 2 .done))
-- an atom that needs `x > 0` where only `x ≠ 0` is known
#guard no [.x, .rpow .x (1 / 2)] [CMvPolynomial.X 0] (.log (.abs x)) (.inv x) .done
#guard yes [.x, .rpow .x (1 / 2)] [CMvPolynomial.X 0] lx (.inv x) .done
/-! 10. Factor lists cannot create evidence: `0`, constants or missing factors in `B`. -/
#guard no [.x] [0] (.log (.abs x)) (.inv x) .done
#guard yes [.x] [0, CMvPolynomial.X 0] (.log (.abs x)) (.inv x) .done
#guard never [.x] [1, 0] (q 5) (dv (q 0) (q 0)) .done
#guard no [.x] [CMvPolynomial.X 0 + 1] (.log (.abs x)) (.inv x) .done
-- `1/(x − x)` has no value, also where it would cancel
#guard never [.x] [] x (.add (q 1) (.inv (sub x x))) .done
/-! 11. Logarithms: `log(x²) = 2 log|x|`, not `3 log|x|`; `log(e^x) = x`. -/
abbrev A11 : List DExpr := [.x, .log (.zpow .x 2), .log (.abs .x)]
def f11 : DExpr := dv (.log (p2 x)) x
#guard yes A11 [V A11 0] (p2 (.log (.abs x))) f11 (.logs (ix A11 1) [(ix A11 2, 2)] .done)
#guard no A11 [V A11 0] (.mul (q (3/2)) (p2 (.log (.abs x)))) f11 (.logs (ix A11 1) [(ix A11 2, 3)] .done)
abbrev A11b : List DExpr := [.x, .log (.exp .x), .exp .x]
#guard yes A11b [] (.mul (q (1/2)) (p2 x)) (.log (.exp x)) (.logExp (ix A11b 1) .done)
#guard no A11b [] (p2 x) (.log (.exp x)) (.logExp (ix A11b 1) .done)
/-! 12. Hyperbolic functions through `e^x`. -/
abbrev A12 : List DExpr := [.exp .x, .x]
def B12 : List (Pol A12.length) := [V A12 0, V A12 0 ^ 2 + 1, V A12 0 ^ 2 - 1]
#guard yes A12 B12 (.cosh x) (.sinh x) .done
#guard no A12 B12 (.sinh x) (.sinh x) .done
#guard yes A12 B12 (.log (.cosh x)) (.tanh x) .done
#guard yes A12 B12 (.neg (.coth x)) (p2 (.csch x)) .done
#guard no A12 B12 (.coth x) (p2 (.csch x)) .done
/-! 13. Zero and constant inputs. -/
#guard yes [.x] [] (q 5) (q 0) .done
#guard no [.x] [] x (q 0) .done
/-! 14. `∫x/√(4x − x²) = −√(4x − x²) + 2 arcsin(x/2 − 1)`: the second root is half the first; with the coefficient wrong. -/
def p14 : DExpr := sub (.mul (q 4) x) (p2 x)
def u14 : DExpr := sub (.mul (q (1/2)) x) (q 1)
abbrev A14 : List DExpr := [.x, .rpow (.add (.mul (.rat 4) .x) (.neg (.zpow .x 2))) (1 / 2),
  .rpow (.add (.rat 1) (.neg (.zpow (.add (.mul (.rat (1/2)) .x) (.neg (.rat 1))) 2))) (1 / 2)]
def c14 (r : ℚ) : Cert A14.length := .root (ix A14 1) (.root (ix A14 2) (.pow (ix A14 2) (.mul (q r) (sq p14)) 2 .done))
def d14 (r : ℚ) : DExpr := .add (.neg (sq p14)) (.mul (q r) (.arcsin u14))
#guard yes A14 [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (c14 (1/2))
#guard no A14 [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (1/2))
#guard no A14 [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (-1/2))
#guard no A14 [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (.root (ix A14 1) (.root (ix A14 2) .done))
/-! 15. From the mutation table: forgeries consistent with one wrong step each. -/
-- `1/(x + 1)` is not `1`, whatever the factor list
#guard no [.x] [CMvPolynomial.X 0] x (.inv (.add x (q 1))) .done
-- a rule with a denominator: `(√(1/x))² + 1 = 1/x + 1`
abbrev A15 : List DExpr := [.x, .rpow (.inv .x) (1 / 2)]
def r15 : DExpr := p2 (sq (.inv x))
#guard yes A15 [V A15 0] (.add (.log (.abs x)) x) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard no A15 [V A15 0] (.mul (q 2) (.log (.abs x))) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard yes A15 [V A15 0] (.add (.log (.abs x)) x) (sub (p2 (.add (sq (.inv x)) (q 1))) (.mul (q 2) (sq (.inv x))))
  (.root (ix A15 1) .done)
-- `e^{2x} = (e^x)³` and the answer that would follow
#guard no A4 [] (.mul (q (1/3)) (.zpow (.exp x) 3)) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
-- `∫cos 2x = sin x cos x`; `cos 2x = cos x` from a pair of two arguments, and `∫cos 2x = sin x`
abbrev A15c : List DExpr := [.cos (.mul (.rat 2) .x), .sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def co : DExpr := .cos (.mul (q 2) x)
#guard yes A15c [] (.mul (.sin x) (.cos x)) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 2)] .done)
#guard no A15c [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 1, ix A15c 3, 1)] .done)
#guard no A15c [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 1)] .done)
-- `|x|` is not `x`
#guard no [.x, .abs .x] [] (.mul (q (1/2)) (p2 x)) (.abs x) (.abs ⟨1, by decide⟩ .done)
-- `(x^{2/3})³ = x²`, not `x`
abbrev A15r : List DExpr := [.x, .rpow .x (2 / 3)]
def r23 : DExpr := .zpow (.rpow x (2 / 3)) 3
#guard yes A15r [] (.mul (q (1/3)) (.zpow x 3)) r23 (.root (ix A15r 1) .done)
#guard no A15r [] (.mul (q (1/2)) (p2 x)) r23 (.root (ix A15r 1) .done)
/-! 16. From the review: every function and every step in a true and a false claim. -/
abbrev A16 : List DExpr := [.sin .x, .cos .x, .x]
def B16 : List (Pol A16.length) := [V A16 0, V A16 1]
def py : Cert A16.length := .pyth (ix A16 0) (ix A16 1) .done
#guard yes A16 B16 (.log (.abs (.sin x))) (.cot x) .done
#guard no A16 B16 (.neg (.log (.abs (.cos x)))) (.cot x) .done
#guard yes A16 B16 (.neg (.log (.abs (.cos x)))) (.tan x) .done
#guard yes A16 B16 (.tan x) (p2 (.sec x)) py
#guard no A16 B16 (.neg (.cot x)) (p2 (.sec x)) py
#guard yes A16 B16 (.neg (.cot x)) (p2 (.csc x)) py
#guard no A16 B16 (.tan x) (p2 (.csc x)) py
#guard yes A12 B12 (.tanh x) (p2 (.sech x)) .done
#guard no A12 B12 (.neg (.coth x)) (p2 (.sech x)) .done
#guard no A12 B12 (.tanh x) (p2 (.csch x)) .done
#guard no A12 B12 (.mul (q (1/2)) (sub (.exp x) (.exp (.neg x)))) (.cosh x) .done
#guard yes A12 B12 (.mul (q (1/2)) (sub (.exp x) (.inv (.exp x)))) (.cosh x) .done
#guard no A12 B12 (sub (.exp x) (.inv (.exp x))) (.cosh x) .done
-- `∫cos(x − a)`, `∫sin(x + a)`: two arguments, a negative multiple, the signs of the addition formulas
abbrev A16a : List DExpr := [.cos (.add .x (.neg (.param 0))), .sin (.add .x (.param 0)), .sin .x, .cos .x, .sin (.param 0), .cos (.param 0), .x, .param 0]
def pa : DExpr := .param 0
def an (i : Fin A16a.length) (k : ℤ) : Cert A16a.length := .angle i [(ix A16a 2, ix A16a 3, 1), (ix A16a 4, ix A16a 5, k)] .done
#guard yes A16a [] (sub (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) (-1))
#guard no A16a [] (.add (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) (-1))
#guard no A16a [] (.add (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) 1)
#guard yes A16a [] (sub (.mul (.sin x) (.sin pa)) (.mul (.cos x) (.cos pa))) (.sin (.add x pa)) (an (ix A16a 1) 1)
#guard no A16a [] (.neg (.add (.mul (.cos x) (.cos pa)) (.mul (.sin x) (.sin pa)))) (.sin (.add x pa)) (an (ix A16a 1) 1)
-- `∫(1/x + 1)²`: a power of a fraction
#guard yes [.x] [CMvPolynomial.X 0] (.add (.add (.neg (.inv x)) (.mul (q 2) (.log (.abs x)))) x) (p2 (.add (.inv x) (q 1))) .done
#guard no [.x] [CMvPolynomial.X 0] (.add (.add (.log (.abs x)) (.mul (q 2) x)) (.mul (q (1/2)) (p2 x))) (p2 (.add (.inv x) (q 1))) .done
-- atoms that differ only in an exponent; powers of another base; a power that is no integer power of the atom
#guard no [.zpow .x 2, .x] [] (.mul (q (1/2)) (p2 x)) (p2 x) .done
abbrev A16r : List DExpr := [.x, .rpow .x (1 / 2)]
def B16r : List (Pol A16r.length) := [V A16r 1]
#guard yes A16r B16r (.mul (q (2/3)) (.rpow x (3/2))) (sq x) .done
#guard no A16r B16r (.mul (q (2/3)) (.rpow x (3/2))) (sq (.add x (q 1))) .done
#guard no A16r B16r (.mul (q (1/2)) (p2 x)) (.rpow x (1/3)) (.root (ix A16r 1) .done)
-- `log(x^{2}) = 2 log x` for a rational power
abbrev A16l : List DExpr := [.x, .log (.rpow .x (2 / 3)), .log .x]
def f16 : DExpr := .log (.rpow x (2 / 3))
#guard yes A16l [V A16l 0] (.mul (q (2/3)) (sub (.mul x lx) x)) f16 (.logExp (ix A16l 1) .done)
#guard no A16l [V A16l 0] (sub (.mul x lx) x) f16 (.logExp (ix A16l 1) .done)
-- `log|−x| = log|x|`: arguments that agree up to sign
abbrev A16m : List DExpr := [.x, .log (.abs (.neg .x)), .log (.abs .x)]
#guard yes A16m [V A16m 0] (.mul (q (1/2)) (p2 (.log (.abs x)))) (dv (.log (.abs (.neg x))) x) (.logs (ix A16m 1) [(ix A16m 2, 1)] .done)
/-! 17. Claims that would be empty: a false condition on a number. The steps would accept each (`steps`); no point exists. -/
def em (d f : DExpr) : Bool := steps [.x] [] d f .done && never [.x] [] d f .done
#guard yes [.x] [] (.add x (.log (q 2))) (q 1) .done
#guard em (.add x (.log (q (-1)))) (q 1)
#guard em (.add x (.log (.neg (q 1)))) (q 1)
#guard never [.x] [] (.add x (.abs (sub (q 1) (q 1)))) (q 1) .done
def as (r : ℚ) : DExpr := sq (sub (q 1) (p2 (q r)))
#guard yes [.x, as (1/2)] [CMvPolynomial.X 1] (.add x (.arcsin (q (1/2)))) (q 1) .done
#guard steps [.x, as 2] [CMvPolynomial.X 1] (.add x (.arcsin (q 2))) (q 1) .done
#guard never [.x, as 2] [CMvPolynomial.X 1] (.add x (.arcsin (q 2))) (q 1) .done
abbrev A17 : List DExpr := [.x, .rpow (.neg (.rat 1)) (1 / 2)]
#guard steps A17 [V A17 1] (.mul (sq (.neg (q 1))) x) (sq (.neg (q 1))) .done
#guard never A17 [V A17 1] (.mul (sq (.neg (q 1))) x) (sq (.neg (q 1))) .done
/-! 18. The budget: rules that rewrite an atom to itself or to something larger, and formulas too large to write out. -/
def bud (A : List DExpr) (d f : DExpr) (c : Cert A.length) : Bool := (run A [] (condsA d f) (.add (derivD d) (.neg f)) [] c 20000).isSome
#guard bud [.exp .x, .x] (.exp x) (.exp x) .done
#guard !bud [.exp .x, .x] (.exp x) (.exp x) (.exps ⟨0, by decide⟩ [(⟨0, by decide⟩, 1)] .done)
#guard no [.exp .x, .x] [] (.exp x) (.exp x) (.exps ⟨0, by decide⟩ [(⟨0, by decide⟩, 1)] .done)
#guard bud A2 (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !bud A2 (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 1000000000)] .done)
#guard bud [.x, .param 0] (q 1) (sub (.zpow (.add (.add x pa) (q 1)) 3) (.zpow (.add (.add x pa) (q 1)) 3)) .done
#guard !bud [.x, .param 0] (q 1) (sub (.zpow (.add (.add x pa) (q 1)) 1000000000) (.zpow (.add (.add x pa) (q 1)) 1000000000)) .done
#guard bud [.x] (q 1) (sub (.zpow (q 2) 64) (.zpow (q 2) 64)) .done
#guard !bud [.x] (q 1) (sub (.zpow (q 2) 1000000000) (.zpow (q 2) 1000000000)) .done
/-! 19. The curve variable: `derivD` gives `y` the derivative `0`, so the steps alone accept `y′ = 0` (on
`y² = x` it is wrong). `checkA` refuses every formula with `y`, also where `y` cancels. -/
def ny (d f : DExpr) : Bool := never [.x] [] d f .done && never [.x, .y] [CMvPolynomial.X 1] d f .done
#guard steps [.x] [] .y (q 0) .done
#guard ny .y (q 0)
#guard ny (p2 .y) (q 0)
#guard ny (.add x .y) (q 1)
#guard ny x (.add (q 1) (.add .y (.neg .y)))
#guard ny (.add x (.mul (q 0) .y)) (q 1)
#guard ny (.log (.abs .y)) (q 0)
#guard ny (.mul (q (2/3)) (.mul x .y)) .y
/-! 20. The point: found where the formulas are defined, refused where they are not, and with bad parameter values. -/
def f20 : DExpr := .inv (sq (sub (.neg (q 1)) (p2 x)))
#guard pointAt 1 [] (.log (.abs x)) (.inv x)
#guard !pointAt 0 [] (.log (.abs x)) (.inv x)
#guard pointAt (1/2) [] (.arcsin x) (.inv (sq (sub (q 1) (p2 x))))
#guard [2, 1, 1/2, 0, -1/2, -1].all fun t => !pointAt t [] (.arctan x) f20
#guard pointAt 1 [1, 1, 1] l5 f5
#guard !pointAt 1 [1, -1, 1] l5 f5
#guard !pointAt 1 [0, 1, 1] l5 f5
#guard pointAt 1 [] (.floor (.mul (q (1/2)) x)) (.mul (.tan x) (.csc x))
#guard !pointAt 2 [] (.floor (.mul (q (1/2)) x)) (q 0)
#guard !pointAt 0 [] x (.csc x)
#guard pointAt 1 [] (.log (.add (.exp x) (q (-2)))) (.log (.sinh x))
#guard !pointAt 1 [] (.log (.add (.exp x) (q (-3)))) (q 1)
#guard !pointAt (-1) [] (.log (.sinh x)) (q 1)
#guard !pointAt 1 [] x .y
#guard !pointAt 1 [] (.arcsin (q 1)) (q 1)
#guard pointAt 4 [] (.log (.abs (sub (.log x) (q 1)))) (.coth (sq x))
#guard !pointAt 4 [] (.log (.cos x)) (q 1)
#guard !pointAt 4 [] (.log (.sin x)) (q 1)
#guard pointAt 4 [] (.log (.neg (.cos x))) (.log (.neg (.sin x)))
#guard pointAt 1 [] (.log (.add (.cos x) (.sin x))) (.inv (sub (q 1) (.sin (.exp x))))
#guard pointAt 1 [] (.log (.tanh x)) (.log (.mul (.csch x) (.mul (.sech x) (.coth x))))
#guard !pointAt (-1) [] (.log (.tanh x)) (q 1)
#guard !pointAt (-1) [] (.log (.coth x)) (q 1)
#guard !pointAt 4 [] (.log (.sec x)) (q 1)
#guard !pointAt 4 [] (.log (.csc x)) (q 1)
#guard pointAt 1000000 [] (.log (.abs (.sin x))) (.log (.abs (.cos x)))
#guard !pointAt 1 [] (.inv (.add (.zpow x 1000000000) (q 1))) (.inv (.exp (.exp (.exp (.exp x)))))
-- `tan(π/2)`, `cot π`; a sine whose argument is known too roughly; rounding must not separate `3²⁰·(1/3)²⁰` from `1`
#guard !pointAt 1 [] (.tan (.mul (q (1/2)) .pi)) (q 1)
#guard !pointAt 1 [] (.cot .pi) (q 1)
#guard pointAt 3 [] (.inv (.sin (.exp x))) (q 1)
#guard !pointAt 900 [] (.inv (.sin (.exp x))) (q 1)
#guard !pointAt 40 [] (.inv (.sin (sub (.exp x) (q (235385266837019985407900 / 1000000))))) (q 1)
#guard pointAt 1 [] (.log (sub (.tan x) (q 1))) (.log (sub (q 1) (.cot x)))
#guard !pointAt 1 [] (.log (sub (.cot x) (q 1))) (q 1)
#guard !pointAt (1/3) [] (.inv (sub ((List.replicate 20 x).foldl .mul (q (3 ^ 20))) (q 1))) (q 1)
#guard !pointAt (1/3) [] (.inv (sub (.mul (q (3 ^ 20)) ((List.replicate 20 x).foldl .mul (q 1))) (q 1))) (q 1)
#guard !pointAt (-1) [] (.log (.cot x)) (.log (.zpow x 3))
#guard !pointAt (-1) [] (.log (.neg (.exp x))) (q 1)
#guard !pointAt (-1) [] (.log (.add (.exp x) x)) (.inv (.abs (.add x (q 1))))
/-! 21. The independent review of v2: every example of its report. First, conditions that never hold, hidden in the
integrand: the steps would accept any constant as the derivative of `x`. -/
def z21 : DExpr := .abs (.mul (q 0) x)
def e21 (z : DExpr) (r : ℚ) : DExpr := .add (q r) (.mul (q 0) (.zpow z (-2)))
abbrev A21 : List DExpr := [.abs (.mul (.rat 0) .x), .x]
#guard [5, 7, -3, 0, 22/7].all fun r => steps A21 [V A21 0] x (e21 z21 r) (.abs (ix A21 0) .done)
#guard [5, 7, -3, 0, 22/7, 1].all fun r => never A21 [V A21 0] x (e21 z21 r) (.abs (ix A21 0) .done)
def q21 : DExpr := .add (.add (p2 (.sin x)) (p2 (.cos x))) (q (-1))
abbrev A21b : List DExpr := [.sin .x, .cos .x, .abs (.add (.add (.zpow (.sin .x) 2) (.zpow (.cos .x) 2)) (.rat (-1)))]
def c21b : Cert A21b.length := .pyth (ix A21b 0) (ix A21b 1) (.abs (ix A21b 2) .done)
#guard steps A21b [V A21b 2] x (e21 (.abs q21) 5) c21b
#guard never A21b [V A21b 2] x (e21 (.abs q21) 5) c21b
-- `x + 0·log(−π)` and `−|π|/π`
abbrev A21c : List DExpr := [.abs .pi, .pi]
def d21c : DExpr := .add x (.mul (q 0) (.log (.neg .pi)))
def e21c : DExpr := .neg (.mul (.abs .pi) (.inv .pi))
def c21c : Cert A21c.length := .abs (ix A21c 0) (.pow (ix A21c 0) (.neg .pi) 2 .done)
#guard steps A21c [V A21c 1] d21c e21c c21c
#guard never A21c [V A21c 1] d21c e21c c21c
#guard never A21c [V A21c 1] d21c e21c (.pow (ix A21c 0) (.neg .pi) 2 .done)
/-! 22. Defined in the reader's sense, but no derivative there: `x·⌊x⌋` at `1`; isolated points. Every `⌊u⌋` is refused. -/
#guard steps [.x, .floor .x] [] (.mul x (.floor x)) (.floor x) .done
#guard no [.x, .floor .x] [] (.mul x (.floor x)) (.floor x) .done
#guard steps [.floor .x] [] (.floor x) (q 0) .done
#guard no [.floor .x] [] (.floor x) (q 0) .done
#guard no [.x, .floor .x] [] x (.add (q 1) (sub (.floor x) (.floor x))) .done
#guard no [.x] [] (.add x (.floor (q (1/2)))) (q 1) .done
def iso : DExpr := sq (.add (.add (.floor x) (.floor (.neg x))) (q 1))
#guard steps [iso, .floor .x, .floor (.neg .x)] [CMvPolynomial.X 0] iso (q 0) .done
#guard never [iso, .floor .x, .floor (.neg .x)] [CMvPolynomial.X 0] iso (q 0) .done
-- the same with `|u|` where `u` can be `0`. `x + 0·‖0·x‖` is defined everywhere, and the steps accept the derivative `5`
abbrev A22 : List DExpr := [.abs (.mul (.rat 0) .x), .abs (.abs (.mul (.rat 0) .x)), .x]
def c22 : Cert A22.length := .abs (ix A22 0) (.abs (ix A22 1) (.pow (ix A22 1) z21 2 .done))
#guard steps A22 [V A22 0] (.add x (.mul (q 0) (.abs z21))) (q 5) c22
#guard never A22 [V A22 0] (.add x (.mul (q 0) (.abs z21))) (q 5) c22
-- here a point exists (`x = −1`), and for every `x > 0` the claim `(x + 0)′ = −|x|/x` is wrong
def u22 : DExpr := .abs (.add (.abs x) (.neg x))
abbrev A22b : List DExpr := [.abs (.add (.abs .x) (.neg .x)), .abs (.abs (.add (.abs .x) (.neg .x))), .abs .x, .x]
def k22 : Cert A22b.length := .abs (ix A22b 0) (.abs (ix A22b 1) (.pow (ix A22b 1) u22 2 .done))
def d22 : DExpr := .add x (.mul (q 0) (.abs u22))
def f22 : DExpr := .neg (.mul (.abs x) (.inv x))
#guard steps A22b [V A22b 0, V A22b 3, V A22b 2] d22 f22 (.abs (ix A22b 2) (.split (ix A22b 2) x k22 k22))
#guard no A22b [V A22b 0, V A22b 3, V A22b 2] d22 f22 (.abs (ix A22b 2) (.split (ix A22b 2) x k22 k22))
-- `|u|` is accepted where `u ≠ 0` follows: from `log|u|`, `1/|u|`, `1/u`, `log u`, `√(u²)`; not from another formula, not
-- from `u⁰`, and not from nothing (`∫|x| = ½x|x|` is right at `0` too, but not proved)
abbrev Aab : List DExpr := [.x, .abs .x]
def Bab : List (Pol Aab.length) := [V Aab 0, V Aab 1, V Aab 0 + 3]
def hx : DExpr := .mul (.mul (q (1/2)) x) (.abs x)
def ab (g h : DExpr) : Bool := yes Aab Bab (.add hx (.mul (q 0) g)) (.add (.abs x) (.mul (q 0) h)) (.abs (ix Aab 1) .done)
def ab' (g h : DExpr) : Bool := steps Aab Bab (.add hx (.mul (q 0) g)) (.add (.abs x) (.mul (q 0) h)) (.abs (ix Aab 1) .done)
  && no Aab Bab (.add hx (.mul (q 0) g)) (.add (.abs x) (.mul (q 0) h)) (.abs (ix Aab 1) .done)
#guard ab (.log (.abs x)) (q 0) && ab (q 0) (.inv (.abs x)) && ab (.inv x) (q 0) && ab lx (q 0) && ab (q 0) (.zpow x (-1))
#guard ab (.log (p2 x)) (q 0) && ab (.inv (.zpow x 3)) (q 0) && ab (q 0) (.inv (p2 x))
#guard ab' (q 0) (q 0) && ab' (.log (.abs (.add x (q 3)))) (q 0) && ab' (.log (p2 (.add x (q 3)))) (q 0) && ab' (q 0) (.inv (.zpow x 0))
#guard ab' (.log (.zpow x 0)) (q 0) && ab' (.log (.abs (.zpow x 0))) (q 0)
/-! 23. The point and the parameters: one value for every parameter; a point for one choice says nothing about another. -/
def d23 : DExpr := .mul (.inv pa) (.arctan (.mul x (.inv pa)))
def f23 : DExpr := .inv (.add (p2 x) (p2 pa))
abbrev A23 : List DExpr := [.x, .param 0, .arctan (.mul .x (.inv (.param 0)))]
def k23 (pv : List ℚ) : Bool := checkA A23 [V A23 1, V A23 0 ^ 2 + V A23 1 ^ 2] ⟨d23, []⟩ f23 .done 1 pv
#guard k23 [1] && k23 [-1] && k23 [2, 7] && !k23 [0] && !k23 []
#guard !pointAt 1 [] (.param 7) (.param 7) && pointAt 1 (List.replicate 8 0) (.param 7) (.param 7) && !pointAt 1 (List.replicate 7 0) (.param 7) (.param 7)
#guard !pointAt 1 [] x (.param 0) && !pointAt 1 [] (.param 0) x && !pointAt 1 [1] x (.exp (.sin (.mul x (.param 1))))
#guard !checkA [.x, .param 0] [] ⟨.mul pa x, []⟩ pa .done 1 [] && checkA [.x, .param 0] [] ⟨.mul pa x, []⟩ pa .done 1 [0]
-- sums over roots are refused, whatever the rest (`rs0` stands for any: only the list's length is looked at)
instance : Nonempty RootSum := ⟨⟨[], 0, []⟩⟩
unsafe def rs0' : RootSum := unsafeCast (0 : ℕ)
@[implemented_by rs0'] opaque rs0 : RootSum
#guard checkA [.x] [] ⟨x, []⟩ (q 1) .done 1 [] && !checkA [.x] [] ⟨x, [rs0]⟩ (q 1) .done 1 []
#guard pointAt 0 [] (.zpow x 0) (q 0) && !pointAt (-8) [] (.rpow x (4/3)) (.rpow x (1/3))
#guard !pointAt 0 [] (sq x) x && !pointAt 0 [] (.inv x) x && !pointAt (1/3) [] (.inv (.add (.mul (q 3) x) (q (-1)))) x
#guard !pointAt 1 [] (.arcsin x) x && !pointAt 2 [] (.floor x) x && !pointAt 0 [] (.abs x) x
#guard !pointAt 1 [] (.inv q21) x && !pointAt 1 [] (.log (.add (p2 (sq (q 3))) (q (-3)))) x
#guard !pointAt 0 [] (.log (.add (sq (q 3)) (q (-17320508075688773/10000000000000000)))) x
#guard pointAt 0 [] (.log (.add (sq (q 3)) (q (-17320508075688772/10000000000000000)))) x
#guard pointAt (355/113) [] (.inv (sub x .pi)) x
-- too large or too small to see: refused (the limit of the enclosures)
#guard !pointAt (10^30) [] (.tan x) x && !pointAt (1/10^30) [] (.inv x) x
/-! 24. Powers are charged for before they are computed: `S = (1/(x + 1))^{k/2}`, `S·S` against `1`. With any budget the
steps end quickly, also for exponents that could never be written out. -/
def b24 (k b : ℕ) : Option ℕ :=
  let S : DExpr := .rpow (.inv (.add .x (.rat 1))) ((k : ℚ) / 2)
  let A : List DExpr := [S, .x]
  let B : List (Pol 2) := [CMvPolynomial.X 1 + 1]
  (run A B (condsA .x (.mul S S)) (.add (derivD .x) (.neg (.mul S S))) [] (.root (0 : Fin 2) .done) b).map fun r => b - r.2
#guard [161, 241, 1601, 1000000001].all fun k => [100, 1000, 20000].all fun b => (b24 k b).isNone
def S24 (k : ℕ) : DExpr := .rpow (.inv (.add x (q 1))) ((k : ℚ) / 2)
def d24 (k : ℕ) : DExpr := .mul (q (-1 / ((k : ℚ) - 1))) (.zpow (.add x (q 1)) (1 - k))
def y24 (k : ℕ) : Bool := yes [S24 k, .x] [CMvPolynomial.X 1 + 1] (d24 k) (p2 (S24 k)) (.root (0 : Fin 2) .done)
#guard y24 3 && y24 21
-- the exponent of a rule's left side, the exponent of an atom, a certificate's exponent
#guard !(run [.rpow .x (1 / 1000000007), .x] [] [] (.add (.zpow (.rpow x (1 / 1000000007)) 1000000007) (.neg x)) [] (.root (0 : Fin 2) .done) 20).isSome
#guard no A7b B7b (.mul (q (1/2)) (p2 x)) r7 (.root (ix A7b 1) (.pow (ix A7b 1) (.abs x) 1000000000 .done))
-- no budget accepts a wrong pair; the right one needs only a little
def b24' (r : ℚ) (b : ℕ) : Bool := (run [.x] [] [] (.add (derivD (.mul (q (1/2)) (p2 x))) (.neg (.mul (q r) x))) [] .done b).isSome
#guard ((List.range 600).all fun b => !b24' 2 (5 * b)) && b24' 1 100 && !b24' 1 3
/-! 25. The review's attacks that failed, each beside a right claim. -/
def w25 : DExpr := sq (sub (q 1) (p2 x))
#guard yes [w25, .x] [CMvPolynomial.X 0] (.arcsin x) (.inv w25) (.root ⟨0, by decide⟩ .done)
#guard no [w25, .x] [CMvPolynomial.X 0] (.arcsin x) (.neg (.inv w25)) (.root ⟨0, by decide⟩ .done)
#guard yes A7b B7b r7 (dv x r7) (.root (ix A7b 1) .done)
#guard no A7b B7b r7 (q 1) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
#guard no A7b B7b r7 (q 1) (.root (ix A7b 1) (.pow (ix A7b 1) x 2 .done))
#guard no A7 B7 r7 (q 1) (rr (.pow (ix A7 2) (.abs x) 2 .done))
#guard yes A7b B7b (.add r7 (.mul (q 0) lx)) (q 1) (.root (ix A7b 1) (.pow (ix A7b 1) x 2 .done))
#guard yes A11 [V A11 0] (.mul x (.log (p2 x))) (.add (.mul (q 2) (.log (.abs x))) (q 2)) (.logs (ix A11 1) [(ix A11 2, 2)] .done)
#guard no A11 [V A11 0] (.mul x (.log (p2 x))) (.add (.log (.abs x)) (q 2)) (.logs (ix A11 1) [(ix A11 2, 1)] .done)
#guard yes [.cos (.mul .pi .x), .pi, .x] [] (.sin (.mul .pi x)) (.mul .pi (.cos (.mul .pi x))) .done
#guard no [.pi, .x] [] (.mul .pi x) (q (22/7)) .done
abbrev A25 : List DExpr := [.rpow (.rat 21) (1 / 2), .rpow (.rat 3) (1 / 2), .rpow (.rat 7) (1 / 2), .x]
def r25 : DExpr := .mul (sq (q 3)) (sq (q 7))
def c25 (k : Cert A25.length) : Cert A25.length := .root (ix A25 0) (.root (ix A25 1) (.root (ix A25 2) k))
def t25 (f : DExpr) (k : Cert A25.length) : Bool := checkA A25 [V A25 0, V A25 1, V A25 2] ⟨.mul (sq (q 21)) x, []⟩ f (c25 k) 1 []
#guard t25 r25 (.pow (ix A25 0) r25 2 .done) && t25 (dv (q 21) (sq (q 21))) .done
#guard !t25 (.neg r25) (.pow (ix A25 0) (.neg r25) 2 .done) && !t25 (.neg r25) (.split (ix A25 0) r25 .done .done) && !t25 (.neg (sq (q 21))) .done
#guard never [.x] [CMvPolynomial.X 0] (.add (.mul (q 0) lx) (.mul (q 0) (.log (.neg x)))) x (.pow ⟨0, by decide⟩ (.neg x) 2 .done)
#guard never [.rpow (.rat (-1)) (1 / 2), .x] [CMvPolynomial.X 0] x (.add (q 1) (.mul (q 0) (sq (q (-1))))) .done
/-! 26. From v3's mutation table: guards that a second guard hides from the tests above. -/
#guard !steps [.x] [] x (.add (q 1) (.inv (sub x x))) .done
#guard !steps A7m B7m (.mul (q (1/2)) (p2 lx)) (dv (.abs lx) x) (.abs (ix A7m 2) (.pow (ix A7m 1) (.abs lx) 2 .done))
abbrev A26 : List DExpr := [.x, .rpow (.inv (.mul .x (.add .x (.rat 1)))) (1 / 2)]
def s26 : DExpr := sq (.inv (.mul x (.add x (q 1))))
-- a rule with two factors in its denominator, used on `(s + 1)² = s² + (2s + 1)`
def f26 : DExpr := sub (p2 (.add s26 (q 1))) (.mul (q 2) s26)
def l26 (r : ℚ) : DExpr := .add (sub (.log (.abs x)) (.log (.abs (.add x (q 1))))) (.mul (q r) x)
#guard yes A26 [V A26 0, V A26 0 + 1] (l26 1) f26 (.root (ix A26 1) .done)
#guard no A26 [V A26 0, V A26 0 + 1] (l26 2) f26 (.root (ix A26 1) .done)
#guard yes [.x, .arcsin (.rat (1/2))] [] x (q 1) .done && no [.x, .arcsin (.rat 2)] [] x (q 1) .done
/-! 27. The review of v3: `x²` as a real power is printed like the integer power, but is defined only for `x > 0`. As shown,
`(x² + |x|)` against `(1/3)x³ + (1/2)x²` is wrong for every `x < 0`. Refused in the integrand, in the display, and inside. -/
abbrev A27 : List DExpr := [.abs .x, .rpow .x 1, .x]
def B27 : List (Pol A27.length) := [V A27 1, V A27 2]
def c27 : Cert A27.length := .abs (ix A27 0) (.root (ix A27 1) (.pow (ix A27 0) x 2 .done))
def d27 : DExpr := .add (.mul (q (1/3)) (.rpow x 3)) (.mul (q (1/2)) (p2 x))
#guard steps A27 B27 d27 (.add (.rpow x 2) (.abs x)) c27
#guard no A27 B27 d27 (.add (.rpow x 2) (.abs x)) c27
#guard no [.x] [CMvPolynomial.X 0] (.add x (.mul (q 0) lx)) (.rpow x 0) .done
-- in the display only; in the integrand only; as the base of another power
#guard steps [.rpow x 1, x] [V [x,x] 0, V [x,x] 1] (.mul (q (1/2)) (.rpow x 2)) x (.root (ix [.rpow x 1, x] 0) .done)
#guard no [.rpow x 1, x] [V [x,x] 0, V [x,x] 1] (.mul (q (1/2)) (.rpow x 2)) x (.root (ix [.rpow x 1, x] 0) .done)
#guard steps [.rpow x 1, x] [V [x,x] 0, V [x,x] 1] (.mul (q (1/2)) (p2 x)) (.rpow x 1) (.root (ix [.rpow x 1, x] 0) .done)
#guard no [.rpow x 1, x] [V [x,x] 0, V [x,x] 1] (.mul (q (1/2)) (p2 x)) (.rpow x 1) (.root (ix [.rpow x 1, x] 0) .done)
def A27b : List DExpr := [.rpow (.rpow x 2) (1/2), .rpow x 1, x]
def f27b : DExpr := .rpow (.rpow x 2) (1/2)
def c27b : Cert A27b.length := .root (ix A27b 1) (.root (ix A27b 0) (.pow (ix A27b 0) x 2 .done))
#guard steps A27b [V A27b 1, V A27b 2] (.mul (q (1/2)) (p2 x)) f27b c27b
#guard no A27b [V A27b 1, V A27b 2] (.mul (q (1/2)) (p2 x)) f27b c27b
def g27 (r : ℚ) : DExpr := .add x (.sin (.mul (q 0) (.rpow x r)))
#guard yes [.x, .cos (.mul (.rat 0) (.rpow .x (1/2))), .rpow .x (1/2)] [CMvPolynomial.X 2] (g27 (1/2)) (q 1) .done
#guard no [.x, .cos (.mul (.rat 0) (.rpow .x 2)), .rpow .x 2] [CMvPolynomial.X 2, CMvPolynomial.X 0] (g27 2) (q 1) .done
end Risch.Display.Atoms.Test
