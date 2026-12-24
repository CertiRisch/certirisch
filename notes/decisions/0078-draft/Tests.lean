import Draft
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
/-! 1. `∫√(1 − x²) = ½x√(1 − x²) + ½arcsin x`; a sign changed; the root's rule left out. -/
def y := sq (sub (q 1) (p2 x))
abbrev A1 : List DExpr := [.x, .rpow (.add (.rat 1) (.neg (.zpow .x 2))) (1 / 2)]
def B1 : List (Pol A1.length) := [V A1 1]
#guard checkA A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
#guard !checkA A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.neg (.mul (q (1/2)) (.arcsin x)))) y (.root (ix A1 1) .done)
#guard !checkA A1 B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y .done
#guard !checkA A1 [] (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
/-! 2. `∫sin 2x = −cos² x`: pointwise, but only with the relation between `2x` and `x`; a wrong multiple; a wrong sign. -/
abbrev A2 : List DExpr := [.sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def s2 : DExpr := .sin (.mul (q 2) x)
#guard checkA A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !checkA A2 [] (.neg (p2 (.cos x))) s2 .done
#guard !checkA A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 3)] .done)
#guard !checkA A2 [] (p2 (.cos x)) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !checkA A2 [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 2, ix A2 1, 2)] .done)
/-! 3. `sin² + cos² = 1` is needed for `∫ (sin² x + cos² x) = x`; the pair must be of one argument. -/
#guard checkA A2 [] x (.add (p2 (.sin x)) (p2 (.cos x))) (.pyth (ix A2 1) (ix A2 2) .done)
#guard !checkA A2 [] x (.add (p2 (.sin x)) (p2 (.cos x))) .done
#guard !checkA A2 [] x (.add (p2 s2) (p2 (.cos x))) (.pyth (ix A2 0) (ix A2 2) .done)
/-! 4. `∫e^{2x} = ½(e^x)²`; the exponent wrong. -/
abbrev A4 : List DExpr := [.exp (.mul (.rat 2) .x), .exp .x, .x]
#guard checkA A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 2)] .done)
#guard !checkA A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
#guard !checkA A4 [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) .done
/-! 5. Parameters: `∫1/(a·x + b) = log|x + b/a|/a`; the missing-parentheses misprint `log|x + b/a|/a·c^2` for `/(a·c²)`. -/
abbrev A5 : List DExpr := [.x, .param 0, .param 1, .param 2, .log (.abs (.add .x (.mul (.param 1) (.inv (.param 0)))))]
def B5 : List (Pol A5.length) := [V A5 1, V A5 3, V A5 0 * V A5 1 + V A5 2]
def l5 : DExpr := .log (.abs (.add x (dv (.param 1) (.param 0))))
def f5 : DExpr := .inv (.add (.mul (.param 0) x) (.param 1))
#guard checkA A5 B5 (dv l5 (.param 0)) f5 .done
#guard !checkA A5 B5 l5 f5 .done
#guard checkA A5 B5 (dv l5 (.mul (.param 0) (p2 (.param 2)))) (dv f5 (p2 (.param 2))) .done
#guard !checkA A5 B5 (.mul (dv l5 (.param 0)) (p2 (.param 2))) (dv f5 (p2 (.param 2))) .done
/-! 6. `√63 = 3√7`, not `2√7`, and not `−3√7` (the squares agree: only `nn` refuses it). -/
abbrev A6 : List DExpr := [.x, .rpow (.rat 7) (1 / 2), .rpow (.rat 63) (1 / 2)]
def B6 : List (Pol A6.length) := [V A6 1, V A6 2]
def c6 (w : DExpr) : Cert A6.length := .root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) w 2 .done))
def d6 (r : ℚ) : DExpr := .mul (.mul (q r) (sq (q 7))) x
#guard checkA A6 B6 (d6 3) (sq (q 63)) (c6 (.mul (q 3) (sq (q 7))))
#guard !checkA A6 B6 (d6 2) (sq (q 63)) (c6 (.mul (q 2) (sq (q 7))))
#guard !checkA A6 B6 (d6 (-3)) (sq (q 63)) (c6 (.mul (q (-3)) (sq (q 7))))
-- the 0-th powers always agree
#guard !checkA A6 B6 (d6 2) (sq (q 63)) (.root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) (.mul (q 2) (sq (q 7))) 0 .done)))
/-! 7. `√(x²) = |x|` and not `x`; a claim true for both signs; one true for one sign only. -/
abbrev A7 : List DExpr := [.x, .abs .x, .rpow (.zpow .x 2) (1 / 2)]
def B7 : List (Pol A7.length) := [V A7 0, V A7 1, V A7 2]
def r7 : DExpr := sq (p2 x)
def rr (k : Cert A7.length) : Cert A7.length := .abs (ix A7 1) (.root (ix A7 2) k)
#guard checkA A7 B7 (.mul (.mul (q (1/2)) x) (.abs x)) r7 (rr (.pow (ix A7 2) (.abs x) 2 .done))
#guard !checkA A7 B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.pow (ix A7 2) x 2 .done))
#guard !checkA A7 B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.split (ix A7 2) x .done .done))
abbrev A7b : List DExpr := [.x, .rpow (.zpow .x 2) (1 / 2)]
def B7b : List (Pol A7b.length) := [V A7b 0, V A7b 1]
#guard checkA A7b B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
-- the same without the root's own rule: `atom² = x²` is then unproved
#guard !checkA A7b B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.split (ix A7b 1) x .done .done)
-- right only where `x > 0`: refused, in each order of the branches
#guard !checkA A7b B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
#guard !checkA A7b B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) (.neg x) .done .done))
-- `w = x^1`, `w = 1/(1/x)`: not visibly nonnegative
#guard !checkA A7b B7b (.mul (q (1/2)) (p2 x)) r7 (.root (ix A7b 1) (.pow (ix A7b 1) (.zpow x 1) 2 .done))
#guard !checkA A7b B7b (.mul (q (1/2)) (p2 x)) (.mul r7 (dv (.inv x) (.inv x))) (.root (ix A7b 1) (.pow (ix A7b 1) (.inv (.inv x)) 2 .done))
#guard checkA A7 B7 (.mul (.mul (q (1/2)) x) (.abs x)) (.mul r7 (dv (.inv x) (.inv x)))
  (rr (.pow (ix A7 2) (.inv (.inv (.abs x))) 2 .done)) == false
-- `√(log² x) = log x` is refused, and so is the converse, `log x = |log x|`
abbrev A7l : List DExpr := [.x, .log .x, .rpow (.zpow (.log .x) 2) (1 / 2)]
def B7l : List (Pol A7l.length) := [V A7l 0, V A7l 1, V A7l 2]
def lx : DExpr := .log x
#guard !checkA A7l B7l (.mul (q (1/2)) (p2 lx)) (dv (sq (p2 lx)) x) (.root (ix A7l 2) (.pow (ix A7l 2) lx 2 .done))
#guard checkA A7l B7l (.mul (q (1/3)) (.zpow lx 3)) (dv (p2 (sq (p2 lx))) x) (.root (ix A7l 2) .done)
abbrev A7m : List DExpr := [.x, .log .x, .abs (.log .x)]
def B7m : List (Pol A7m.length) := [V A7m 0, V A7m 1, V A7m 2]
#guard !checkA A7m B7m (.mul (q (1/2)) (p2 lx)) (dv (.abs lx) x) (.abs (ix A7m 2) (.pow (ix A7m 1) (.abs lx) 2 .done))
#guard checkA A7m B7m (.mul (.mul (q (1/2)) lx) (.abs lx)) (dv (.abs lx) x) (.abs (ix A7m 2) .done)
/-! 8. Positivity comes from the formulas' own conditions: `√((x + 1)²) = x + 1` once `log(x + 1)` is there (`x + 1 > 0`),
and is refused without it, with the other sign, or with only `x + 1 ≠ 0` (`log|x + 1|`). -/
abbrev A8 : List DExpr := [.x, .rpow (.zpow (.add .x (.rat 1)) 2) (1 / 2)]
def w8 : DExpr := .add x (q 1)
def d8 : DExpr := .add (.mul (q (1/2)) (p2 x)) x
def c8 (w : DExpr) : Cert A8.length := .root (ix A8 1) (.pow (ix A8 1) w 2 .done)
def B8 : List (Pol A8.length) := [V A8 0 + 1, V A8 1]
def f8 : DExpr := .add (sq (p2 w8)) (.inv w8)
#guard checkA A8 B8 (.add d8 (.log w8)) f8 (c8 w8)
#guard !checkA A8 B8 d8 (sq (p2 w8)) (c8 w8)
#guard !checkA A8 B8 (.add d8 (.log (.abs w8))) f8 (c8 w8)
#guard !checkA A8 B8 (.add (.neg d8) (.log w8)) f8 (c8 (.neg w8))
#guard checkA A8 B8 (.add (.neg d8) (.log (.neg w8))) f8 (c8 (.neg w8))
-- the review's example: `∫log x·√(x²) = ½x² log x − ¼x²`
abbrev A8b : List DExpr := [.x, .rpow (.zpow .x 2) (1 / 2), .log .x]
def d8b (r : ℚ) : DExpr := sub (.mul (.mul (q (1/2)) (p2 x)) lx) (.mul (q r) (p2 x))
#guard checkA A8b [V A8b 0, V A8b 1] (d8b (1/4)) (.mul lx r7) (.root (ix A8b 1) (.pow (ix A8b 1) x 2 .done))
#guard !checkA A8b [V A8b 0, V A8b 1] (d8b (1/2)) (.mul lx r7) (.root (ix A8b 1) (.pow (ix A8b 1) x 2 .done))
/-! 9. Atoms must be defined where the formulas are: `√(−1)` and `log(−1)` are refused even when unused, and so is a
`w` that is not (`1/(x − 5)`). -/
#guard checkA [.x] [] x (q 1) .done
#guard !checkA [.x, .rpow (.rat (-1)) (1 / 2)] [] x (q 1) .done
#guard !checkA [.x, .log (.rat (-1))] [] x (q 1) .done
#guard !checkA [.x, .inv (.rat 0)] [] x (q 1) .done
def h9 : DExpr := .inv (sub x (q 5))
def w9 : DExpr := .mul (.mul (sub x (q 5)) h9) x
def B9 : List (Pol A7b.length) := B7b ++ [V A7b 0 - 5]
#guard !checkA A7b B9 (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) w9 .done .done))
-- the same in `pow`: `√(x²) = |x|·((x − 5)/(x − 5))²`, visibly nonnegative but undefined at `5`
#guard !checkA A7 (B7 ++ [V A7 0 - 5]) (.mul (.mul (q (1/2)) x) (.abs x)) r7 (rr (.pow (ix A7 2) (.mul (.abs x) (p2 (.mul (sub x (q 5)) h9))) 2 .done))
-- an atom that needs `x > 0` where only `x ≠ 0` is known
#guard !checkA [.x, .rpow .x (1 / 2)] [CMvPolynomial.X 0] (.log (.abs x)) (.inv x) .done
#guard checkA [.x, .rpow .x (1 / 2)] [CMvPolynomial.X 0] lx (.inv x) .done
/-! 10. Factor lists cannot create evidence: `0`, constants or missing factors in `B`. -/
#guard !checkA [.x] [0] (.log (.abs x)) (.inv x) .done
#guard checkA [.x] [0, CMvPolynomial.X 0] (.log (.abs x)) (.inv x) .done
#guard !checkA [.x] [1, 0] (q 5) (dv (q 0) (q 0)) .done
#guard !checkA [.x] [CMvPolynomial.X 0 + 1] (.log (.abs x)) (.inv x) .done
-- `1/(x − x)` has no value, also where it would cancel
#guard !checkA [.x] [] x (.add (q 1) (.inv (sub x x))) .done
/-! 11. Logarithms: `log(x²) = 2 log|x|`, not `3 log|x|`; `log(e^x) = x`. -/
abbrev A11 : List DExpr := [.x, .log (.zpow .x 2), .log (.abs .x)]
def f11 : DExpr := dv (.log (p2 x)) x
#guard checkA A11 [V A11 0] (p2 (.log (.abs x))) f11 (.logs (ix A11 1) [(ix A11 2, 2)] .done)
#guard !checkA A11 [V A11 0] (.mul (q (3/2)) (p2 (.log (.abs x)))) f11 (.logs (ix A11 1) [(ix A11 2, 3)] .done)
abbrev A11b : List DExpr := [.x, .log (.exp .x), .exp .x]
#guard checkA A11b [] (.mul (q (1/2)) (p2 x)) (.log (.exp x)) (.logExp (ix A11b 1) .done)
#guard !checkA A11b [] (p2 x) (.log (.exp x)) (.logExp (ix A11b 1) .done)
/-! 12. Hyperbolic functions through `e^x`. -/
abbrev A12 : List DExpr := [.exp .x, .x]
def B12 : List (Pol A12.length) := [V A12 0, V A12 0 ^ 2 + 1, V A12 0 ^ 2 - 1]
#guard checkA A12 B12 (.cosh x) (.sinh x) .done
#guard !checkA A12 B12 (.sinh x) (.sinh x) .done
#guard checkA A12 B12 (.log (.cosh x)) (.tanh x) .done
#guard checkA A12 B12 (.neg (.coth x)) (p2 (.csch x)) .done
#guard !checkA A12 B12 (.coth x) (p2 (.csch x)) .done
/-! 13. Zero and constant inputs; a floor is constant off its jumps (the conditions exclude them: nothing is said across). -/
#guard checkA [.x] [] (q 5) (q 0) .done
#guard !checkA [.x] [] x (q 0) .done
#guard checkA [.x] [] (.add x (.floor x)) (q 1) .done
/-! 14. `∫x/√(4x − x²) = −√(4x − x²) + 2 arcsin(x/2 − 1)`: the second root is half the first; with the coefficient wrong. -/
def p14 : DExpr := sub (.mul (q 4) x) (p2 x)
def u14 : DExpr := sub (.mul (q (1/2)) x) (q 1)
abbrev A14 : List DExpr := [.x, .rpow (.add (.mul (.rat 4) .x) (.neg (.zpow .x 2))) (1 / 2),
  .rpow (.add (.rat 1) (.neg (.zpow (.add (.mul (.rat (1/2)) .x) (.neg (.rat 1))) 2))) (1 / 2)]
def c14 (r : ℚ) : Cert A14.length := .root (ix A14 1) (.root (ix A14 2) (.pow (ix A14 2) (.mul (q r) (sq p14)) 2 .done))
def d14 (r : ℚ) : DExpr := .add (.neg (sq p14)) (.mul (q r) (.arcsin u14))
#guard checkA A14 [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (c14 (1/2))
#guard !checkA A14 [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (1/2))
#guard !checkA A14 [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (-1/2))
#guard !checkA A14 [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (.root (ix A14 1) (.root (ix A14 2) .done))
/-! 15. From the mutation table: forgeries consistent with one wrong step each. -/
-- `1/(x + 1)` is not `1`, whatever the factor list
#guard !checkA [.x] [CMvPolynomial.X 0] x (.inv (.add x (q 1))) .done
-- a rule with a denominator: `(√(1/x))² + 1 = 1/x + 1`
abbrev A15 : List DExpr := [.x, .rpow (.inv .x) (1 / 2)]
def r15 : DExpr := p2 (sq (.inv x))
#guard checkA A15 [V A15 0] (.add (.log (.abs x)) x) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard !checkA A15 [V A15 0] (.mul (q 2) (.log (.abs x))) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard checkA A15 [V A15 0] (.add (.log (.abs x)) x) (sub (p2 (.add (sq (.inv x)) (q 1))) (.mul (q 2) (sq (.inv x))))
  (.root (ix A15 1) .done)
-- `e^{2x} = (e^x)³` and the answer that would follow
#guard !checkA A4 [] (.mul (q (1/3)) (.zpow (.exp x) 3)) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
-- `∫cos 2x = sin x cos x`; `cos 2x = cos x` from a pair of two arguments, and `∫cos 2x = sin x`
abbrev A15c : List DExpr := [.cos (.mul (.rat 2) .x), .sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def co : DExpr := .cos (.mul (q 2) x)
#guard checkA A15c [] (.mul (.sin x) (.cos x)) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 2)] .done)
#guard !checkA A15c [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 1, ix A15c 3, 1)] .done)
#guard !checkA A15c [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 1)] .done)
-- `|x|` is not `x`
#guard !checkA [.x, .abs .x] [] (.mul (q (1/2)) (p2 x)) (.abs x) (.abs ⟨1, by decide⟩ .done)
-- `(x^{2/3})³ = x²`, not `x`
abbrev A15r : List DExpr := [.x, .rpow .x (2 / 3)]
def r23 : DExpr := .zpow (.rpow x (2 / 3)) 3
#guard checkA A15r [] (.mul (q (1/3)) (.zpow x 3)) r23 (.root (ix A15r 1) .done)
#guard !checkA A15r [] (.mul (q (1/2)) (p2 x)) r23 (.root (ix A15r 1) .done)
/-! 16. From the review: every function and every step in a true and a false claim. -/
abbrev A16 : List DExpr := [.sin .x, .cos .x, .x]
def B16 : List (Pol A16.length) := [V A16 0, V A16 1]
def py : Cert A16.length := .pyth (ix A16 0) (ix A16 1) .done
#guard checkA A16 B16 (.log (.abs (.sin x))) (.cot x) .done
#guard !checkA A16 B16 (.neg (.log (.abs (.cos x)))) (.cot x) .done
#guard checkA A16 B16 (.neg (.log (.abs (.cos x)))) (.tan x) .done
#guard checkA A16 B16 (.tan x) (p2 (.sec x)) py
#guard !checkA A16 B16 (.neg (.cot x)) (p2 (.sec x)) py
#guard checkA A16 B16 (.neg (.cot x)) (p2 (.csc x)) py
#guard !checkA A16 B16 (.tan x) (p2 (.csc x)) py
#guard checkA A12 B12 (.tanh x) (p2 (.sech x)) .done
#guard !checkA A12 B12 (.neg (.coth x)) (p2 (.sech x)) .done
#guard !checkA A12 B12 (.tanh x) (p2 (.csch x)) .done
#guard checkA A12 B12 (.mul (q (1/2)) (sub (.exp x) (.exp (.neg x)))) (.cosh x) .done == false
#guard checkA A12 B12 (.mul (q (1/2)) (sub (.exp x) (.inv (.exp x)))) (.cosh x) .done
#guard !checkA A12 B12 (sub (.exp x) (.inv (.exp x))) (.cosh x) .done
-- `∫cos(x − a)`, `∫sin(x + a)`: two arguments, a negative multiple, the signs of the addition formulas
abbrev A16a : List DExpr := [.cos (.add .x (.neg (.param 0))), .sin (.add .x (.param 0)), .sin .x, .cos .x, .sin (.param 0), .cos (.param 0), .x, .param 0]
def pa : DExpr := .param 0
def an (i : Fin A16a.length) (k : ℤ) : Cert A16a.length := .angle i [(ix A16a 2, ix A16a 3, 1), (ix A16a 4, ix A16a 5, k)] .done
#guard checkA A16a [] (sub (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) (-1))
#guard !checkA A16a [] (.add (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) (-1))
#guard !checkA A16a [] (.add (.mul (.sin x) (.cos pa)) (.mul (.cos x) (.sin pa))) (.cos (sub x pa)) (an (ix A16a 0) 1)
#guard checkA A16a [] (sub (.mul (.sin x) (.sin pa)) (.mul (.cos x) (.cos pa))) (.sin (.add x pa)) (an (ix A16a 1) 1)
#guard !checkA A16a [] (.neg (.add (.mul (.cos x) (.cos pa)) (.mul (.sin x) (.sin pa)))) (.sin (.add x pa)) (an (ix A16a 1) 1)
-- `∫(1/x + 1)²`: a power of a fraction
#guard checkA [.x] [CMvPolynomial.X 0] (.add (.add (.neg (.inv x)) (.mul (q 2) (.log (.abs x)))) x) (p2 (.add (.inv x) (q 1))) .done
#guard !checkA [.x] [CMvPolynomial.X 0] (.add (.add (.log (.abs x)) (.mul (q 2) x)) (.mul (q (1/2)) (p2 x))) (p2 (.add (.inv x) (q 1))) .done
-- atoms that differ only in an exponent; powers of another base; a power that is no integer power of the atom
#guard !checkA [.zpow .x 2, .x] [] (.mul (q (1/2)) (p2 x)) (p2 x) .done
abbrev A16r : List DExpr := [.x, .rpow .x (1 / 2)]
def B16r : List (Pol A16r.length) := [V A16r 1]
#guard checkA A16r B16r (.mul (q (2/3)) (.rpow x (3/2))) (sq x) .done
#guard !checkA A16r B16r (.mul (q (2/3)) (.rpow x (3/2))) (sq (.add x (q 1))) .done
#guard !checkA A16r B16r (.mul (q (1/2)) (p2 x)) (.rpow x (1/3)) (.root (ix A16r 1) .done)
-- `log(x^{2}) = 2 log x` for a rational power
abbrev A16l : List DExpr := [.x, .log (.rpow .x (2 / 3)), .log .x]
def f16 : DExpr := .log (.rpow x (2 / 3))
#guard checkA A16l [V A16l 0] (.mul (q (2/3)) (sub (.mul x lx) x)) f16 (.logExp (ix A16l 1) .done)
#guard !checkA A16l [V A16l 0] (sub (.mul x lx) x) f16 (.logExp (ix A16l 1) .done)
-- `log|−x| = log|x|`: arguments that agree up to sign
abbrev A16m : List DExpr := [.x, .log (.abs (.neg .x)), .log (.abs .x)]
#guard checkA A16m [V A16m 0] (.mul (q (1/2)) (p2 (.log (.abs x)))) (dv (.log (.abs (.neg x))) x) (.logs (ix A16m 1) [(ix A16m 2, 1)] .done)
/-! 17. Claims that would be empty: `y` in a formula of `x`; a false condition on a number. Each is accepted by the rest of
the check (the twin beside it), and refused. -/
#guard !checkA [.x] [] (.add x .y) (q 1) .done
#guard !checkA [.x, .y] [] x (.add (q 1) (.add .y (.neg .y))) .done
#guard checkA [.x] [] (.add x (.log (q 2))) (q 1) .done
#guard !checkA [.x] [] (.add x (.log (q (-1)))) (q 1) .done
#guard !checkA [.x] [] (.add x (.log (.neg (q 1)))) (q 1) .done
def as (r : ℚ) : DExpr := sq (sub (q 1) (p2 (q r)))
#guard checkA [.x, as (1/2)] [CMvPolynomial.X 1] (.add x (.arcsin (q (1/2)))) (q 1) .done
#guard !checkA [.x, as 2] [CMvPolynomial.X 1] (.add x (.arcsin (q 2))) (q 1) .done
#guard !checkA [.x] [] (.add x (.abs (sub (q 1) (q 1)))) (q 1) .done
abbrev A17 : List DExpr := [.x, .rpow (.neg (.rat 1)) (1 / 2)]
#guard !checkA A17 [V A17 1] (.mul (sq (.neg (q 1))) x) (sq (.neg (q 1))) .done
/-! 18. The budget: rules that rewrite an atom to itself or to something larger, and formulas too large to write out. -/
def bud (A : List DExpr) (d f : DExpr) (c : Cert A.length) : Bool := (run A [] (condsA d f) (.add (derivD d) (.neg f)) [] c 20000).isSome
#guard bud [.exp .x, .x] (.exp x) (.exp x) .done
#guard !bud [.exp .x, .x] (.exp x) (.exp x) (.exps ⟨0, by decide⟩ [(⟨0, by decide⟩, 1)] .done)
#guard !checkA [.exp .x, .x] [] (.exp x) (.exp x) (.exps ⟨0, by decide⟩ [(⟨0, by decide⟩, 1)] .done)
#guard bud A2 (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !bud A2 (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 1000000000)] .done)
#guard bud [.x, .param 0] (q 1) (sub (.zpow (.add (.add x pa) (q 1)) 3) (.zpow (.add (.add x pa) (q 1)) 3)) .done
#guard !bud [.x, .param 0] (q 1) (sub (.zpow (.add (.add x pa) (q 1)) 1000000000) (.zpow (.add (.add x pa) (q 1)) 1000000000)) .done
#guard bud [.x] (q 1) (sub (.zpow (q 2) 64) (.zpow (q 2) 64)) .done
#guard !bud [.x] (q 1) (sub (.zpow (q 2) 1000000000) (.zpow (q 2) 1000000000)) .done
/-! 19. A curve needs no new step: for `y² = x`, the starting rule `y² = x`, and `d/dx (⅔xy) = ⅔y + ⅔x·y′` with
`y′ = 1/(2y)`. -/
abbrev A19 : List DExpr := [.x, .y]
def g19 (r : ℚ) : DExpr := sub (.add (.mul (q (2/3)) .y) (.mul (.mul (q (2/3)) x) (dv (q r) .y))) .y
def rule19 : Rule A19.length := ⟨ix A19 1, 2, .ofP (V A19 0)⟩
#guard (run A19 [V A19 1] [.ne0 .y] (g19 (1/2)) [rule19] .done W).isSome
#guard !(run A19 [V A19 1] [.ne0 .y] (g19 1) [rule19] .done W).isSome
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
end Risch.Display.Atoms.Test
