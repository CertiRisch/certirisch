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
#guard checkA A1 [] B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
#guard !checkA A1 [] B1 (.add (.mul (.mul (q (1/2)) x) y) (.neg (.mul (q (1/2)) (.arcsin x)))) y (.root (ix A1 1) .done)
#guard !checkA A1 [] B1 (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y .done
#guard !checkA A1 [] [] (.add (.mul (.mul (q (1/2)) x) y) (.mul (q (1/2)) (.arcsin x))) y (.root (ix A1 1) .done)
/-! 2. `∫sin 2x = −cos² x`: pointwise, but only with the relation between `2x` and `x`; a wrong multiple; a wrong sign. -/
abbrev A2 : List DExpr := [.sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def s2 : DExpr := .sin (.mul (q 2) x)
#guard checkA A2 [] [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !checkA A2 [] [] (.neg (p2 (.cos x))) s2 .done
#guard !checkA A2 [] [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 3)] .done)
#guard !checkA A2 [] [] (p2 (.cos x)) s2 (.angle (ix A2 0) [(ix A2 1, ix A2 2, 2)] .done)
#guard !checkA A2 [] [] (.neg (p2 (.cos x))) s2 (.angle (ix A2 0) [(ix A2 2, ix A2 1, 2)] .done)
/-! 3. `sin² + cos² = 1` is needed for `∫ (sin² x + cos² x) = x`; the pair must be of one argument. -/
#guard checkA A2 [] [] x (.add (p2 (.sin x)) (p2 (.cos x))) (.pyth (ix A2 1) (ix A2 2) .done)
#guard !checkA A2 [] [] x (.add (p2 (.sin x)) (p2 (.cos x))) .done
#guard !checkA A2 [] [] x (.add (p2 s2) (p2 (.cos x))) (.pyth (ix A2 0) (ix A2 2) .done)
/-! 4. `∫e^{2x} = ½(e^x)²`; the exponent wrong. -/
abbrev A4 : List DExpr := [.exp (.mul (.rat 2) .x), .exp .x, .x]
#guard checkA A4 [] [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 2)] .done)
#guard !checkA A4 [] [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
#guard !checkA A4 [] [] (.mul (q (1/2)) (p2 (.exp x))) (.exp (.mul (q 2) x)) .done
/-! 5. Parameters: `∫1/(a·x + b) = log|x + b/a|/a`; the missing-parentheses misprint `log|x + b/a|/a·c^2` for `/(a·c²)`. -/
abbrev A5 : List DExpr := [.x, .param 0, .param 1, .param 2, .log (.abs (.add .x (.mul (.param 1) (.inv (.param 0)))))]
def B5 : List (Pol A5.length) := [V A5 1, V A5 3, V A5 0 * V A5 1 + V A5 2]
def l5 : DExpr := .log (.abs (.add x (dv (.param 1) (.param 0))))
def f5 : DExpr := .inv (.add (.mul (.param 0) x) (.param 1))
#guard checkA A5 [] B5 (dv l5 (.param 0)) f5 .done
#guard !checkA A5 [] B5 l5 f5 .done
#guard checkA A5 [] B5 (dv l5 (.mul (.param 0) (p2 (.param 2)))) (dv f5 (p2 (.param 2))) .done
#guard !checkA A5 [] B5 (.mul (dv l5 (.param 0)) (p2 (.param 2))) (dv f5 (p2 (.param 2))) .done
/-! 6. `√63 = 3√7`, not `2√7`, and not `−3√7` (the squares agree: only `nn` refuses it). -/
abbrev A6 : List DExpr := [.x, .rpow (.rat 7) (1 / 2), .rpow (.rat 63) (1 / 2)]
def B6 : List (Pol A6.length) := [V A6 1, V A6 2]
def c6 (w : DExpr) : Cert A6.length := .root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) w 2 .done))
def d6 (r : ℚ) : DExpr := .mul (.mul (q r) (sq (q 7))) x
#guard checkA A6 [] B6 (d6 3) (sq (q 63)) (c6 (.mul (q 3) (sq (q 7))))
#guard !checkA A6 [] B6 (d6 2) (sq (q 63)) (c6 (.mul (q 2) (sq (q 7))))
#guard !checkA A6 [] B6 (d6 (-3)) (sq (q 63)) (c6 (.mul (q (-3)) (sq (q 7))))
-- the 0-th powers always agree
#guard !checkA A6 [] B6 (d6 2) (sq (q 63)) (.root (ix A6 1) (.root (ix A6 2) (.pow (ix A6 2) (.mul (q 2) (sq (q 7))) 0 .done)))
/-! 7. `√(x²) = |x|` and not `x`; a claim true for both signs; one true for one sign only. -/
abbrev A7 : List DExpr := [.x, .abs .x, .rpow (.zpow .x 2) (1 / 2)]
def B7 : List (Pol A7.length) := [V A7 0, V A7 1, V A7 2]
def r7 : DExpr := sq (p2 x)
def rr (k : Cert A7.length) : Cert A7.length := .abs (ix A7 1) (.root (ix A7 2) k)
#guard checkA A7 [] B7 (.mul (.mul (q (1/2)) x) (.abs x)) r7 (rr (.pow (ix A7 2) (.abs x) 2 .done))
#guard !checkA A7 [] B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.pow (ix A7 2) x 2 .done))
#guard !checkA A7 [] B7 (.mul (q (1/2)) (p2 x)) r7 (rr (.split (ix A7 2) x .done .done))
abbrev A7b : List DExpr := [.x, .rpow (.zpow .x 2) (1 / 2)]
def B7b : List (Pol A7b.length) := [V A7b 0, V A7b 1]
#guard checkA A7b [] B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
-- the same without the root's own rule: `atom² = x²` is then unproved
#guard !checkA A7b [] B7b (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.split (ix A7b 1) x .done .done)
-- right only where `x > 0`: refused, in each order of the branches
#guard !checkA A7b [] B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) x .done .done))
#guard !checkA A7b [] B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.split (ix A7b 1) (.neg x) .done .done))
#guard checkA A7b [x] B7b (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.pow (ix A7b 1) x 2 .done))
/-! 8. A sign assumption must be stated: `∫√((x + 1)²) = ½x² + x` for `x + 1 > 0` (`S = [x + 1]`). -/
abbrev A8 : List DExpr := [.x, .rpow (.zpow (.add .x (.rat 1)) 2) (1 / 2)]
def w8 : DExpr := .add x (q 1)
def d8 : DExpr := .add (.mul (q (1/2)) (p2 x)) x
def c8 (w : DExpr) : Cert A8.length := .root (ix A8 1) (.pow (ix A8 1) w 2 .done)
def B8 : List (Pol A8.length) := [V A8 0 + 1, V A8 1]
#guard checkA A8 [w8] B8 d8 (sq (p2 w8)) (c8 w8)
#guard !checkA A8 [] B8 d8 (sq (p2 w8)) (c8 w8)
#guard !checkA A8 [.neg w8] B8 d8 (sq (p2 w8)) (c8 w8)
#guard checkA A8 [.neg w8] B8 (.neg d8) (sq (p2 w8)) (c8 (.neg w8))
/-! 9. Atoms must be defined where the formulas are: `√(−1)` and `log(−1)` are refused even when unused, and so is a
`w` that is not (`1/(x − 5)`). -/
#guard checkA [.x] [] [] x (q 1) .done
#guard !checkA [.x, .rpow (.rat (-1)) (1 / 2)] [] [] x (q 1) .done
#guard !checkA [.x, .log (.rat (-1))] [] [] x (q 1) .done
#guard !checkA [.x, .inv (.rat 0)] [] [] x (q 1) .done
def h9 : DExpr := .inv (sub x (q 5))
def w9 : DExpr := .mul (.mul (sub x (q 5)) h9) x
def B9 : List (Pol A7b.length) := B7b ++ [V A7b 0 - 5]
#guard !checkA A7b [] B9 (.mul (q (1/3)) (.zpow x 3)) (p2 r7) (.root (ix A7b 1) (.split (ix A7b 1) w9 .done .done))
-- `w` positive only by assumption, undefined at `5`
#guard !checkA A7b [w9] B9 (.mul (q (1/3)) (.zpow x 3)) (.mul x r7) (.root (ix A7b 1) (.pow (ix A7b 1) w9 2 .done))
/-! 10. Factor lists cannot create evidence: `0`, constants or missing factors in `B`. -/
#guard !checkA [.x] [] [0] (.log (.abs x)) (.inv x) .done
#guard checkA [.x] [] [0, CMvPolynomial.X 0] (.log (.abs x)) (.inv x) .done
#guard !checkA [.x] [] [1, 0] (q 5) (dv (q 0) (q 0)) .done
#guard !checkA [.x] [] [CMvPolynomial.X 0 + 1] (.log (.abs x)) (.inv x) .done
/-! 11. Logarithms: `log(x²) = 2 log|x|`, not `3 log|x|`; `log(e^x) = x`. -/
abbrev A11 : List DExpr := [.x, .log (.zpow .x 2), .log (.abs .x)]
def f11 : DExpr := dv (.log (p2 x)) x
#guard checkA A11 [] [V A11 0] (p2 (.log (.abs x))) f11 (.logs (ix A11 1) [(ix A11 2, 2)] .done)
#guard !checkA A11 [] [V A11 0] (.mul (q (3/2)) (p2 (.log (.abs x)))) f11 (.logs (ix A11 1) [(ix A11 2, 3)] .done)
abbrev A11b : List DExpr := [.x, .log (.exp .x), .exp .x]
#guard checkA A11b [] [] (.mul (q (1/2)) (p2 x)) (.log (.exp x)) (.logExp (ix A11b 1) .done)
#guard !checkA A11b [] [] (p2 x) (.log (.exp x)) (.logExp (ix A11b 1) .done)
/-! 12. Hyperbolic functions through `e^x`. -/
abbrev A12 : List DExpr := [.exp .x, .x]
def B12 : List (Pol A12.length) := [V A12 0, V A12 0 ^ 2 + 1, V A12 0 ^ 2 - 1]
#guard checkA A12 [] B12 (.cosh x) (.sinh x) .done
#guard !checkA A12 [] B12 (.sinh x) (.sinh x) .done
#guard checkA A12 [] B12 (.log (.cosh x)) (.tanh x) .done
#guard checkA A12 [] B12 (.neg (.coth x)) (p2 (.csch x)) .done
#guard !checkA A12 [] B12 (.coth x) (p2 (.csch x)) .done
/-! 13. Zero and constant inputs; a floor is constant off its jumps (the conditions exclude them: nothing is said across). -/
#guard checkA [.x] [] [] (q 5) (q 0) .done
#guard !checkA [.x] [] [] x (q 0) .done
#guard checkA [.x] [] [] (.add x (.floor x)) (q 1) .done
/-! 14. `∫x/√(4x − x²) = −√(4x − x²) + 2 arcsin(x/2 − 1)`: the second root is half the first; with the coefficient wrong. -/
def p14 : DExpr := sub (.mul (q 4) x) (p2 x)
def u14 : DExpr := sub (.mul (q (1/2)) x) (q 1)
abbrev A14 : List DExpr := [.x, .rpow (.add (.mul (.rat 4) .x) (.neg (.zpow .x 2))) (1 / 2),
  .rpow (.add (.rat 1) (.neg (.zpow (.add (.mul (.rat (1/2)) .x) (.neg (.rat 1))) 2))) (1 / 2)]
def c14 (r : ℚ) : Cert A14.length := .root (ix A14 1) (.root (ix A14 2) (.pow (ix A14 2) (.mul (q r) (sq p14)) 2 .done))
def d14 (r : ℚ) : DExpr := .add (.neg (sq p14)) (.mul (q r) (.arcsin u14))
#guard checkA A14 [] [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (c14 (1/2))
#guard !checkA A14 [] [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (1/2))
#guard !checkA A14 [] [V A14 1, V A14 2] (d14 (-2)) (dv x (sq p14)) (c14 (-1/2))
#guard !checkA A14 [] [V A14 1, V A14 2] (d14 2) (dv x (sq p14)) (.root (ix A14 1) (.root (ix A14 2) .done))
/-! 15. From the mutation table: forgeries consistent with one wrong step each. -/
-- `1/(x + 1)` is not `1`, whatever the factor list
#guard !checkA [.x] [] [CMvPolynomial.X 0] x (.inv (.add x (q 1))) .done
-- a rule with a denominator: `(√(1/x))² + 1 = 1/x + 1`
abbrev A15 : List DExpr := [.x, .rpow (.inv .x) (1 / 2)]
def r15 : DExpr := p2 (sq (.inv x))
#guard checkA A15 [] [V A15 0] (.add (.log (.abs x)) x) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard !checkA A15 [] [V A15 0] (.mul (q 2) (.log (.abs x))) (.add r15 (q 1)) (.root (ix A15 1) .done)
#guard checkA A15 [] [V A15 0] (.add (.log (.abs x)) x) (sub (p2 (.add (sq (.inv x)) (q 1))) (.mul (q 2) (sq (.inv x))))
  (.root (ix A15 1) .done)
-- `e^{2x} = (e^x)³` and the answer that would follow
#guard !checkA A4 [] [] (.mul (q (1/3)) (.zpow (.exp x) 3)) (.exp (.mul (q 2) x)) (.exps (ix A4 0) [(ix A4 1, 3)] .done)
-- `∫cos 2x = sin x cos x`; `cos 2x = cos x` from a pair of two arguments, and `∫cos 2x = sin x`
abbrev A15c : List DExpr := [.cos (.mul (.rat 2) .x), .sin (.mul (.rat 2) .x), .sin .x, .cos .x, .x]
def co : DExpr := .cos (.mul (q 2) x)
#guard checkA A15c [] [] (.mul (.sin x) (.cos x)) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 2)] .done)
#guard !checkA A15c [] [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 1, ix A15c 3, 1)] .done)
#guard !checkA A15c [] [] (.sin x) co (.angle (ix A15c 0) [(ix A15c 2, ix A15c 3, 1)] .done)
-- `|x|` is not `x`
#guard !checkA [.x, .abs .x] [] [] (.mul (q (1/2)) (p2 x)) (.abs x) (.abs ⟨1, by decide⟩ .done)
-- `(x^{2/3})³ = x²`, not `x`
abbrev A15r : List DExpr := [.x, .rpow .x (2 / 3)]
def r23 : DExpr := .zpow (.rpow x (2 / 3)) 3
#guard checkA A15r [] [] (.mul (q (1/3)) (.zpow x 3)) r23 (.root (ix A15r 1) .done)
#guard !checkA A15r [] [] (.mul (q (1/2)) (p2 x)) r23 (.root (ix A15r 1) .done)
end Risch.Display.Atoms.Test
