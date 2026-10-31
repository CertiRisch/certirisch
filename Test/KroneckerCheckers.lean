import Risch.Certificate.Kronecker

/-!
# Tests for the Kronecker checkers (ADR 0005, S18–S22)

Every test is decided by the kernel (`decide +kernel`). Positive controls show the
checkers accept honest certificates; negative controls include **adversarial
forgeries** (CLAUDE.md rule 9b). Each negative test also states the checker's
conjunct list (`checkDerivKParts`, `checkRootKParts`), so it names the conjunct
that rejects it. Every conjunct has at least one forgery that only it stops;
`scripts/mutation_checkers.py` deletes each conjunct in turn and confirms that
such a test then breaks. Forgeries from the P1b reviews: F1–F3, F4′, D1–D3, R1–R3.

Conjunct order. `checkDerivKParts`: `[valid, wellDefined, vden ≠ 0, identity]`.
`checkRootKParts`: `[valid, wellDefined, lc R ≠ 0, length g < length R, B ≠ 0,
e ≠ 0, id₁, id₂, id₃]`.
-/

namespace Risch.Kronecker.Test

open Risch.Kronecker

/-! ## Core: `ident`, `nonzero` -/

example : ident (n := 0) (.mul (.p ([1, 1] : List Int)) (.p ([-1, 1] : List Int)))
    (.p ([-1, 0, 1] : List Int)) = true := by decide +kernel
example : ident (n := 1)
    (.mul (.p ([[0, 1], [1]] : List (List Int))) (.p ([[0, 1], [1]] : List (List Int))))
    (.p ([[0, 0, 1], [0, 2], [1]] : List (List Int))) = true := by decide +kernel
-- `x = 2` is rejected although naive evaluation at `x = 2` agrees: the bound matters.
example : ident (n := 0) (.p ([0, 1] : List Int)) (.p ([2] : List Int)) = false := by
  decide +kernel
example : IPoly.ev 0 [2] ([0, 1] : List Int) = IPoly.ev 0 [2] ([2] : List Int) := by
  decide +kernel
-- `x − N` at the base `N` itself is never equal to 0.
example : ident (n := 0) (.p ([-4, 1] : List Int)) (.int 0) = false := by decide +kernel
example : ident (n := 0) (.p ([-16, 1] : List Int)) (.int 0) = false := by decide +kernel
-- Non-canonical lists and `lift`.
example : ident (n := 2) (.p ([[]] : List (List (List Int)))) (.int 0) = true := by decide +kernel
example : ident (n := 2) (.p ([[]] : List (List (List Int)))) (.p (IPoly.x 2)) = false := by
  decide +kernel
example : ident (n := 1) (.lift (.int 3)) (.p ([[3]] : List (List Int))) = true := by decide +kernel
example : ident (n := 1) (.lift (.p (IPoly.x 0))) (.p (IPoly.x 1)) = true := by decide +kernel
example : ident (n := 1) (.lift (.p (IPoly.x 0))) (.p (IPoly.gen 1 0)) = false := by decide +kernel
example : ident (n := 2) (.lift (.lift (.int 5))) (.int 5) = true := by decide +kernel
-- `nonzero` is exact (review M-1): `x − 2`, `t − 2x`, `t − x⁴` nonzero; zero with
-- trailing zeros and `x·x − x²` are not.
example : nonzero (n := 0) (.p ([-2, 1] : List Int)) = true := by decide +kernel
example : nonzero (n := 1) (.p ([[0, -2], [1]] : List (List Int))) = true := by decide +kernel
example : nonzero (n := 1) (.sub (.p ([[0, 0, 0, 0, 1]] : List (List Int))) (.p (IPoly.gen 1 0))) =
    true := by decide +kernel
example : nonzero (n := 0) (.p ([0, 0, 0] : List Int)) = false := by decide +kernel
example : nonzero (n := 0) (.sub (.mul (.p ([0, 1] : List Int)) (.p ([0, 1] : List Int)))
    (.p ([0, 0, 1] : List Int))) = false := by decide +kernel
-- Power sums: `16z² − 2 → [2, 0]`; `(z−1)(z−2)(z−3) → [3, 6, 14]`; with multiplicity,
-- `2(z−1)²(z+2) → [3, 0, 6]`.
example : powerSums [-2, 0, 16] = [2, 0] := by decide +kernel
example : powerSums [-6, 11, -6, 1] = [3, 6, 14] := by decide +kernel
example : powerSums [4, -6, 0, 2] = [3, 0, 6] := by decide +kernel

/-! ## Integer towers and the scaled derivation (S20) -/

def logXI : ITower 1 := .snoc .base (.log (IPoly.x 0) (IPoly.const 0 1))
def gaussI : ITower 1 := .snoc .base (.exp ([0, 0, 1] : List Int) (IPoly.const 0 1))
def logLogXI : ITower 2 := .snoc logXI (.log (IPoly.gen 1 0) (IPoly.const 1 1))
def logLogLogXI : ITower 3 := .snoc logLogXI (.log (IPoly.gen 2 1) (IPoly.const 2 1))
def expInvXI : ITower 1 := .snoc .base (.exp ([1] : List Int) ([0, 1] : List Int))
def expLogXI : ITower 2 := .snoc logXI (.exp (IPoly.gen 1 0) (IPoly.const 1 1))
def expTOverXI : ITower 2 := .snoc logXI (.exp (IPoly.gen 1 0) (IPoly.x 1))
def logRatI : ITower 2 :=
  .snoc logXI (.log ([[1], [1]] : List (List Int)) ([[-1], [1]] : List (List Int)))

-- `log x`: `σ = x`, `δ t = 1`, `δ(xt) = xt + x`; and `δ t ≠ 0`.
example : ident logXI.scaled.σ (.p (IPoly.x 1)) = true := by decide +kernel
example : ident (logXI.scaled.δ (.p (IPoly.gen 1 0))) (.int 1) = true := by decide +kernel
example : ident (logXI.scaled.δ (.p ([[], [0, 1]] : List (List Int))))
    (.p ([[0, 1], [0, 1]] : List (List Int))) = true := by decide +kernel
example : ident (logXI.scaled.δ (.p (IPoly.gen 1 0))) (.int 0) = false := by decide +kernel
-- Gaussian: `δ θ = 2xθ`; `exp(1/x)`: `σ = x²`, `δ θ = −θ`; `exp(t₁)`: `δ t₂ = t₂`.
example : ident (gaussI.scaled.δ (.p (IPoly.gen 1 0)))
    (.mul (.mul (.int 2) (.p (IPoly.x 1))) (.p (IPoly.gen 1 0))) = true := by decide +kernel
example : ident expInvXI.scaled.σ (.p ([[0, 0, 1]] : List (List Int))) = true := by decide +kernel
example : ident (expInvXI.scaled.δ (.p (IPoly.gen 1 0))) (.sub (.int 0) (.p (IPoly.gen 1 0))) =
    true := by decide +kernel
example : ident (expLogXI.scaled.δ (.p (IPoly.gen 2 1))) (.p (IPoly.gen 2 1)) = true := by
  decide +kernel
-- `log log x`: `δ s = 1`.
example : ident (logLogXI.scaled.δ (.p (IPoly.gen 2 1))) (.int 1) = true := by decide +kernel

/-! Degenerate but valid towers (review 2, L-1): `valid` checks nonzero data, not
regularity. The new generator is a constant (`δ t = 0`), and the checkers accept
true statements about `Lvl n` such as `∫ 0 = t₂ − 2t₁` on `log x, log x²`. -/
def exp0I : ITower 1 := .snoc .base (.exp ([] : List Int) (IPoly.const 0 1))
def log2I : ITower 1 := .snoc .base (.log ([2] : List Int) (IPoly.const 0 1))
def logOneI : ITower 1 := .snoc .base (.log (IPoly.x 0) (IPoly.x 0))
def logXlogX2I : ITower 2 :=
  .snoc logXI (.log ([[0, 0, 1]] : List (List Int)) (IPoly.const 1 1))
example : exp0I.valid = true ∧ log2I.valid = true ∧ logOneI.valid = true ∧
    logXlogX2I.valid = true := by decide +kernel
example : ident (exp0I.scaled.δ (.p (IPoly.gen 1 0))) (.int 0) = true := by decide +kernel
example : ident (log2I.scaled.δ (.p (IPoly.gen 1 0))) (.int 0) = true := by decide +kernel
example : ident (logOneI.scaled.δ (.p (IPoly.gen 1 0))) (.int 0) = true := by decide +kernel
example : checkDerivK logXlogX2I (.int 0) ([[[], [-2]], [[1]]] : List (List (List Int)))
    (IPoly.const 2 1) = true := by decide +kernel
example : checkDerivK expLogXI (.int 0) (IPoly.gen 2 1) (IPoly.x 2) = true := by decide +kernel

/-! ## The integrand language (S21) -/

example : (FExpr.div (.int 1) (.sub .x (.int 2)) : FExpr 0).wellDefined = true := by decide +kernel
example : (FExpr.div (.int 0) (.sub .x .x) : FExpr 0).wellDefined = false := by decide +kernel

/-! ## `checkDerivK`: positive controls -/

def oneOverX : FExpr 1 := .div (.int 1) .x

example : checkDerivK logXI oneOverX (IPoly.gen 1 0) (IPoly.const 1 1) = true := by decide +kernel
example : checkDerivK logXI oneOverX ([[1], [1]] : List (List Int)) (IPoly.const 1 1) = true := by
  decide +kernel
example : checkDerivK gaussI (.mul (.mul (.int 2) .x) (.t 0)) (IPoly.gen 1 0) (IPoly.const 1 1) =
    true := by decide +kernel
example : checkDerivK gaussI (.mul (.add (.mul (.int 2) (.pow .x 2)) (.int 1)) (.t 0))
    ([[], [0, 1]] : List (List Int)) (IPoly.const 1 1) = true := by decide +kernel
example : checkDerivK .base (.div (.int (-1)) (.pow (.sub .x (.int 2)) 2)) (IPoly.const 0 1)
    ([-2, 1] : List Int) = true := by decide +kernel
example : checkDerivK expInvXI (.div (.sub (.int 0) (.t 0)) (.pow .x 2)) (IPoly.gen 1 0)
    (IPoly.const 1 1) = true := by decide +kernel
example : checkDerivK expLogXI (.div (.t 1) .x) (IPoly.gen 2 1) (IPoly.const 2 1) = true := by
  decide +kernel
example : checkDerivK expTOverXI (.div (.mul (.sub (.int 1) (.t 0)) (.t 1)) (.pow .x 2))
    (IPoly.gen 2 1) (IPoly.const 2 1) = true := by decide +kernel
example : checkDerivK logRatI (.div (.int (-2)) (.mul .x (.sub (.pow (.t 0) 2) (.int 1))))
    (IPoly.gen 2 1) (IPoly.const 2 1) = true := by decide +kernel
example : checkDerivK logLogLogXI (.div (.int 1) (.mul .x (.mul (.t 0) (.t 1))))
    (IPoly.gen 3 2) (IPoly.const 3 1) = true := by decide +kernel

/-! ## `checkDerivK`: negative controls, with the conjunct that fires -/

-- identity: `∫ 1/x = 2t`; sign or factor flips on the other towers.
example : checkDerivK logXI oneOverX ([[], [2]] : List (List Int)) (IPoly.const 1 1) = false ∧
    checkDerivKParts logXI oneOverX ([[], [2]] : List (List Int)) (IPoly.const 1 1) =
      [true, true, true, false] := by decide +kernel
example : checkDerivK gaussI (.t 0) (IPoly.gen 1 0) (IPoly.const 1 1) = false ∧
    checkDerivKParts gaussI (.t 0) (IPoly.gen 1 0) (IPoly.const 1 1) = [true, true, true, false] := by
  decide +kernel
example : checkDerivKParts expInvXI (.div (.t 0) (.pow .x 2)) (IPoly.gen 1 0) (IPoly.const 1 1) =
    [true, true, true, false] := by decide +kernel
example : checkDerivKParts expLogXI (.t 1) (IPoly.gen 2 1) (IPoly.const 2 1) =
    [true, true, true, false] := by decide +kernel
example : checkDerivKParts expTOverXI (.div (.mul (.sub (.t 0) (.int 1)) (.t 1)) (.pow .x 2))
    (IPoly.gen 2 1) (IPoly.const 2 1) = [true, true, true, false] := by decide +kernel
example : checkDerivKParts logRatI (.div (.int 2) (.mul .x (.sub (.pow (.t 0) 2) (.int 1))))
    (IPoly.gen 2 1) (IPoly.const 2 1) = [true, true, true, false] := by decide +kernel
example : checkDerivKParts logLogLogXI (.div (.int 1) (.mul .x (.t 1)))
    (IPoly.gen 3 2) (IPoly.const 3 1) = [true, true, true, false] := by decide +kernel
-- D1, vden ≠ 0: `vden = 0`, also with trailing zeros; any `f`, `vnum`.
example : checkDerivK logXI (.int 1) (IPoly.gen 1 0) ([] : List (List Int)) = false ∧
    checkDerivKParts logXI (.int 1) (IPoly.gen 1 0) ([] : List (List Int)) =
      [true, true, false, true] := by decide +kernel
example : checkDerivK logXI (.int 1) (IPoly.gen 1 0) ([[0, 0], [], [0]] : List (List Int)) = false ∧
    checkDerivKParts logXI (.int 1) (IPoly.gen 1 0) ([[0, 0], [], [0]] : List (List Int)) =
      [true, true, false, true] := by decide +kernel
-- D2, wellDefined: `f = 0/(x − x)` (`fd = 0`), `v = t`.
def zeroOverZero : FExpr 1 := .div (.int 0) (.sub .x .x)
example : checkDerivK logXI zeroOverZero (IPoly.gen 1 0) (IPoly.const 1 1) = false ∧
    checkDerivKParts logXI zeroOverZero (IPoly.gen 1 0) (IPoly.const 1 1) =
      [true, false, true, true] := by decide +kernel
-- D3, valid: towers with `σ = 0` (`log(0/1)`, `log(x/0)`, `exp(x/[0,0])`, and nested
-- `log(t/0)` over `log x`); `f = 1`.
def logZeroI : ITower 1 := .snoc .base (.log ([0, 0] : List Int) (IPoly.const 0 1))
def logXover0 : ITower 1 := .snoc .base (.log (IPoly.x 0) ([] : List Int))
def expXover0 : ITower 1 := .snoc .base (.exp (IPoly.x 0) ([0, 0] : List Int))
def logT0 : ITower 2 := .snoc logXI (.log (IPoly.gen 1 0) ([[0], []] : List (List Int)))
example : checkDerivK logZeroI (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) = false ∧
    checkDerivKParts logZeroI (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) =
      [false, true, true, true] := by decide +kernel
example : checkDerivK logXover0 (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) = false ∧
    checkDerivKParts logXover0 (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) =
      [false, true, true, true] := by decide +kernel
example : checkDerivK expXover0 (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) = false ∧
    checkDerivKParts expXover0 (.int 1) (IPoly.gen 1 0) (IPoly.const 1 1) =
      [false, true, true, true] := by decide +kernel
example : checkDerivK logT0 (.int 1) (IPoly.gen 2 1) (IPoly.const 2 1) = false ∧
    checkDerivKParts logT0 (.int 1) (IPoly.gen 2 1) (IPoly.const 2 1) =
      [false, true, true, true] := by decide +kernel

/-! ## `checkRootK`: positive controls -/

/-- `∫ 1/(x(t² − 2))` on `log x`: `R = 16z² − 2`, `S = t − 4z`. -/
def fRoot : FExpr 1 := .div (.int 1) (.mul .x (.sub (.pow (.t 0) 2) (.int 2)))
def fRoot2 : FExpr 1 := .div (.int 2) (.mul .x (.sub (.pow (.t 0) 2) (.int 2)))
def fRoot5 : FExpr 1 := .div (.int 5) (.mul .x (.sub (.pow (.t 0) 2) (.int 2)))
def fRoot32 : FExpr 1 := .div (.int 3) (.mul (.int 2) (.mul .x (.sub (.pow (.t 0) 2) (.int 2))))
def r2 : RootSumK 1 where
  R := [-2, 0, 16]
  S := [([[], [1]] : List (List Int)), ([[-4]] : List (List Int))]
  A := [([[], [1]] : List (List Int)), ([[4]] : List (List Int))]
  Q := [([[-1]] : List (List Int))]
  g := [([[2]] : List (List Int)), ([[], [4]] : List (List Int))]
  H := [([[1]] : List (List Int))]
  B := ([[-2], [], [1]] : List (List Int))
  e := 4
example : checkRootKParts logXI fRoot r2 = [true, true, true, true, true, true, true, true, true] := by
  decide +kernel
-- Trailing zeros in `S, A, Q, H, B` are accepted; negative `e` with matching `g, H` too.
example : checkRootK logXI fRoot { r2 with
    S := r2.S ++ ([IPoly.zero 1, ([[0]] : List (List Int))] : List (IPoly 1)),
    A := r2.A ++ ([([[0, 0]] : List (List Int))] : List (IPoly 1)),
    Q := r2.Q ++ ([([] : List (List Int))] : List (IPoly 1)),
    H := r2.H ++ ([([[0]] : List (List Int))] : List (IPoly 1)),
    B := ([[-2, 0], [], [1, 0], []] : List (List Int)) } = true := by decide +kernel
example : checkRootK logXI fRoot { r2 with
    e := -4,
    g := [([[-2]] : List (List Int)), ([[], [-4]] : List (List Int))],
    H := [([[-1]] : List (List Int))] } = true := by decide +kernel
-- A constant `R` (empty root sum) with `f = 0`.
example : checkRootK logXI (.int 0) { r2 with
    R := [7], S := [IPoly.const 1 1],
    A := [IPoly.const 1 7], Q := [], B := IPoly.const 1 7, g := [], H := [] } = true := by
  decide +kernel
-- Level 0 (review 2, L-4): `∫ 1/(x² − 2)`, `R = 8z² − 1`, `S = x − 4z`.
def rL0 : RootSumK 0 where
  R := [-1, 0, 8]
  S := [([0, 1] : List Int), ([-4] : List Int)]
  A := [([0, 1] : List Int), ([4] : List Int)]
  Q := [([-2] : List Int)]
  g := [([1] : List Int), ([0, 2] : List Int)]
  H := [([1] : List Int)]
  B := ([-2, 0, 1] : List Int)
  e := 2
def fL0 : FExpr 0 := .div (.int 1) (.sub (.pow .x 2) (.int 2))
example : checkRootKParts .base fL0 rL0 = [true, true, true, true, true, true, true, true, true] := by
  decide +kernel
-- Level 2 on `log log x` (review 2, L-4): `∫ 1/(x t (s² − 2))`, `S = s − 4z`.
def rL2 : RootSumK 2 where
  R := [-2, 0, 16]
  S := [IPoly.gen 2 1, IPoly.const 2 (-4)]
  A := [IPoly.gen 2 1, IPoly.const 2 4]
  Q := [IPoly.const 2 (-1)]
  g := [IPoly.const 2 2, ([[], [[4]]] : List (List (List Int)))]
  H := [IPoly.const 2 1]
  B := ([[[-2]], [], [[1]]] : List (List (List Int)))
  e := 4
def fL2 : FExpr 2 := .div (.int 1) (.mul .x (.mul (.t 0) (.sub (.pow (.t 1) 2) (.int 2))))
example : checkRootKParts logLogXI fL2 rL2 =
    [true, true, true, true, true, true, true, true, true] := by decide +kernel

/-! ## `checkRootK`: negative controls, with the conjunct that fires -/

-- R1, valid: tower `log(0/1)` (`σ = 0`); honest `S, A, B, Q`, `g = H = 0`, `f = 5/…`.
example : checkRootK logZeroI fRoot5 { r2 with g := [], H := [] } = false ∧
    checkRootKParts logZeroI fRoot5 { r2 with g := [], H := [] } =
      [false, true, true, true, true, true, true, true, true] := by decide +kernel
-- R2, wellDefined: `f = 0/(x − x)` with the honest `r2`.
example : checkRootK logXI zeroOverZero r2 = false ∧
    checkRootKParts logXI zeroOverZero r2 =
      [true, false, true, true, true, true, true, true, true] := by decide +kernel
-- F4′, lc R ≠ 0: `R` with a trailing zero; the integrand matches the garbage power
-- sums (`powerSums [-2, 0, 16, 0] = [3, 0, 0]`), so only `lc R ≠ 0` rejects it.
example : powerSums [-2, 0, 16, 0] = [3, 0, 0] := by decide +kernel
example : checkRootK logXI fRoot32 { r2 with R := [-2, 0, 16, 0] } = false ∧
    checkRootKParts logXI fRoot32 { r2 with R := [-2, 0, 16, 0] } =
      [true, true, false, true, true, true, true, true, true] := by decide +kernel
-- F1, length g < length R: junk moved into `z`-degree ≥ deg R (`g' = g − R`,
-- `H' = H + 1`), at levels 1, 0 and 2.
def F1 : RootSumK 1 := { r2 with
    g := [([[4]] : List (List Int)), ([[], [4]] : List (List Int)), ([[-16]] : List (List Int))],
    H := [([[2]] : List (List Int))] }
example : checkRootK logXI fRoot2 F1 = false ∧
    checkRootKParts logXI fRoot2 F1 = [true, true, true, false, true, true, true, true, true] := by
  decide +kernel
example : checkRootKParts .base (.div (.int 2) (.sub (.pow .x 2) (.int 2)))
    { rL0 with g := [([2] : List Int), ([0, 2] : List Int), ([-8] : List Int)], H := [([2] : List Int)] } =
    [true, true, true, false, true, true, true, true, true] := by decide +kernel
example : checkRootKParts logLogXI (.div (.int 2) (.mul .x (.mul (.t 0) (.sub (.pow (.t 1) 2) (.int 2)))))
    { rL2 with
      g := [IPoly.const 2 4, ([[], [[4]]] : List (List (List Int))), IPoly.const 2 (-16)],
      H := [IPoly.const 2 2] } =
    [true, true, true, false, true, true, true, true, true] := by decide +kernel
-- F2 and R3, B ≠ 0: `B = A = Q = g = H = 0` would certify any integrand (here `f = 1`);
-- also with `B` zero with trailing zeros.
def F2 : RootSumK 1 := { r2 with
    S := [([[1]] : List (List Int))], A := [], Q := [], g := [], H := [],
    B := ([] : List (List Int)), e := 1 }
example : checkRootK logXI (.int 1) F2 = false ∧
    checkRootKParts logXI (.int 1) F2 = [true, true, true, true, false, true, true, true, true] := by
  decide +kernel
example : checkRootK logXI (.int 1) { F2 with B := ([[0, 0], [], [0]] : List (List Int)) } = false ∧
    checkRootKParts logXI (.int 1) { F2 with B := ([[0, 0], [], [0]] : List (List Int)) } =
      [true, true, true, true, false, true, true, true, true] := by decide +kernel
-- F3, e ≠ 0: `e = 0`, `g = H = 0` would certify `5/(x(t² − 2))`.
example : checkRootK logXI fRoot5 { r2 with g := [], H := [], e := 0 } = false ∧
    checkRootKParts logXI fRoot5 { r2 with g := [], H := [], e := 0 } =
      [true, true, true, true, true, false, true, true, true] := by decide +kernel
-- id₁: perturbed `Q`.
example : checkRootK logXI fRoot { r2 with Q := [([[-2]] : List (List Int))] } = false ∧
    checkRootKParts logXI fRoot { r2 with Q := [([[-2]] : List (List Int))] } =
      [true, true, true, true, true, true, false, true, true] := by decide +kernel
-- id₂: perturbed `H`.
example : checkRootK logXI fRoot { r2 with H := [([[2]] : List (List Int))] } = false ∧
    checkRootKParts logXI fRoot { r2 with H := [([[2]] : List (List Int))] } =
      [true, true, true, true, true, true, true, false, true] := by decide +kernel
-- id₃: the wrong integrand with the honest certificate, at levels 1, 0, 2.
example : checkRootK logXI fRoot2 r2 = false ∧
    checkRootKParts logXI fRoot2 r2 = [true, true, true, true, true, true, true, true, false] := by
  decide +kernel
example : checkRootK .base (.div (.int 2) (.sub (.pow .x 2) (.int 2))) rL0 = false := by
  decide +kernel
example : checkRootK logLogXI (.div (.int 1) (.mul .x (.sub (.pow (.t 1) 2) (.int 2)))) rL2 = false := by
  decide +kernel
-- Perturbed `B` (fails id₁ and id₃), perturbed `g`, negative `e` alone.
example : checkRootK logXI fRoot { r2 with B := ([[-3], [], [1]] : List (List Int)) } = false := by
  decide +kernel
example : checkRootK logXI fRoot
    { r2 with g := [([[3]] : List (List Int)), ([[], [4]] : List (List Int))] } = false := by
  decide +kernel
example : checkRootK logXI fRoot { r2 with e := -4 } = false := by decide +kernel
-- Honest but non-canonical `g` (trailing zero): rejected by the length check (sound,
-- incomplete; producers strip `g`).
example : checkRootKParts logXI fRoot { r2 with g := r2.g ++ [IPoly.zero 1] } =
    [true, true, true, false, true, true, true, true, true] := by decide +kernel

end Risch.Kronecker.Test
