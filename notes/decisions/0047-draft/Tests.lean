
/-! ## Appendix B: the tests (appended to the draft) -/

namespace Risch.FF.Tests
open Risch Risch.FF Risch.FF.SP Risch.M2I Risch.S2 Risch.PF

abbrev F1 := FQ 1
def c0 : F1 := FQ.fvar 1 0
def c1 : F1 := FQ.fvar 1 1
def q (r : ℚ) : F1 := (r : F1)

/-! ### Sanity tests of the field (CLAUDE.md, definitions) -/

#guard c0 ≠ c1
#guard c0 * c1 = c1 * c0
#guard (c0 + c1) ^ 2 = c0 ^ 2 + 2 * c0 * c1 + c1 ^ 2
#guard c0 / c1 * (c1 / c0) = 1
#guard (c0 ^ 2 - c1 ^ 2) / (c0 - c1) = c0 + c1
#guard 2 * c0 / (4 * c1) = c0 / (2 * c1)
#guard (-c0) / (-c1) = c0 / c1
#guard c0 / (c0 + c1) + c1 / (c0 + c1) = 1
#guard 1 / (1 / (c0 * c1 + 1)) = c0 * c1 + 1
#guard (c1 * c0 - c0 * c0) / (c1 - c0) = c0
#guard (0 : F1)⁻¹ = 0
#guard q (1/2) + q (1/2) = 1
-- not a rational number
#guard (List.range 7).all fun i => c0 ≠ q (i : ℚ)
-- negative controls: unequal pairs must compare unequal (the spike's six)
#guard (c0 + c1) ^ 2 ≠ c0 ^ 2 + c1 ^ 2
#guard c0 / c1 ≠ c1 / c0
#guard c0 / c1 ≠ -c0 / c1
#guard c0 ≠ c0 + 1 / (c1 * c1)
#guard 2 * c0 / (4 * c1) ≠ c0 / c1
#guard c0 - c0 + c1 ≠ 0

/-! ### The polynomial operations and the zero test -/

def x0 : SP := p 0 [(1, c 1)]
def x1 : SP := p 1 [(1, c 1)]
#guard (add x0 (neg x0)).isZero
#guard !(add x0 x1).isZero
#guard (sub (mul (add x0 x1) (add x0 x1)) (add (add (mul x0 x0) (scale 2 (mul x0 x1))) (mul x1 x1))).isZero
#guard wfB (mul (add x0 x1) (add x0 (neg x1)))

/-! ### The checks on the untrusted simplifier's outputs (rule 9b) -/

def pk (x : SP) : Option (PolyK 1) := FQpair.accept x
-- honest: c0·c1 divided by c1 is c0
#guard match pk (mul x0 x1), pk x1, pk x0 with
  | some a, some g, some qq => FQpair.checkCandidate a g qq
  | _, _, _ => false
-- forged quotient: c0·c1 divided by c1 claimed to be c1
#guard match pk (mul x0 x1), pk x1 with
  | some a, some g => !FQpair.checkCandidate a g g
  | _, _ => false
-- forged quotient: zero
#guard match pk (mul x0 x1), pk x1, pk (c 0) with
  | some a, some g, some z => !FQpair.checkCandidate a g z
  | _, _, _ => false
-- malformed candidates are refused by the checks
#guard (pk (p 0 [(0, c 1), (1, c 1)])).isNone            -- exponents not decreasing
#guard (pk (p 0 [(1, c 1), (2, c 1)])).isNone            -- exponents increasing, leading exponent positive (only the sortedness check)
#guard (pk (p 0 [(1, c 0)])).isNone                      -- a zero coefficient
#guard (pk (p 0 [(0, c 5)])).isNone                      -- leading exponent 0
#guard (pk (p 0 [(1, p 0 [(1, c 1)])])).isNone          -- a coefficient in the same variable
#guard (pk (p 2 [(1, c 1)])).isNone                      -- a variable beyond the bound (`FQ 1`: c₀, c₁)
#guard (pk (p 1 [(2, x0), (1, c 3)])).isSome             -- honest

/-! ### `ConstSpan` (decision 1 (a)): the basis and the coordinates -/

def fr (F : List F1) (a : F1) : List ℚ :=
  (List.range (ConstSpan.width F)).map fun i =>
    if h : i < ConstSpan.width F then ConstSpan.frame F a ⟨i, h⟩ else 0
#guard ConstSpan.width [c0, 2 * c0] = 1
#guard ConstSpan.width [c0, c1] = 2
#guard ConstSpan.width [c0, c1, c0 + c1] = 2
#guard fr [c0, c1] (3 * c0 + c1) = [3, 1]
#guard ConstSpan.width [1 / c0, c1 / c0] = 2
#guard fr [1 / c0, c1 / c0] ((2 + c1) / c0) = [2, 1]
-- the same element by another computation (another representative): the same coordinates
#guard fr [1 / c0, c1 / c0] ((2 * c1 + c1 * c1) / (c0 * c1)) = [2, 1]
-- an element outside the span: zero coordinates (frame_inj needs the span)
#guard fr [c0] c1 = [0]

/-! ### ADR 0044's front end over `FQ 0` (the same answers as over `QT 0`) -/

abbrev E := ExprK (FQ 0)
def cc : E := .cst (FQ.fvar 0 0)
def X : E := .x
def kind {e : E} : ParamResult e → String
  | .ran _ _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"
def run (e : E) : String := kind (integrateP buildS e)
#guard run (.mul X (.log (.mul cc X))) == "integral"
#guard run (.inv (.log (.mul cc X))) == "notElementary"
#guard run (.mul (.log (.add X cc)) (.inv X)) == "notElementary"
#guard run (.inv (.add (.zpow X 2) cc)) == "integral"
#guard run (.exp (.mul cc X)) == "refused: an exp step (S2b)"

end Risch.FF.Tests
