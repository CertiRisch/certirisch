import Risch

/-! # ADR 0016 (signed off 2026-11-10): Appendix B, verbatim below (`Test/SqChecks.lean`)

The tests of ADR 0016's Appendix B (draft v2), unchanged: every exit of `rischSq`, the forgeries,
the degenerate rows and the KEEP guards. -/

/-! # ADR 0016 draft tests (Appendix B): compiled appended to `Draft.lean`

Honest inputs for every exit of `rischSq`, the forgeries (rule 9b) and degenerate rows. Examples:
- `1/(√(1 − x)·√(1 + x))`: one component, `y_S² = 1 − x²` (genus 0, `arcsin`): ADR 0009's
  parametrization `x = 2t/(1 + t²)`, `y_S = (1 − t²)/(1 + t²)`, `t = (1 − y_S)/x`, and v1's own
  certificate for `g = 2/(1 + t²)` (computed by `risch`, as ADR 0009's tests do);
- `(3x² + 1)/(2·(x³ + x))·√x·√(x² + 1)` = `(√(x³ + x))′`: one component on `y_S² = x³ + x`
  (genus 1), the log form with `w = 1`, no logs;
- `1/(√x·√(x² + 1))`: one component `dx/√(x³ + x)`, refuted by stage 2a (`incons [1]`). -/

namespace Risch.Sqrt.TestsQ

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Sqrt

local notation "X" => Lvl.x 0

def kindQ {inp : SqInput} : SqResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def runQ (inp : SqInput) (c : Option SqCert) : String := kindQ (rischSq (fun _ => c) inp)

/-- v1's own certificate (the run's integrator), for a level-0 integrand. -/
def v1cert (g : Lvl 0) : Option CompCert :=
  match risch Tower.base g with
  | .integral ic _ => some (.rat ic.v ic.logs ic.roots)
  | _ => none

def asG0 (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : Option CompCert → Option CompCert
  | some (.rat v logs roots) => some (.g0 Xp Yp coord v logs roots)
  | _ => none

/-! ## 1. `1/(√(1 − x)·√(1 + x))`: genus 0 -/

def P1 : List (Lvl 0) := [1 - X, 1 + X]
def src1 : XYkExpr := .inv (.mul (.y 0) (.y 1))
def comps1 : List (Lvl 0) := [0, 0, 0, 1 / (1 - X ^ 2)]
def inp1 : SqInput := ⟨P1, src1, comps1⟩
def ind1 : IndepCert := ⟨[(0, -1), (0, 1)], [(1 / 2, 1 / 2)]⟩
#guard toMQ P1 src1 == some comps1
#guard checkSrcQ inp1
#guard checkIndep P1 ind1
#guard radProd P1 3 == 1 - X ^ 2
-- the parametrization of y² = 1 − x² and the transformed integrand g = 2/(1 + t²)
def Xp : Lvl 0 := 2 * X / (1 + X ^ 2)
def Yp : Lvl 0 := (1 - X ^ 2) / (1 + X ^ 2)
def cd1 : List (Lvl 0) := [1 / X, -1 / X]
#guard subst Xp (mqGet comps1 3) * Yp * D0 Xp == 2 / (1 + X ^ 2)
def g1 : Option CompCert := asG0 Xp Yp cd1 (v1cert (2 / (1 + X ^ 2)))
#guard g1.isSome
#guard (g1.map fun c => checkComp inp1 3 c) == some true
def cert1 : SqCert := ⟨ind1, [.zero, .zero, .zero, g1.getD .zero], none⟩
#guard runQ inp1 (some cert1) == "integral"

/-! ## 2. `(√(x³ + x))′` written with `√x·√(x² + 1)`: genus 1, the log form -/

def P2 : List (Lvl 0) := [X, X ^ 2 + 1]
def ind2 : IndepCert := ⟨[(0, 1), (1, -X / 2)], [(-X, 1)]⟩
def src2 : XYkExpr := .mul (.mul (.y 0) (.y 1))
  (.mul (.add (.mul (.rat 3) (.pow .x 2)) (.rat 1))
    (.inv (.mul (.rat 2) (.add (.pow .x 3) .x))))
def comps2 : List (Lvl 0) := [0, 0, 0, (3 * X ^ 2 + 1) / (2 * (X ^ 3 + X))]
def inp2 : SqInput := ⟨P2, src2, comps2⟩
#guard checkIndep P2 ind2
#guard checkSrcQ inp2
#guard checkComp inp2 3 (.log 1 [])
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 1 []], none⟩) == "integral"
-- forgeries: the wrong algebraic part; a log form on the wrong component index
#guard !checkComp inp2 3 (.log 2 [])
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 2 []], none⟩) ==
  "refused Risch.Sqrt.SqRefuse.componentRejected"
#guard !checkComp inp2 0 (.log 1 [])
-- genus 1 is not genus 0: a `g0` certificate is rejected on deg R = 3
#guard !checkComp inp2 3 (.g0 Xp Yp cd1 0 [] [])

/-! ## 3. `1/(√x·√(x² + 1))`: `dx/√(x³ + x)`, refuted by stage 2a -/

def src3 : XYkExpr := .inv (.mul (.y 0) (.y 1))
def comps3 : List (Lvl 0) := [0, 0, 0, 1 / (X ^ 3 + X)]
def inp3 : SqInput := ⟨P2, src3, comps3⟩
def ref3 : ℕ × HypCert := (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
#guard checkSrcQ inp3
#guard checkRefute inp3 ref3
#guard runQ inp3 (some ⟨ind2, [.zero, .zero, .zero, .zero], some ref3⟩) == "notElementary"
-- forgeries: a solution witness; a wrong vector; a refutation of the empty index; of index 1
-- (R = x, degree 1)
#guard !checkRefute inp3 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .sol 0⟩)
#guard !checkRefute inp3 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [0]⟩)
#guard !checkRefute inp3 (0, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
#guard !checkRefute inp3 (1, ⟨0, 1, 0, .incons [1]⟩)
-- KEEP: an elementary component (inp2's) is not refuted by a forged vector
#guard !checkRefute inp2 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .incons [1]⟩)
-- a certified run is not overridden by a refutation (integral first)
#guard runQ inp2 (some ⟨ind2, [.zero, .zero, .zero, .log 1 []], some ref3⟩) == "integral"

/-! ## Independence (forgeries) and the source check -/

-- a square radicand, a constant radicand, a common factor, a non-polynomial
#guard !checkIndep [X ^ 2, X + 1] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩
#guard !checkIndep [2, X] ⟨[(1 / 2, 0), (0, 1)], [(1 / 2, 0)]⟩
#guard !checkIndep [X, X ^ 2 + X] ⟨[(0, 1), (1, -X)], [(1, 0)]⟩
#guard !checkIndep [1 / X, X + 1] ⟨[(0, 1), (0, 1)], [(1, 0)]⟩
#guard !checkIndep [] ⟨[], []⟩
#guard runQ inp1 (some ⟨⟨[(0, 1), (0, 1)], [(1 / 2, 1 / 2)]⟩, cert1.comps, none⟩) ==
  "refused Risch.Sqrt.SqRefuse.notIndependent"
-- the stored components not the source: sourceMismatch
#guard !checkSrcQ ⟨P1, src1, [0, 0, 0, 2 / (1 - X ^ 2)]⟩
#guard runQ ⟨P1, src1, [0, 0, 0, 2 / (1 - X ^ 2)]⟩ (some cert1) ==
  "refused Risch.Sqrt.SqRefuse.sourceMismatch"
-- a root index out of range; a short component list
#guard toMQ P1 (.y 2) == none
#guard !checkSrcQ ⟨P1, src1, [0, 0, 0]⟩
-- no certificate
#guard runQ inp1 none == "refused Risch.Sqrt.SqRefuse.noCertificate"

/-! ## The algebra -/

-- y₀² = P₀, y₀·y₁ = y_{0,1}, and the checked inverse; `0` has none
#guard mqMul P2 (mqY P2 0) (mqY P2 0) == mqConst P2 X
#guard mqMul P2 (mqY P2 0) (mqY P2 1) == [0, 0, 0, 1]
#guard (mqInv? P2 [1, 1, 0, 0]).isSome
#guard (mqInv? P2 [1, 1, 0, 0]).map (mqMul P2 [1, 1, 0, 0]) == some (mqConst P2 1)
#guard mqInv? P2 [0, 0, 0, 0] == none
-- a two-component entry: 1/(√x + √(x + 1)) = √(x + 1) − √x
def P4 : List (Lvl 0) := [X, X + 1]
#guard toMQ P4 (.inv (.add (.y 0) (.y 1))) == some [0, -1, 1, 0]
-- the rational component and a zero component
#guard checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 0 ((v1cert X).getD .zero)
#guard checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 1 .zero
#guard !checkComp ⟨P4, .x, [X, 0, 0, 0]⟩ 0 .zero

/-! ## KEEP guards added for surviving mutants -/

-- KEEP (A1): squarefree radicands with honest Bézout pairs that share the factor x; only the
-- pairwise-coprime check rejects them
#guard !checkIndep [X, X ^ 2 + X] ⟨[(0, 1), (-4, 2 * X + 1)], [(1, 0)]⟩
-- KEEP (A8): a wrong parametrization (X = t, Y = 1) whose transformed integrand v1 still
-- integrates; only `checkParam` rejects it
#guard ((asG0 X 1 cd1 (v1cert (1 / (1 - X ^ 2)))).map fun c => checkComp inp1 3 c) == some false
-- KEEP (A11): a solution witness on an elementary component (b = 1 solves 2P·b′ + P′·b = 2c_r);
-- only the `incons` match rejects it as a refutation
#guard !checkRefute inp2 (3, ⟨-9 * X / 2, 1 + 3 * X ^ 2 / 2, 0, .sol 1⟩)
-- KEEP (A14): a rational certificate (of c_∅ = 0) placed at index 3; only `n == 0` rejects it
#guard ((v1cert 0).map fun c => checkComp inp2 3 c) == some false

-- KEEP (M18; review M-2): no component certificates; only `checkAllComps`'s length check rejects
-- them (with it dropped, `zipIdx.all` is true on `[]` and the run answers `integral`)
#guard runQ inp3 (some ⟨ind2, [], some ref3⟩) == "notElementary"
#guard runQ inp1 (some ⟨ind1, [], none⟩) == "refused Risch.Sqrt.SqRefuse.componentRejected"

end Risch.Sqrt.TestsQ
