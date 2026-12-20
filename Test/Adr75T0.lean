import Tool.Run
import Risch.Trig.T0

/-!
# ADR 0075 T0: sanity tests (`#guard`s on D-T0, D-IS) and non-vacuity (T0-N)

Each identity below is exact in `ℚ(i)(u)`, so its inverse is out of scope; each perturbed twin is in scope.
-/

namespace Risch.Trig.T0.Tests
open Risch Risch.Build Risch.Trig Risch.Route Risch.Trig.T0 Risch.Trig.T0.T0Expr

def sq (a : T0Expr) : T0Expr := .mul a a
def sub (a b : T0Expr) : T0Expr := .add a (.neg b)
def inS (te : T0Expr) : Bool := decide (InScopeT0 te)
def verdict (te : T0Expr) : Option Bool :=
  (routeTrig3 Risch.Tool.routedProducers.1 Risch.Tool.routedProducers.2 te.toK).verdict

/-- `sin² x + cos² x − 1 ≡ 0`. -/
def pyth : T0Expr := sub (.add (sq (.sin 1)) (sq (.cos 1))) (.rat 1)

-- the six functions' encodings (each `≡ 0`, so dividing by it is out of scope)
#guard !inS (.inv pyth)
#guard !inS (.inv (sub (.mul (.tan 1) (.cos 1)) (.sin 1)))
#guard !inS (.inv (sub (.mul (.cot 1) (.sin 1)) (.cos 1)))
#guard !inS (.inv (sub (.mul (.sec 1) (.cos 1)) (.rat 1)))
#guard !inS (.inv (sub (.mul (.csc 1) (.sin 1)) (.rat 1)))
#guard !inS (.zpow pyth (-1))
-- honest twins: nonzero denominators stay in scope
#guard inS (.inv (sub (.add (sq (.sin 1)) (sq (.cos 1))) (.rat 2)))
#guard inS (.inv (sub (.mul (.tan 1) (.cos 1)) (.cos 1)))
#guard inS (.inv (sub (.sin 1) (.cos 1)))
#guard inS (.mul (.sin 1) (.zpow pyth 0))
#guard inS (.mul (.sin 1) (.zpow pyth 2))
-- the exact zero test needs the gcd `q = 1` for multiples {2, 3}: sin²3x + cos²3x − sin²2x − cos²2x ≡ 0
#guard !inS (.inv (sub (.add (sq (.sin 3)) (sq (.cos 3))) (.add (sq (.sin 2)) (sq (.cos 2)))))
#guard !inS (.inv (sub (.add (sq (.sin (1/2))) (sq (.cos (1/2)))) (.add (sq (.sin (1/3))) (sq (.cos (1/3))))))
#guard inS (.inv (sub (.sin 3) (.sin 2)))
-- the other clauses
#guard !inS (.rat 3)
#guard !inS (.sin 0)
#guard !inS (.mul (.sin 1) (.tan 0))
#guard inS (.tan 1) && inS (.cot (1/2)) && inS (.sec 3) && inS (.csc (-2))

/-! ## T0-N: concrete members, answered `integral` -/

#guard verdict (.sin 1) = some true
#guard verdict (.tan 1) = some true
#guard verdict (.mul (.sin 2) (.cos 3)) = some true
#guard verdict (.inv (.add (.rat 2) (.cos 1))) = some true
#guard verdict (.mul (.sec (1/2)) (.csc (1/3))) = some true

end Risch.Trig.T0.Tests

/-! ## T0-Z needs `hr` (the lead, 2026-12-20): negative control -/

namespace Risch.Trig.T0.Tests
open Risch Risch.Build Risch.M2I Risch.Trig Risch.Trig.T0 Risch.Trig.T0.T0Expr

/-- `sin x · (sin 0x)⁻¹`: a multiple `0`. -/
def teZ : T0Expr := .mul (.sin 1) (.inv (.sin 0))

#guard chooseQ (trigRs teZ.toK) = some 1
#guard teZ.invArgs = [.sin 0]
#guard (nf 1 (.cst 1) (T0Expr.sin 0).toK).isNone
#guard !inS teZ

/-- `sin(0·x)` is `0` in every structure: so T0-Z's second half, without `hr`, would claim `0 ≠ 0` (its normal
form is `none`, not `[]`). -/
theorem sin0_eval {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L) :
    (T0Expr.sin 0).toK.eval σ S X = 0 := by
  simp [T0Expr.toK, T0Expr.sinK, T0Expr.argK, ExprK.eval]

/-- And `hr` fails on it. -/
theorem teZ_not_hr : ¬ ∀ r ∈ teZ.rs, r ≠ 0 := fun h => h 0 (by simp [teZ, T0Expr.rs]) rfl

end Risch.Trig.T0.Tests

#print axioms Risch.Trig.T0.invArg_zero_exact
#print axioms Risch.Trig.T0.routeTrig3_complete_T0
#print axioms Risch.Trig.T0.toTrig_T0
