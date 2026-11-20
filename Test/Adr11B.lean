import Risch.NLM.EvenPart
import Risch.Super.EvenPart

/-! # ADR 0011 amendment B (draft): tests

G0X's and Super's `integral` answers carry a complete certificate (`fullCert`) whose rational
part (G0X's remainder `w`, Super's `y⁰` component `a₀`) is integrated by amendment A's `baseInt`.
Here:
- G0X: the motivating corpus entry `R_exp_1295` (`w = 3/x`: the certificate gains `3·log x`), the
  honest controls `x + R_exp_1226` (`w = x`: `x²/2`) and NLMChecks' C4 (`w = 1/x`: `log x`), the
  `w = 0` control `R_exp_1226` (the empty certificate), and no complete certificate on
  `notElementary` or refused answers; verdicts unchanged;
- Super: Rubi 1.3.2:1691 (`a₀ = 0`, the empty certificate; the odd coefficients are the signed-off
  ones), `x + Rubi 1691` (`a₀ = x`: `x²/2`), `1/x + Rubi 1691` (`log x`), and no complete
  certificate on `notElementary` (Rubi 1.1.2.2:1181) or refused answers;
- constructed controls `D(√u) + u′/u` (`c₀ = −2`) and `D(y/x) + x` (`h₁ = 1/x`);
- proved tests: S-G0 on a concrete `Dη`, and X-S9's contrapositive (the amended X9 rejects any
  certificate whose identity is not `F`, review H-1's F1′ in the amended form).

Inputs are copied from `Test/NLMChecks.lean` (the corpus text) and `Test/SupPath.lean` (the
computed certificates).
-/

namespace Risch.NLM.Adr11BTests

open Risch Risch.Build Risch.G0 Risch.NLM Risch.Hyp.EvenPart Risch.Super
open scoped Differential

local notation "X" => Lvl.x 0

/-! ## G0X -/

abbrev E := Risch.Build.Expr
def q (r : ℚ) : E := .rat r
def ex : E := .exp .x
def rt (c : ℚ) (A : E) : E := .exp (.mul (.rat c) (.log A))
def u : E := .add .x ex                 -- x + eˣ
def up : E := .add (q 1) ex             -- u′ = 1 + eˣ
def sqr (A : E) : E := rt (1/2) A
def isqr (A : E) : E := .zpow (sqr A) (-1)

/-- R-exp-1226 (`NLMChecks`): `w = 0`. -/
def R_exp_1226 : E := (.mul (.add (.exp .x) (.rat (1/1 : ℚ))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))
/-- R-exp-1295 (`NLMChecks`): the motivating entry, `w = 3/x`. -/
def R_exp_1295 : E := (.mul (.add (.add (.mul (.rat (5/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))))) (.mul (.add (.mul (.rat (2/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) .x)) (.exp .x))) (.zpow (.mul .x (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x)))))) (-1)))
/-- R-exp-1246 (`NLMChecks`): `notElementary`. -/
def R_exp_1246 : E := (.mul (.mul .x (.add (.exp .x) (.rat (1/1 : ℚ)))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))
/-- NLMChecks' honest control C4: `D(x²√u) + 1/x`, so `w = 1/x`. -/
def C4 : E := .add (.add (.mul (.mul (.zpow .x 2) up) (.mul (q (1/2)) (isqr u)))
    (.mul (.mul (q 2) .x) (sqr u))) (.inv .x)

def v (e : E) : String := (runG0X e).verdict
/-- A complete certificate's `w` and its base certificate's shape (`v`, #logs, #root sums). -/
def sh (e : E) : Option (Lvl 0 × Lvl 0 × ℕ × ℕ) :=
  (runG0X e).fullCert.map fun f => (f.w, f.base.v, f.base.logs.length, f.base.roots.length)
/-- The base certificate's logs, with whether the argument is `x`. -/
def lg (e : E) : Option (List (ℚ × Bool)) :=
  (runG0X e).fullCert.map fun f => f.base.logs.map fun p => (p.1, decide (p.2 = X))
/-- The complete certificate's chain part is the answer's (`v`, `c₀` unchanged). -/
def chainPart (e : E) : Bool :=
  match runG0X e, (runG0X e).fullCert with
  | .integral _ _ v c₀ w, some f => f.v == v && f.c₀ == c₀ && f.w == w
  | _, _ => false

-- R_exp_1295 (`w = 3/x`): `∫w = 3·log x`.
#guard v R_exp_1295 == "integral"
#guard sh R_exp_1295 == some (3 * X⁻¹, 0, 1, 0)
#guard lg R_exp_1295 == some [(3, true)]
#guard chainPart R_exp_1295
#guard ((runG0X R_exp_1295).fullCert.map fun f => checkTowerIntegral Tower.base f.w f.base) == some true
-- C4 (`w = 1/x`): `log x`.
#guard v C4 == "integral"
#guard sh C4 == some (X⁻¹, 0, 1, 0)
#guard lg C4 == some [(1, true)]
#guard chainPart C4
-- `x + R_exp_1226` (`w = x`): `x²/2`.
#guard v (.add .x R_exp_1226) == "integral"
#guard sh (.add .x R_exp_1226) == some (X, X ^ 2 / 2, 0, 0)
#guard chainPart (.add .x R_exp_1226)
-- `w = 0` (degenerate): the empty certificate.
#guard v R_exp_1226 == "integral"
#guard sh R_exp_1226 == some (0, 0, 0, 0)
#guard chainPart R_exp_1226
-- `D(√u) + u′/u` (constructed; `c₀ = −2`, the log term `log u = −2·log t`): the complete
-- certificate keeps the answer's `c₀` (no corpus `integral` has `c₀ ≠ 0`; mutation G5).
def cLog : E := .add (.mul up (.mul (q (1/2)) (isqr u))) (.mul up (.inv u))
#guard v cLog == "integral"
#guard chainPart cLog
#guard ((runG0X cLog).fullCert.map (·.c₀)) == some (-2)
-- No complete certificate off `integral`.
#guard v R_exp_1246 == "notElementary"
#guard sh R_exp_1246 == none
#guard (v .x).startsWith "refused"
#guard sh .x == none

/-! ## Super -/

def inpOf (n : ℕ) (T : Lvl 0) (s : XYExpr) : SupInput := ⟨n, T, s, ((toS n T s).getD [])⟩
def kind {inp : SupInput} : SupResult inp → String
  | .integral .. => "integral"
  | .notElementary _ k _ => s!"notElementary {k}"
  | .refused _ => "refused"

-- Rubi 1.3.2:1691  (3 + x)/(x**2 + 6*x)**(1/3) (`Test/SupPath.lean`).
def T1691 : Lvl 0 := (1 : Lvl 0) * X ^ 2 + (6 : Lvl 0) * X ^ 1
def s1691 : XYExpr := (.mul (.mul (.add (.rat (3 : ℚ)) (.pow .x 1)) (.inv (.add (.mul (.rat (6 : ℚ)) (.pow .x 1)) (.pow .x 2)))) (.pow .y 2))
def c1691 : SupCert := ⟨((-1/9 : Lvl 0)), ((1/18 : Lvl 0) * X ^ 1 + (1/6 : Lvl 0)), [⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol ((3/4 : Lvl 0))⟩]⟩
def run1691 (s : XYExpr) := rischSup (fun _ => some c1691) (inpOf 3 T1691 s)
def ssh (s : XYExpr) : Option (Lvl 0 × ℕ × ℕ × List (ℕ × Lvl 0)) :=
  (run1691 s).fullCert.map fun f => (f.base.v, f.base.logs.length, f.base.roots.length, f.coeffs)

#guard kind (run1691 s1691) == "integral"
#guard ssh s1691 == some (0, 0, 0, [(1, 0), (2, 3/4)])
#guard kind (run1691 (.add s1691 (.pow .x 1))) == "integral"
#guard (inpOf 3 T1691 (.add s1691 (.pow .x 1))).a.getD 0 0 == X
#guard ssh (.add s1691 (.pow .x 1)) == some (X ^ 2 / 2, 0, 0, [(1, 0), (2, 3/4)])
#guard kind (run1691 (.add s1691 (.inv (.pow .x 1)))) == "integral"
#guard ssh (.add s1691 (.inv (.pow .x 1))) == some (0, 1, 0, [(1, 0), (2, 3/4)])
-- `D(y/x) + x` on `y³ = x² + 1` (constructed; certificate from `scripts/sup_frontend.py`): a
-- Hermite part `h₁ = 1/x` (no corpus `integral` has `h_k ≠ 0`; mutation S2) and `a₀ = x`.
def TN3 : Lvl 0 := (1 : Lvl 0) * X ^ 2 + (1 : Lvl 0)
def sH : XYExpr := (.add ((.pow .x 1)) (.mul (.mul (.add (.rat (-1 : ℚ)) (.mul (.rat (-1/3 : ℚ)) (.pow .x 2))) (.inv (.add (.pow .x 2) (.pow .x 4)))) (.y)))
def cH : SupCert := ⟨((1 : Lvl 0)), ((-1/2 : Lvl 0) * X ^ 1), [⟨(((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1)), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩]⟩
def runH := rischSup (fun _ => some cH) (inpOf 3 TN3 sH)
#guard kind runH == "integral"
#guard (runH.fullCert.map fun f => (f.base.v, f.base.logs.length, f.base.roots.length, f.coeffs)) ==
    some (X ^ 2 / 2, 0, 0, [(1, X⁻¹), (2, 0)])
-- refused (no certificate): none.
#guard kind (rischSup (fun _ => none) (inpOf 3 T1691 s1691)) == "refused"
#guard (rischSup (fun _ => none) (inpOf 3 T1691 s1691)).fullCert.isNone

-- Rubi 1.1.2.2:1182  1/(3*x**2 + 2)**(1/4): notElementary 3 (`Test/SupPath.lean`); none.
def T1182 : Lvl 0 := (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)
def s1182 : XYExpr := (.mul (.mul (.rat (1/3 : ℚ)) (.inv (.add (.rat (2/3 : ℚ)) (.pow .x 2)))) (.pow .y 3))
def c1182 : SupCert := ⟨((1/2 : Lvl 0)), ((-1/4 : Lvl 0) * X ^ 1), [⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .incons [(1 : ℚ)]⟩]⟩
def run1182 := rischSup (fun _ => some c1182) (inpOf 4 T1182 s1182)
#guard kind run1182 == "notElementary 3"
#guard run1182.fullCert.isNone

/-! ## Proved tests -/

section Proved

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **F1′, amended** (review H-1's control, for X9 as amended): with `C` constant, an `integral`
whose identity is not `F` fails the amended meaning. -/
theorem holds_rejects_wrong_identity (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : E}
    (S : ExpLog L) (X' : L) (P : G0XProblem) (h : toG0X e = some P) (v' : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0)
    (hne : Dη (alphaOf P) (betaOf P) P.n v' + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w ≠ P.F) :
    ¬ (G0XResult.integral P h v' c₀ w).Holds C S X' :=
  fun H => hne (integral_holds_reads hconst S X' P h v' c₀ w H)

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- S-G0 on a concrete derivation (`α = 1`, `β = 1`, `n = 2`): the identity hom of `ℚ(x)(t)`
with `Dη` as derivation is not available as an instance, so S-G0 is checked through any `ρ`
respecting `Dη`; with `Dη` itself, `Dη (up x) = 1`. -/
example : Dη 1 1 2 (Lvl.up X) = 1 := by
  rw [show Dη 1 1 2 (Lvl.up X) = Lvl.up (Tower.base.D X) from Frac.derivation_C _ _,
    Tower.D_base_x, map_one]

end Proved

end Risch.NLM.Adr11BTests
