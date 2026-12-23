

import Risch.Display.Tower

/-! ADR 0076 Q3b tests: honest displays accepted, wrong ones refused, each refusal reason reached; the permanent
`checkT`/`checkQ` agreement sample (condition 2: where both checkers apply they agree; a disagreement is a bug in one);
non-vacuity (Q3b-S's hypotheses hold for eˣ·sin x on all of ℝ). -/

set_option autoImplicit false

namespace Q3bTests
open Risch Risch.Printed Risch.M2I Risch.Analytic.QI Risch.Display

/-- The tool's producer (untrusted): the builder's certificate for each order, the first that checks. -/
def wOf (d : DForm) (fD : DExpr) : CheckQW :=
  let one (b : Bool) : CheckQW := match lowerQ ιI (diffQ d fD b) with
    | some k => match buildK k with | .rep rc => ⟨b, rc, 0⟩ | _ => ⟨b, ⟨[]⟩, 0⟩
    | none => ⟨b, ⟨[]⟩, 0⟩
  if checkQ d fD (one true) then one true else one false
def chk (m fD : DExpr) : Bool := checkQ ⟨m, []⟩ fD (wOf ⟨m, []⟩ fD)

def X : DExpr := .x
def ex : DExpr := .exp .x
-- eˣ·sin x: −½(cos x − sin x)·eˣ (two generators: checkT cannot)
def dExs : DExpr := .mul (.mul (.rat (-1/2)) (.add (.cos X) (.neg (.sin X)))) ex
#guard chk dExs (.mul ex (.sin X))
-- x·sin x: −x·cos x + sin x (x outside trig: checkT cannot)
#guard chk (.add (.neg (.mul X (.cos X))) (.sin X)) (.mul X (.sin X))
-- sin(eˣ)·eˣ: −cos(eˣ) (DispCheck could not follow it)
#guard chk (.neg (.cos ex)) (.mul (.sin ex) ex)
-- the classic, also through checkQ: 1/(5 + 3cos x) = x/4 − ½·arctan(sin x/(3 + cos x))
#guard chk (.add (.mul (.rat (1/4)) X) (.mul (.rat (-1/2)) (.arctan (.mul (.sin X) (.inv (.add (.rat 3) (.cos X)))))))
  (.inv (.add (.rat 5) (.mul (.rat 3) (.cos X))))
-- log terms: eˣ/(1 + e^{2x}) = (arctan eˣ)′
#guard chk (.arctan ex) (.mul ex (.inv (.add (.rat 1) (.exp (.mul (.rat 2) X)))))

/-! ## Negative controls (each near an honest one) -/
-- a sign flipped
#guard !chk (.mul (.mul (.rat (1/2)) (.add (.cos X) (.neg (.sin X)))) ex) (.mul ex (.sin X))
-- the linear term dropped (the principal-argument form)
#guard !chk (.mul (.rat (-1/2)) (.arctan (.mul (.sin X) (.inv (.add (.rat 3) (.cos X))))))
  (.inv (.add (.rat 5) (.mul (.rat 3) (.cos X))))
-- an honest display with a forged witness (the empty certificate): refused, not accepted
#guard !checkQ ⟨dExs, []⟩ (.mul ex (.sin X)) ⟨true, ⟨[]⟩, 0⟩
#guard !checkQ ⟨dExs, []⟩ (.mul ex (.sin X)) ⟨false, ⟨[]⟩, 0⟩
-- an honest display that is not admissible (cos(log x): log x has no value at 0): refused (option (a))
#guard !chk (.mul (.mul (.rat (1/2)) X) (.add (.cos (.log X)) (.sin (.log X)))) (.cos (.log X))
-- outside the fragment (π): refused
#guard !chk (.mul .pi X) .pi
-- honest control for the admissibility refusal: x·cos(x + 1) is admissible and accepted (cos x·… shifted)
#guard chk (.add (.mul X (.sin (.add X (.rat 1)))) (.cos (.add X (.rat 1)))) (.mul X (.cos (.add X (.rat 1))))

-- the order witness: honest displays whose difference builds in one order only (see q3m: both orders occur)
def uM : DExpr := .exp (.mul (.rat (-2)) X)
def dTan : DExpr := .mul (.rat (1/4)) (.log (.add (.rat 1) (.cos (.mul (.rat 2) uM))))
def fTan : DExpr := .mul uM (.tan uM)
#guard chk dTan fTan
def dLog : DExpr := .add (.mul (.rat (-2)) (.sin X)) (.mul (.log (.add (.rat (1/2)) (.mul (.rat (-1/2)) (.cos (.mul (.rat 2) X))))) (.sin X))
-- the integrand exactly as the tool's parser writes it (½ as 1·2⁻¹)
def fLog : DExpr := .mul (.log (.add (.mul (.rat 1) (.inv (.rat 2))) (.neg (.mul (.cos (.mul (.rat 2) X)) (.inv (.rat 2))))))
  (.cos X)
#guard chk dLog fLog
-- … and its difference builds with the display first only (S1's one such display; q3m)
def wB (d : DForm) (fD : DExpr) (b : Bool) : CheckQW := match lowerQ ιI (diffQ d fD b) with
  | some k => match buildK k with | .rep rc => ⟨b, rc, 0⟩ | _ => ⟨b, ⟨[]⟩, 0⟩
  | none => ⟨b, ⟨[]⟩, 0⟩
#guard !checkQ ⟨dLog, []⟩ fLog (wB ⟨dLog, []⟩ fLog true) && checkQ ⟨dLog, []⟩ fLog (wB ⟨dLog, []⟩ fLog false)

/-! ## Agreement with `checkT` where both apply (condition 2; the harness count is in ADR 0076 §11) -/
def agree (m fD : DExpr) : Bool := Risch.Display.checkT ⟨m, []⟩ fD == chk m fD
def sx : DExpr := .sin X
def cx : DExpr := .cos X
-- honest: the classic, sin²x, sin x·cos x, tan²(3x) (polynomial part kept apart), sec x·tan x
#guard agree (.add (.mul (.rat (1/4)) X) (.mul (.rat (-1/2)) (.arctan (.mul sx (.inv (.add (.rat 3) cx))))))
  (.inv (.add (.rat 5) (.mul (.rat 3) cx)))
#guard agree (.add (.mul (.rat (1/2)) X) (.mul (.rat (-1/4)) (.sin (.mul (.rat 2) X)))) (.mul sx sx)
#guard agree (.mul (.rat (1/2)) (.mul sx sx)) (.mul sx cx)
#guard agree (.add (.neg X) (.mul (.rat (1/3)) (.tan (.mul (.rat 3) X)))) (.mul (.tan (.mul (.rat 3) X)) (.tan (.mul (.rat 3) X)))
#guard agree (.sec X) (.mul (.sec X) (.tan X))
-- … and each is accepted by both (the agreement is not two refusals)
#guard Risch.Display.checkT ⟨.sec X, []⟩ (.mul (.sec X) (.tan X)) && chk (.sec X) (.mul (.sec X) (.tan X))
#guard Risch.Display.checkT ⟨.mul (.rat (1/2)) (.mul sx sx), []⟩ (.mul sx cx) && chk (.mul (.rat (1/2)) (.mul sx sx)) (.mul sx cx)
-- wrong: both refuse (a coefficient, a sign, a dropped term)
#guard agree (.mul (.rat (1/3)) (.mul sx sx)) (.mul sx cx)
#guard agree (.neg (.sec X)) (.mul (.sec X) (.tan X))
#guard agree (.mul (.rat (1/3)) (.tan (.mul (.rat 3) X))) (.mul (.tan (.mul (.rat 3) X)) (.tan (.mul (.rat 3) X)))
#guard !chk (.mul (.rat (1/3)) (.mul sx sx)) (.mul sx cx)

/-! ## Non-vacuity: Q3b-S's hypotheses all hold for eˣ·sin x on ℝ -/
#guard chk dExs (.mul ex (.sin X))
theorem wOf_c : (wOf ⟨dExs, []⟩ (.mul ex (.sin X))).c = 0 := by native_decide
theorem wOf_adm : AdmQ (diffQ ⟨dExs, []⟩ (.mul ex (.sin X)) (wOf ⟨dExs, []⟩ (.mul ex (.sin X))).intFirst) = true := by
  native_decide
example (env : ℕ → ℝ) :
    (⟨dExs, []⟩ : DForm).AntiderivOn env (fun t => (DExpr.mul ex (.sin X)).val env t) Set.univ :=
  checkQ_antiderivOn env (w := wOf ⟨dExs, []⟩ (.mul ex (.sin X))) (by native_decide)
    (fun t _ => ⟨by simp [dExs, ex, X, defCond, CondsAt], by simp [ex, X, defCond, CondsAt],
      by rw [wOf_c]; exact segOK_of_admQ _ wOf_adm t⟩)

end Q3bTests

namespace Q3bTests
open Risch.Printed Risch.Display
/-- The statement check's first Q3b control is genuinely false: `checkQ` accepts the display `0` for
`(x − 1)·(x − 1)⁻¹ − 1`, whose reading at `1` is `−1` (Lean's `0⁻¹ = 0`), so dropping the integrand's conditions
from Q3b-S would claim `0′ = −1` there. -/
def fOne : DExpr := .add (.mul (.add X (.rat (-1))) (.inv (.add X (.rat (-1))))) (.rat (-1))
#guard chk (.rat 0) fOne
example : fOne.val (fun _ => 0) 1 = -1 := by norm_num [fOne, X, DExpr.val]
end Q3bTests
