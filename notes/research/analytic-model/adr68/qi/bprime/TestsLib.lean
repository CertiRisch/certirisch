
/-! Mutation tests for ADR 0076 §15 on the library (QI-D9, checkQ with the anchor). -/
namespace Risch.Analytic.QI
open Risch.Printed
def X9 : DExpr := .x
#guard valAt 1 (.log X9) == some 0
#guard valAt 2 (.log X9) == none
#guard AdmQAt 1 (.arctan (.add X9 (.rat (-1)))) && !AdmQAt 2 (.arctan (.add X9 (.rat (-1))))
#guard AdmQAt (-1) (.arctan (.add X9 (.rat 1))) && !AdmQAt 1 (.arctan (.add X9 (.rat 1)))
#guard AdmQAt 1 (.sin (.log X9)) && !AdmQAt 0 (.sin (.log X9))
#guard !AdmQAt 0 (.sin (.inv X9)) && AdmQAt 1 (.sin (.inv X9))
#guard (segArgs (.sin (.log X9))).length == 1 && (segArgs (.arctan X9)).length == 1
#guard (segArgs (.mul (.sin X9) (.cos X9))).length == 2
end Risch.Analytic.QI
namespace Risch.Display
open Risch.Printed Risch.M2I Risch.Analytic.QI
def dA : DExpr := .add (.mul (.add .x (.rat 1)) (.arctan (.add .x (.rat 1)))) (.mul (.rat (-1/2)) (.log (.add (.rat 1) (.zpow (.add .x (.rat 1)) 2))))
def fA : DExpr := .arctan (.add .x (.rat 1))
def wA (c : ℚ) : CheckQW := match lowerQ ιI (diffQ ⟨dA, []⟩ fA true) with
  | some k => match buildK k with | .rep rc => ⟨true, rc, c⟩ | _ => ⟨true, ⟨[]⟩, c⟩
  | none => ⟨true, ⟨[]⟩, c⟩
#guard !checkQ ⟨dA, []⟩ fA (wA 0)
#guard checkQ ⟨dA, []⟩ fA (wA (-1))
end Risch.Display
