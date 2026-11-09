import Risch

/-!
# ADR 0008, S2: totality probes (H-1)

From ADR 0008's Appendix B (the draft's `DraftTests.lean`, v3), split in three (re-review N-3):
`Test/BuildShapes.lean`, `Test/BuildForgeries.lean`, `Test/BuildTotality.lean`; the path test
(Appendix C) is `Test/BuildPath.lean`. Guards unchanged; they now run on the library's
definitions (`Risch/Build/`).

The builder's witnesses always pass the checker: v1's `failed` input and the review's probes.

`shape e` runs the builder and then the checker on its output (no `risch`): `ok n=…` (a checked
representation over a regular tower of `n` steps), `report …` (a checked report and its computed
kind), or `failed …` / `rejected …`. `chk e c` and `chkR e w` run the checkers on hand-written
(forged) certificates.
-/

open Risch Risch.Build Expr

namespace Risch.Test.BuildTotality

namespace T

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def q (r : ℚ) : Expr := .rat r
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def sub (a b : Expr) : Expr := a + -b
def dv (a b : Expr) : Expr := a * .inv b
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def chk (e : Expr) (c : RepCert) : String :=
  match repOf e c with
  | .ok o => s!"ok n={o.n}"
  | .error m => s!"rejected: {m}"

def chkR (e : Expr) (w : ReportCert) : String :=
  match checkReport e w with
  | .ok o => s!"report {kindS o.kind} at {o.pos}"
  | .error m => s!"rejected: {m}"

def shape (e : Expr) (baseFirst : Bool := true) : String :=
  match build e baseFirst with
  | .rep c => chk e c
  | .report w => chkR e w
  | .failed m => s!"failed: {m}"

/-! ## Totality (H-1): the builder's witnesses always pass the checker

v1's computed citation (the first citable position in index order) made this input `failed`: the
base-first order visits `e¹` (position 3) first and reports there, while position 0 (`2`) was
also citable. v2's citation is the builder's position. -/

#guard shape (Lg 2 + E 1 + E 2) == "report expConst at 3"
-- the review's 15 totality probes (P4) and the new one: none is `failed`
def probes : List Expr :=
  [E (E X) + E (2 * E X), E (X + Lg X) + E (2 * X + 2 * Lg X), Lg (E X) + E (Lg X) + Lg (Lg X),
   E (dv 1 (sub X X)), E (-X) + E X + E (2 * X), E (q (2/3) * X) + E X,
   Lg (pw X 3) + Lg (pw X 2) + Lg X, Lg (pw X 2) + Lg (pw X 3), E (X * X) * E (-(X * X)),
   Lg (E X * X) + Lg X, E 1 + 0, Lg (-1), Lg (pw (Lg X) 2) + Lg (Lg X),
   E (sub (Lg (X + 1)) (Lg X)), E (Lg X) * E (-(Lg X)), Lg 2 + E 1 + E 2]
-- one guard; on failure it shows which probes failed (v3, re-review N-2)
#guard (probes.filterMap fun e => let r := shape e
  if r.startsWith "failed" || r.startsWith "rejected" then some (reprStr e, r) else none) == []

end T

end Risch.Test.BuildTotality
