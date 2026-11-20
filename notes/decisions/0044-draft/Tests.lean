
/-! ## Appendix B: the tests (appended to the draft; `QT 0`, and `QT 1` at the base, for cost) -/

namespace Risch.PF.Tests

open Risch Risch.M2I Risch.S2 Risch.PF

abbrev E0 := ExprK (QT 0)
abbrev E1 := ExprK (QT 1)
/-- The parameter `c` of `QT 0 = ℚ(c)`. -/
def c : E0 := .cst (cvar 0 0)
def q (r : ℚ) : E0 := .cst (r : QT 0)
def X : E0 := .x
def a1 : E1 := .cst (cvar 1 0)
def b1 : E1 := .cst (cvar 1 1)

def kind {k : ℕ} {e : ExprK (QT k)} : ParamResult e → String
  | .ran _ _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

/-- The run with the untrusted producer `buildS`. -/
def run {k : ℕ} (e : ExprK (QT k)) : String := kind (integrateP buildS e)

/-! ### Honest answers -/

-- `integral` (log tower over `ℚ(c)`; the log part over `ℚ(c)`, and a root sum for `x² + c`)
#guard run (.mul X (.log (.mul c X))) == "integral"
#guard run (.mul c (.inv X)) == "integral"
#guard run (.inv (.add (.zpow X 2) c)) == "integral"
#guard run (.mul (.zpow X 2) (.zpow (.log (.mul c X)) 2)) == "integral"
-- `notElementary` (S10a with `dyn_sound`): `∫ dx/log(cx)` (li) and `∫ log(x + c)/x` (dilog)
#guard run (.inv (.log (.mul c X))) == "notElementary"
#guard run (.mul (.log (.add X c)) (.inv X)) == "notElementary"
-- `QT 1` at the base: `∫ a·b·x`
#guard run (.mul (.mul a1 b1) .x) == "integral"

/-! ### Refusals (claim nothing) -/

-- an exp step: S2b's
#guard run (.exp (.mul c X)) == "refused: an exp step (S2b)"
-- a new constant `log c` (`log(cx) − log x`, `log c · x`): the producer offers nothing
#guard run (.add (.log (.mul c X)) (.neg (.log X))) == "refused: no representation offered"
#guard run (.mul (.log c) X) == "refused: no representation offered"

/-! ### Degenerate inputs (checklist item 2) -/

#guard run (q 0) == "integral"
#guard run c == "integral"
#guard run (.mul (.add c (.neg c)) (.log X)) == "integral"
-- a repeated factor
#guard run (.inv (.zpow (.add X c) 2)) == "integral"
-- the parameter only in a log's argument, squared
#guard run (.mul (.zpow (.log (.mul c X)) 2) (.inv X)) == "integral"
-- `log 0` and `1/0` are undefined: the producer offers nothing, the run refuses
#guard run (.log (q 0)) == "refused: no representation offered"
#guard run (.inv (.add c (.neg c))) == "refused: no representation offered"

/-! ### The checker against forged certificates (rules 9b, 9c) -/

def okB (r : Except String (RepOutK (QT 0))) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

def e1 : E0 := .mul X (.log (.mul c X))
def c1 : RepCertK := (buildS e1).getD ⟨[]⟩
-- honest control: the producer's certificate passes
#guard (buildS e1).isSome && okB (repOfS e1 c1)
-- F1: every log witnessed as a rewrite `log u = 0` (`.rw 1 []`): the identity fails
#guard !okB (repOfS e1 ⟨c1.visit.map fun pa => match pa.2 with
    | .gen => (pa.1, Ann.rw 1 []) | a => (pa.1, a)⟩)
-- F2: the last visit dropped: not every subterm is visited
#guard !okB (repOfS e1 ⟨c1.visit.dropLast⟩)
-- F3: a visit repeated
#guard !okB (repOfS e1 ⟨c1.visit ++ c1.visit.take 1⟩)
-- F4: the empty certificate
#guard !okB (repOfS e1 ⟨[]⟩)
-- F5: `log(cx)` and `log x` both as generators: the tower is not regular (`checkTowerS`)
def e5 : E0 := .add (.log (.mul c X)) (.neg (.log X))
def c5 : RepCertK := ⟨(List.range e5.subterms.length).map fun p =>
  match e5.subterms[p]? with
  | some (ExprK.log _) => (p, Ann.gen)
  | _ => (p, Ann.plain)⟩
#guard !okB (repOfS e5 c5)
-- the run with a forging producer refuses, never answers
#guard (kind (integrateP (fun _ => some c5) e5)).startsWith "refused"
#guard (kind (integrateP (fun _ => some ⟨c1.visit.dropLast⟩) e1)).startsWith "refused"

/-! ### The review's forgeries G1–G9 (v2, review item 2 and L-6: permanent rule-9b controls; each
near an honest certificate; G3 and G4 are the honest controls for G2's and G5's shapes) -/

/-- a certificate: every position plain, except the given annotations -/
def cert (e : E0) (f : E0 → Option Ann) : RepCertK :=
  ⟨(List.range e.subterms.length).map fun p =>
    match e.subterms[p]? with
    | some s => (p, (f s).getD Ann.plain)
    | none => (p, Ann.plain)⟩

-- G1: `log c` forged as a generator (a new constant: `D(log c) = 0`): irregular, rejected
def g1 : E0 := .mul (.log c) X
#guard !okB (repOfS g1 (cert g1 fun s => match s with | .log _ => some .gen | _ => none))
#guard (kind (integrateP (fun _ => some (cert g1 fun s => match s with
    | .log _ => some .gen | _ => none)) g1)).startsWith "refused"
-- G2: `log (c x)` forged as the rewrite `log x` (k = [1] after `log x`): identity fails
def g2 : E0 := .add (.log X) (.log (.mul c X))
#guard !okB (repOfS g2 (cert g2 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [1]) | _ => none))
-- G3 (honest control for G2's shape): `log (x²)` as the rewrite `2 log x`: accepted
def g3 : E0 := .add (.log X) (.log (.zpow X 2))
#guard okB (repOfS g3 (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [2]) | _ => none))
#guard kind (integrateP (fun _ => some (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [2]) | _ => none)) g3) == "integral"
-- G4: `log (c² x²)` as `2 log (c x)`: accepted (Lg_mul), the run answers
def g4 : E0 := .mul (.log (.mul c X)) (.log (.zpow (.mul c X) 2))
#guard okB (repOfS g4 (cert g4 fun s => match s with
    | .log (.mul _ _) => some .gen | .log _ => some (.rw 1 [2]) | _ => none))
-- G5: a rewrite with N = 2 (`log x = ½ log x²`-style): rejected by the checker (N ≠ 1)
#guard !okB (repOfS g3 (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 2 [4]) | _ => none))
-- G6: `1/(c − c)` forged as plain: the checker rejects (inverse of 0)
def g6 : E0 := .inv (.add c (.neg c))
#guard !okB (repOfS g6 (cert g6 fun _ => none))
-- G7: `log(c − c + x)·…` fine; `log (c − c)` forged as a generator: rejected (log 0)
def g7 : E0 := .log (.add c (.neg c))
#guard !okB (repOfS g7 (cert g7 fun s => match s with | .log _ => some .gen | _ => none))
-- G8: an out-of-range position appended: rejected
#guard !okB (repOfS e1 ⟨c1.visit ++ [(99, Ann.plain)]⟩)
-- G9: visits permuted (parent before child): rejected
#guard !okB (repOfS e1 ⟨c1.visit.reverse⟩)


/-! ### Conservativity at parameter-free inputs (checklist item 11): the same verdict as
`integrateExpr` (ADR 0008) on the corresponding `Expr` -/

def ofE : Risch.Build.Expr → E0
  | .x => .x
  | .rat r => .cst (r : QT 0)
  | .add a b => .add (ofE a) (ofE b)
  | .mul a b => .mul (ofE a) (ofE b)
  | .neg a => .neg (ofE a)
  | .inv a => .inv (ofE a)
  | .zpow a k => .zpow (ofE a) k
  | .exp a => .exp (ofE a)
  | .log a => .log (ofE a)

def vE (e : Risch.Build.Expr) : String :=
  match Risch.Build.integrateExpr e with
  | .ran _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report .. => "report"
  | .failed _ => "failed"

#guard run (ofE (.mul .x (.log .x))) == vE (.mul .x (.log .x))
#guard run (ofE (.inv (.log .x))) == vE (.inv (.log .x))
#guard run (ofE (.mul (.log (.add .x (.rat 1))) (.inv .x))) ==
  vE (.mul (.log (.add .x (.rat 1))) (.inv .x))
#guard run (ofE (.inv (.add (.zpow .x 2) (.rat 1)))) == vE (.inv (.add (.zpow .x 2) (.rat 1)))

end Risch.PF.Tests
