import Risch.Route.Run3

open Risch Risch.Build Risch.G0 Risch.Hyp Risch.Route

/-! A7 follow-up probe: can a Hyp-family route answer `integral` with even part `A ≠ 0`? -/

local notation "X" => Lvl.x 0

/-- `P = x³ + 1`. -/
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
/-- `(3/2)·x²/(x³+1) · √(x³+1)` = `(√(x³+1))′`, plus the even part `x`. -/
def e1 : Expr :=
  .add .x (.mul (.mul (.rat (3/2)) (.mul (.zpow .x 2) (.inv P3)))
    (.exp (.mul (.rat (1/2)) (.log P3))))
/-- Radicand `x²(x³+1)` (not squarefree, so normalized: `P = x³+1`, `g = x`); integrand
`x + (3/2)·x/(x³+1) · √(x²(x³+1))`, i.e. `x + (√(x³+1))′` on the normalized curve. -/
def e2 : Expr :=
  .add .x (.mul (.mul (.rat (3/2)) (.mul .x (.inv P3)))
    (.exp (.mul (.rat (1/2)) (.log (.mul (.zpow .x 2) P3)))))
/-- Negative control: no even part. -/
def e0 : Expr :=
  .mul (.mul (.rat (3/2)) (.mul (.zpow .x 2) (.inv P3))) (.exp (.mul (.rat (1/2)) (.log P3)))

def P3v : Lvl 0 := X ^ 3 + 1
/-- Certificate for `B = P′/(2P)` on `y² = x³+1`: Bézout `1·P − (x/3)·P′ = 1`, `h = 1`, `b = 0`. -/
def cert : HypCert := ⟨1, -(X / 3), 1, .sol 0⟩
/-- Untrusted producer: stored part from `toH` on the problem's own source; the certificate only
for the curve `x³ + 1`. -/
def pr : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (toH q.a q.src.f).map fun u => (⟨u.a, u.b⟩, cert) else none⟩
def pr2 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

def tag1 {e : Expr} : Routed e → String
  | .direct (.ran ..) => "direct ran"
  | .direct (.report ..) => "direct report"
  | .direct _ => "direct other"
  | .hyp _ _ _ _ s (.integral ..) => s!"hyp integral, A = {repr (s.A = 0 : Bool)}=0?"
  | .hyp _ _ _ _ _ _ => "hyp other"
  | _ => "other"

def tag3 {e : Expr} : Routed3 e → String
  | .base (.base r) => "base base " ++ tag1 r
  | .base _ => "base other"
  | .hyp _ _ _ _ s (.integral ..) => s!"norm hyp integral, A = 0? {decide (s.A = 0)}"
  | .hyp _ _ _ _ _ _ => "norm hyp other"
  | _ => "other"

#eval tag1 (routeExpr pr e1)
#eval tag3 (routeExpr3 pr pr2 e1)
#eval tag3 (routeExpr3 pr pr2 e2)
#eval tag3 (routeExpr3 pr pr2 e0)
#eval (toXY e2).map fun p => (repr p.n)
#eval (toXY e1).bind fun p => (toH p.a p.src.f).map fun u => (decide (u.a = X), decide (u.b = 3 * X ^ 2 / (2 * P3v)))
#eval ((routeExpr pr e1).verdict, (routeExpr3 pr pr2 e1).verdict, (routeExpr3 pr pr2 e2).verdict)
#guard (routeExpr3 pr pr2 e2).verdict == some true
