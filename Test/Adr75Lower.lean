import Tool.Run
import Risch.Trig.T0

/-!
# ADR 0075 T0, failure site T0-F9: the tool's lowering against `toK` (round-trip test)

Random T0 expressions are printed as source text, parsed and lowered by the tool (`Tool.Syntax.parse`,
`Tool.Trig.lowerK`), and compared with `toK`: the front end's `e_t` (the route's whole input) and the route's verdict
must agree. Not a proof: `lowerK` is a `partial def`; the total `lowerK` with a correspondence proof is deferred (the
lead, 2026-12-20). **Control:** a printer that writes `cot` for `tan` must make the comparison fail.
-/

namespace Risch.Trig.T0.LowerTest
open Risch Risch.Build Risch.M2I Risch.Trig Risch.Trig.T0 Risch.Route

def qs (q : ℚ) : String := if q.den = 1 then s!"({q.num})" else s!"({q.num}/{q.den})"

/-- Source text for `te` (`swap`: write `cot` for `tan`, the control). -/
def src (swap : Bool) : T0Expr → String
  | .rat q => qs q
  | .sin r => s!"sin({qs r}*x)"
  | .cos r => s!"cos({qs r}*x)"
  | .tan r => if swap then s!"cot({qs r}*x)" else s!"tan({qs r}*x)"
  | .cot r => s!"cot({qs r}*x)"
  | .sec r => s!"sec({qs r}*x)"
  | .csc r => s!"csc({qs r}*x)"
  | .add a b => s!"({src swap a} + {src swap b})"
  | .mul a b => s!"({src swap a} * {src swap b})"
  | .neg a => s!"(-({src swap a}))"
  | .inv a => s!"(1/({src swap a}))"
  | .zpow a k => s!"(({src swap a})^({k}))"

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
def pick (s n : Nat) : Nat := (s / 65536) % n

instance : Inhabited T0Expr := ⟨.rat 0⟩

partial def gen (ms : List ℚ) : Nat → Nat → T0Expr × Nat
  | 0, s => let s := lcg s
      let r := ms.getD (pick (lcg s) ms.length) 1
      match pick s 7 with
      | 0 => (.rat (((pick (lcg s) 5 : Nat) : ℚ) - 2), lcg s)
      | 1 => (.sin r, lcg s) | 2 => (.cos r, lcg s) | 3 => (.tan r, lcg s)
      | 4 => (.cot r, lcg s) | 5 => (.sec r, lcg s) | _ => (.csc r, lcg s)
  | d+1, s => let s := lcg s
      match pick s 7 with
      | 0 => let (a, s) := gen ms d s; let (b, s) := gen ms d s; (.add a b, s)
      | 1 | 2 => let (a, s) := gen ms d s; let (b, s) := gen ms d s; (.mul a b, s)
      | 3 => let (a, s) := gen ms d s; (.inv a, s)
      | 4 => let (a, s) := gen ms d s; (.zpow a (((pick (lcg s) 4 : Nat) : ℤ) - 1), lcg s)
      | 5 => let (a, s) := gen ms d s; (.neg a, s)
      | _ => gen ms 0 s

def inputs (ms : List ℚ) (n d seed : Nat) : List T0Expr := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [0:n] do
    let (te, s') := gen ms d s
    s := s'
    out := out ++ [te]
  return out

def verdictOf (e : ExprK QI) : Option Bool :=
  (routeTrig3 Risch.Tool.routedProducers.1 Risch.Tool.routedProducers.2 e).verdict

/-- Does the tool's lowering of `te`'s text agree with `te.toK` (same `e_t`, same verdict)? -/
def agrees (swap : Bool) (te : T0Expr) : Bool :=
  match Risch.Tool.parse (src swap te) with
  | .error _ => false
  | .ok s =>
    match Risch.Tool.Trig.lowerK "x" s with
    | .error _ => false
    | .ok e => ((toTrig e).map (·.et) == (toTrig te.toK).map (·.et)) && verdictOf e == verdictOf te.toK

def inScope (te : T0Expr) : Bool := decide (InScopeT0 te)

def sample : List T0Expr :=
  (inputs [1, 2, 1/2] 40 2 7 ++ inputs [2, 3] 20 2 12345).filter inScope

-- enough in-scope inputs, every one with tan somewhere among them
#guard sample.length ≥ 40
#guard sample.any fun te => decide (((src false te).splitOn "tan(").length > 1)
-- the round trip: every in-scope input agrees
#guard sample.all (agrees false)
-- control: writing cot for tan breaks it
#guard !(sample.all (agrees true))

end Risch.Trig.T0.LowerTest
