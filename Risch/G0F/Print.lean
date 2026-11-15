import Risch.G0F.Defs

/-!
# ADR 0031 (G0-F), F5: the source printer (an untrusted test helper; not for sign-off)

`RExpr.toMath` prints an input as Mathematica text, each node expanded as `(base)^(1/q)`. The
corpus runner (`scripts/run_g0fcorpus.py`) prints, through Lean, the `G0FInput` the statements
speak about, and compares it numerically with the Rubi text at ten complex points (principal
branches; review M-2, re-review N-3). Nothing proved depends on it.
-/

namespace Risch.G0F

/-- The printer with explicit fuel `k` for the node expansion. -/
def RExpr.toMathF (nodes : List Node) (k : ℕ) : RExpr → String
  | .x => "x"
  | .rat q => s!"({q.num}/{q.den})"
  | .add a b => s!"({toMathF nodes k a} + {toMathF nodes k b})"
  | .neg a => s!"(-({toMathF nodes k a}))"
  | .mul a b => s!"({toMathF nodes k a} * {toMathF nodes k b})"
  | .inv a => s!"(1/({toMathF nodes k a}))"
  | .pow a n => s!"(({toMathF nodes k a})^{n})"
  | .root i =>
    match k with
    | 0 => "Indeterminate"
    | k' + 1 => s!"(({toMathF nodes k' (nodes.getD i default).base})^(1/{(nodes.getD i default).q}))"
termination_by e => (k, sizeOf e)

/-- The printer with fuel `#nodes + 1` (a base names only earlier nodes). -/
def RExpr.toMath (e : RExpr) (nodes : List Node) : String :=
  e.toMathF nodes (nodes.length + 1)

end Risch.G0F
