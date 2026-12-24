import Tool.AtomsProd
import Tool.Proved
import Risch.Display.FloorLine

/-!
# Finding the witnesses for `checkFloor` (untrusted)

`Floor.certify a f` splits the shown formula `a` into `S(tan(qx/2))` and `P·⌊…⌋` and looks for the two certificates.
Nothing here is trusted: a claim needs `Proved.byF`, whose theorem holds for whatever witnesses pass.
-/

namespace Risch.Display.Atoms.Floor
open Risch Risch.Printed Risch.Display Risch.Display.Atoms

/-- the terms of a sum, signs pushed in -/
partial def parts (neg : Bool) : DExpr → List DExpr
  | .add a b => parts neg a ++ parts neg b
  | .neg a => parts (!neg) a
  | e => [if neg then .neg e else e]
/-- the period and the argument of `P·⌊u⌋` -/
partial def period : DExpr → Option (DExpr × DExpr)
  | .neg a => (period a).map fun (p, u) => (.neg p, u)
  | .mul p (.floor u) => some (p, u)
  | .mul (.floor u) p => some (p, u)
  | .floor u => some (.rat 1, u)
  | _ => none
/-- `x/k` as `(1/k)·x`, for `linX` -/
partial def slope : DExpr → Option ℚ
  | .mul a (.inv (.rat k)) => (· / k) <$> slope a
  | .mul (.rat c) a => (c * ·) <$> slope a
  | .x => some 1
  | _ => none
/-- `tan(cx) ↦ x`, with the `c` met -/
partial def untan (c : ℚ) : DExpr → Option DExpr
  | .tan u => if slope u == some c then some .x else none
  | .x => none
  | .add a b => return .add (← untan c a) (← untan c b)
  | .mul a b => return .mul (← untan c a) (← untan c b)
  | .neg a => return .neg (← untan c a)
  | .arctan a => return .arctan (← untan c a)
  | e => if e.hasX then none else some e
partial def firstTan : DExpr → Option ℚ
  | .tan u => slope u
  | .add a b | .mul a b => firstTan a <|> firstTan b
  | .neg a | .arctan a | .inv a => firstTan a
  | _ => none
/-- the witnesses for the shown formula `a` and the integrand `f`, if found -/
def certify (a f : DExpr) : Option FloorEvidence := do
  let ts := parts false a
  let (fl, rest) := ts.partition fun t => (period t).isSome
  let [t] := fl | none
  let (P, _) ← period t
  let r :: rs := rest | none
  let s := rs.foldl .add r
  let c ← firstTan s
  -- the tangent's argument is written `x/k`, `c·x` or `x`: all read as `c·x`
  let S ← untan c s
  let main ← Prod.certify (tanIn (tanT (2 * c)) S) f
  let some (.inl u) := endL true S | none
  let some (.inl v) := endL false S | none
  let jump ← Prod.certify (.mul .x (.add u (.neg v))) P
  pure ⟨S, P, 2 * c, main, jump⟩
end Risch.Display.Atoms.Floor
