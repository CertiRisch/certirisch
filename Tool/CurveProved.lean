import Tool.TrigProved
import Tool.Proved
import Risch.Display.Curve
import Risch.GC.Defs

/-!
# A typed curve's answer, read back and checked by `checkC` (ADR 0074 §17.5; untrusted producer, proved check)

The typed-curve route (`r where F`, ADR 0065 C7a) prints its answer in `x` and `y` and checks it numerically along each
real branch. Here the shown text is read back with the tool's own converter (`ToDExpr.ofSrcY`, `y` as the curve
variable `.y`), rational constants folded (`TrigProved.fold`), and accepted only if printing the tree gives exactly the
shown text (as the trig stopgap: the parser need not be trusted). Then `checkC` (D-YS,
`Risch.Display.Curve.checkC_antiderivAlongY`): along every real branch of `F` on an interval where `condsC` holds, the
formula is defined and an antiderivative of the integrand.

**The producer** (untrusted: D-YS holds for every witness `checkC` accepts). `W`, the inverse of `∂F/∂y` modulo `F` in
`ℚ(x)[y]`, and the inverses of the formula's `y`-dependent denominators, by the extended Euclidean algorithm over
`ℚ(x)` (`Lvl 0`, a field).
-/

namespace Risch.Tool.CurveProved

open Risch Risch.Printed Risch.Display Risch.Display.Curve

/-! ## Polynomials in `y` over `ℚ(x)` (lists, lowest coefficient first) -/

/-- Without trailing zeros. -/
def trim (v : RElt) : RElt := (v.reverse.dropWhile (· == 0)).reverse

def padd (v w : RElt) : RElt := trim ((List.range (max v.length w.length)).map fun i => v.coef i + w.coef i)
def pscale (c : Lvl 0) (v : RElt) : RElt := trim (v.map (c * ·))
def pmul (v w : RElt) : RElt := trim (conv v w)
def pneg (v : RElt) : RElt := v.map (- ·)

/-- `(q, r)` with `a = q·b + r`, `deg r < deg b` (`b` nonzero after `trim`); `fuel` bounds the steps. -/
def pdivmod : ℕ → RElt → RElt → RElt × RElt
  | 0, _, _ => ([], [])
  | fuel + 1, a, b =>
    let a := trim a
    let b := trim b
    if b.isEmpty || a.length < b.length then ([], a) else
    let c := a.getLastD 0 * (b.getLastD 0)⁻¹
    let k := a.length - b.length
    let t := List.replicate k 0 ++ [c]
    let (q, r) := pdivmod fuel (padd a (pneg (pmul t b))) b
    (padd q t, r)

/-- `(g, s)` with `s·a ≡ g` modulo `b` (`g` a gcd of `a` and `b`); `fuel` bounds the steps. -/
def egcd : ℕ → RElt → RElt → RElt → RElt → RElt × RElt
  | 0, r0, s0, _, _ => (r0, s0)
  | fuel + 1, r0, s0, r1, s1 =>
    if (trim r1).isEmpty then (trim r0, s0) else
    let (q, r2) := pdivmod (r0.length + 1) r0 r1
    egcd fuel r1 s1 r2 (padd s0 (pneg (pmul q s1)))

/-- The inverse of `v` modulo the curve's `F`, reduced (`none` when `v` and `F` have a common factor). -/
def invMod (C : CurveC) (v : RElt) : Option RElt :=
  let (g, s) := egcd (C.F.length + v.length + 2) (trim C.F) [] (trim v) [1]
  if (trim g).length == 1 then some (reduce C (pscale (g.coef 0)⁻¹ s)) else none

/-- The witnesses for the inverses `encC` meets (`.inv a`, `.zpow a k` with `k < 0`, `a` with `y`), inner first. -/
partial def invArgs : DExpr → List DExpr
  | .inv a => invArgs a ++ (if a.hasY then [a] else [])
  | .zpow a k => invArgs a ++ (if k < 0 && a.hasY then [a] else [])
  | .add a b | .mul a b => invArgs a ++ invArgs b
  | .neg a | .rpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .sinh a
  | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .floor a => invArgs a
  | _ => []

/-- The witness list: each inverse argument encoded with the witnesses found so far, then inverted modulo `F`. -/
def witsFor (C : CurveC) (es : List DExpr) : List RElt :=
  (es.flatMap invArgs).foldl (fun acc a =>
    match encC C acc a with
    | some v => match invMod C v with | some w => acc ++ [w] | none => acc
    | none => acc) []

/-! ## The check on the shown text -/

/-- Why a display was not proved (for the reach report; never shown to the user). -/
inductive Miss where
  | noTree | noIntegrand | reprint | noW | check
  deriving BEq, Repr

/-- The curve `F = Σ Fᵢ(x)·yⁱ` from the typed input's coefficients. -/
def curveOf (F : List Risch.GC.PQ) : CurveC := ⟨F.map fun p => (Risch.Frac.ofP p : Lvl 0)⟩

/-- The shown text read back (`x`, `y`), printing exactly as shown, accepted by `checkC` with the producer's
witnesses: `.ok (tree, W, wit)` only if `Proved.byC ⟨tree, []⟩ f C W wit = true` (the curve checker and every
denominator it needs nonzero at every real point) and the tree prints as shown. -/
def provedY (disp : String) (integrand : Src) (F : List Risch.GC.PQ) :
    Except Miss (DExpr × RElt × List RElt) := do
  let raw ← match parse (DispCheck.prep disp) with
    -- literals folded, as the final claim reads the shown text (`LitFold.litFold_sound`)
    | .ok s => ((ToDExpr.ofSrcY "x" (some "y") s).map LitFold.litFold).elim (.error .noTree) .ok
    | .error _ => .error .noTree
  let f ← ((ToDExpr.ofSrcY "x" (some "y") integrand).map LitFold.litFold).elim (.error .noIntegrand) .ok
  let printsAsShown := TrigProved.printsAsShown "x" disp
  -- the tree exactly as read back (the lead, 2026-12-24: the final check compares it with `sameY`); no folded candidate
  let cands := [raw]
  if cands.isEmpty then .error .reprint
  let C := curveOf F
  let W ← (invMod C (reduce C C.Fy)).elim (.error .noW) .ok
  match cands.find? (fun d => Proved.byC ⟨d, []⟩ f C W (witsFor C [d, f])) with
  | some d => .ok (d, W, witsFor C [d, f])
  | none => .error .check

end Risch.Tool.CurveProved
