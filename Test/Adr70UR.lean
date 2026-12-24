import Tool.Run

/-!
# ADR 0070 UR (§27.4–27.5): "Holds for every real x." only where it is proved

**Item 1 (the lead, 2026-12-17).** The holds audit found two trig answers on `main` (since U4, `a8dc1416`) that said
"Holds for every real x." and cited `trig_floor`, though their integrands are undefined at `x = (2k+1)π`:
`1/(1+cos(x))` and `sin(x)/(1+cos(x))`. The trig route decided "whole line" in `t = tan(qx/2)`, and those points have no
`t`. `trig_floor` assumes the x-integrand defined at every real point (`KHypsK`'s `hnz`). The tool now checks that
exactly (`definedAtPoles`: every inverse's base, in the normal form in `u = e^{iqx}`, is nonzero at `u = −1`) before
it takes the whole-line branch; otherwise the interval branch (checked numerically, per-interval existence).

Rule 14 (expectations changed; no verdict changes):
- `1/(1+cos(x))`: holds "Holds for every real x." → the interval line; status "Proved in Lean" → checked numerically;
  main theorem `trig_floor` → `rTrigCross`. The display `tan(x/2)` is unchanged.
- `sin(x)/(1+cos(x))`: the same change; the display `−log(1 + cos(x))` is unchanged.

**Negative controls:** an integrand whose singularity looks removable (0/0) but is a pole (`sin(2x)/(1+cos(x))`), and
one whose singularity is removable (`sin(x)^2/(1+cos(x))`, `1 − cos x` where defined, still undefined at `π`), never
get "every real x". **Honest controls:** integrands defined everywhere keep the whole-line line and `trig_floor`.
-/

open Risch.Tool

namespace Risch.Tool.TestUR

def r (s : String) : Outcome := run s
def every (s : String) : Bool := (r s).holds == "Holds for every real x."
-- the floor theorem cited, as the main theorem or under "also proved" (since the trig stopgap, a formula proved as
-- printed cites the checker's theorem first; ADR 0070 §28.31, rule 14)
def floorCited (s : String) : Bool :=
  ((r s).main.toList ++ (r s).also).any fun m => m.thm == rTrigFloor.thm || m.thm == rTrigFloorChecked.thm

def lowered (f : String) : Option (Risch.M2I.ExprK Risch.Trig.QI) := match parse f with
  | .ok s => match Trig.lowerK "x" s with
    | .ok e => some e
    | .error _ => none
  | .error _ => none

/-- `definedAtPoles` at `q = 1` on a parsed input (`none` if it does not lower). -/
def dap (f : String) : Option Bool := (lowered f).map (definedAtPoles 1)

/-! ## The two over-claims, pinned -/

-- (since the trig stopgap they may be proved as printed on each interval, `checked`; rule 14, ADR 0070 §28.31: was
-- `!(r s).checked`; the over-claims stay excluded)
#guard ["1/(1+cos(x))", "sin(x)/(1+cos(x))"].all fun s =>
  (r s).verdict == "integral" && !every s && !floorCited s &&
    -- (ADR 0077 B2, rule 14: template 1 on each interval, "Proved in Lean, exactly as shown, on each interval …";
    -- was no "Proved in Lean" line) never "every real"
    ((r s).toText.contains "Proved in Lean, exactly as shown, on each interval") && !((r s).toText.contains "every real")
-- the displays are unchanged
#guard (r "1/(1+cos(x))").display == some "tan(x/2)"
#guard (r "sin(x)/(1+cos(x))").display == some "−log(1 + cos(x))"

/-! ## The check itself -/

#guard dap "1/(1+cos(x))" == some false
#guard dap "sin(x)/(1+cos(x))" == some false
#guard dap "1/(2+cos(x))" == some true
#guard dap "sin(x)^2" == some true
#guard dap "1/(1-cos(x))" == some true        -- undefined at 0, not at π: e_t's own conditions cover 0
#guard dap "sec(x)" == some true              -- cos(π) = −1 ≠ 0; its own poles (π/2) are e_t's (t = ±1)

/-! ## Negative controls: a real singularity never gets "every real x" -/

-- looks removable (0/0 at π) but is a pole: sin 2x ~ 2(x − π), 1 + cos x ~ (x − π)²/2
#guard dap "sin(2*x)/(1+cos(x))" == some false
#guard (r "sin(2*x)/(1+cos(x))").verdict != "integral" || !every "sin(2*x)/(1+cos(x))"
-- removable (bounded, = 1 − cos x where defined), still undefined at π: trig_floor does not apply
#guard dap "sin(x)^2/(1+cos(x))" == some false
#guard (r "sin(x)^2/(1+cos(x))").verdict != "integral" ||
  (!every "sin(x)^2/(1+cos(x))" && !floorCited "sin(x)^2/(1+cos(x))")

/-! ## Honest controls: defined everywhere, the whole line stays -/

#guard ["1/(2+cos(x))", "sin(x)^2", "cos(x)^2", "sin(x)*cos(x)", "1/(3+sin(x))"].all fun s =>
  (r s).verdict == "integral" && every s && floorCited s

/-! ## Item 2: rational zeros by the fast finder (`2026-12-17-ratroots-divisor-search`) -/

open Risch in
/-- `∏ (x − rᵢ)` over `ℚ`. -/
def prodLin (rs : List ℚ) : Poly ℚ :=
  rs.foldl (fun acc r => acc * (CompPoly.CPolynomial.X - CompPoly.CPolynomial.C r)) 1

def sameSet (a b : List ℚ) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

-- corpus H-big2: the conditions line needs the denominator's real zeros; the divisor search never finished.
-- Elaborating this file runs it, so a regression shows as the test's time limit.
#guard sameSet (ratRoots (prodLin [1000000007, 998244353, -999999937])) [1000000007, 998244353, -999999937]
#guard (r "((1)*x^0)/((998244297098315791774240327)*x^0 + (-999999874122894849)*x^1 + (-998244423)*x^2 + (1)*x^3)").verdict
  == "integral"
-- control: the same zeros as the old divisor search (`oldRatRoots`, `ratRoots`' previous body), and the expected
-- zeros, on small cases: fractions, 0 (twice), a repeated root, an irrational factor, no rational root
partial def oldRatRoots (p : Poly ℚ) : List ℚ :=
  if p = 0 then [] else
  if p.coeff 0 = 0 then (0 :: oldRatRoots (divX p)).dedup else Risch.Poly.rationalRoots p

def smallCases : List (Poly ℚ × List ℚ) :=
  [(prodLin [1, -2, 3/5], [1, -2, 3/5]),
   (prodLin [0, 0, 7/3], [0, 7/3]),
   (prodLin [2, 2, -1/4], [2, -1/4]),
   (prodLin [1/2] * (CompPoly.CPolynomial.X ^ 2 - CompPoly.CPolynomial.C 2), [1/2]),
   (CompPoly.CPolynomial.X ^ 4 + CompPoly.CPolynomial.C 1, []),
   (prodLin [-3, 5] * (CompPoly.CPolynomial.X ^ 2 + CompPoly.CPolynomial.C 1), [-3, 5])]

#guard smallCases.all fun (p, rs) => sameSet (ratRoots p) rs && sameSet (oldRatRoots p) rs
-- non-vacuous: a wrong expectation is caught
#guard !(sameSet (ratRoots (prodLin [1, -2, 3/5])) [1, -2])

end Risch.Tool.TestUR
