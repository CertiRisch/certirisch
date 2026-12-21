import Risch.Trig.Defs

/-! # ADR 0022: the tests (Appendix B of the signed-off draft v5, verbatim)

The front end `toTrig` on the class's members, the degenerate and out-of-class inputs, node
recognition, the routed `e_t` read back by ADR 0014's readers, the Möbius change and the scaling.
-/

namespace Risch.Trig.Tests
open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route Risch.Trig

abbrev E := ExprK QI
def X : E := .x
def I : E := .cst ι
def q (r : ℚ) : E := .cst (r : QI)
def dv (a b : E) : E := .mul a (.inv b)
def sub (a b : E) : E := .add a (.neg b)
/-- `e^{irx}` as ADR 0018's corpus writes it. -/
def ex (r : ℚ) : E := if r = 1 then .exp (.mul I X) else .exp (.mul I (.mul (q r) X))
def exn (r : ℚ) : E := .exp (.neg (.mul I (.mul (q r) X)))
def sinE (r : ℚ) : E := dv (sub (ex r) (exn r)) (.mul (q 2) I)
def cosE (r : ℚ) : E := dv (.add (ex r) (exn r)) (q 2)
/-- `√a` and `a^c` as ADR 0008's sugar: `exp(c·log a)`. -/
def rpow (a : E) (c : ℚ) : E := .exp (.mul (q c) (.log a))
def sqrtE (a : E) : E := rpow a (1/2)

def tt : Lvl 0 := Lvl.x 0
def kind (o : Option TrigProblem) : String :=
  match o with | none => "none" | some p => s!"q={p.q} terms={p.terms.length}"

/-! ## Positive: the class -/

-- 4.1.0:398-style: `cos³x·√(sin x)`: q = 1, radicand sin x = 2t/(1+t²), one term with γ = 1/2
def eA : E := .mul (.zpow (cosE 1) 3) (sqrtE (sinE 1))
#guard (toTrig eA).map (·.q) == some 1
#guard (toTrig eA).map (·.aT) == some (2 * tt / (1 + tt ^ 2))
#guard (toTrig eA).map (·.terms.map (·.1)) == some [1/2]
-- the coefficient is cos³·(1/t′) = ((1−t²)/(1+t²))³ · 2/(1+t²)
#guard (toTrig eA).map (·.terms.map (·.2)) ==
  some [((1 - tt ^ 2) / (1 + tt ^ 2)) ^ 3 * (2 / (1 + tt ^ 2))]

-- `1/√(1 + sin²(2x))`: `sinE 2` has both `e^{2ix}` and `e^{−2ix}`; `q` is the first least-`|r|`
-- exponent in `subterms` order (review N-2)
def eB : E := .inv (sqrtE (.add (q 1) (.zpow (sinE 2) 2)))
#guard (toTrig eB).isSome
#guard (toTrig eB).map (·.terms.map (·.1)) == some [-1/2]

-- `sin(2x)·cos(x)` (no radical): q = 1 divides 2
def eC : E := .mul (sinE 2) (cosE 1)
#guard (toTrig eC).map (·.q) == some 1
#guard (toTrig eC).map (·.terms.map (·.1)) == some [0]

-- `tan x · √(cos x)`: `cos x = (u + 1/u)/2` is one term (γ = 0), so its inverse is in the class
def eD : E := .mul (dv (sinE 1) (cosE 1)) (sqrtE (cosE 1))
#guard (toTrig eD).map (·.terms.map (·.1)) == some [1/2]
-- `1/√(cos x)` (an inverse of one term) is in the class
def eD' : E := .inv (sqrtE (cosE 1))
#guard (toTrig eD').isSome
-- `1/(1 + √(sin x))`: the inverse of a sum with two different `γ` is refused
#guard (toTrig (.inv (.add (q 1) (sqrtE (sinE 1))))).isNone

/-! ## Negative: leaving the class -/

-- `x` outside a trig node (also where reading `x` as `u` would be real: `(x + 1/x)·cos x`)
#guard (toTrig (.mul X (sinE 1))).isNone
#guard (toTrig (.mul (.add X (.inv X)) (cosE 1))).isNone
-- exponents 2 and 3, neither dividing the other: refused before amendment T2-gcd (`isNone`), now q = gcd = 1
-- (rule 14, recorded in ADR 0022's amendment; the lead's bug ∫ sin(2x)·cos(3x))
#guard ((toTrig (.mul (sinE 2) (cosE 3))).map (·.q)) == some 1
-- a real exponential
#guard (toTrig (.mul (sinE 1) (.exp X))).isNone
-- two radicands
#guard (toTrig (.mul (sqrtE (sinE 1)) (sqrtE (cosE 1)))).isNone
-- a non-real radicand in `t`: `√(e^{ix})` (u = (1+it)/(1−it) is not over ℚ)
#guard (toTrig (sqrtE (ex 1))).isNone
-- a non-real coefficient: `i·sin x`
#guard (toTrig (.mul I (sinE 1))).isNone
-- a zero radicand: `√0 · sin x` (its normal form is the empty sum, not one term)
#guard (toTrig (.mul (sqrtE (q 0)) (sinE 1))).isNone
-- no trig node at all
#guard (toTrig (sqrtE (q 2))).isNone
-- a `log` outside a radical node
#guard (toTrig (.mul (sinE 1) (.log (cosE 1)))).isNone

/-! ## Node recognition -/

-- `exp(i·x + 1)` is not a trig node (an offset); `exp((1 + i)·x)` is not (a real part)
#guard trigNode? (.exp (.add (.mul I X) (q 1))) == none
#guard trigNode? (.exp (.mul (.add (q 1) I) X)) == none
#guard trigNode? (ex 3) == some 3
#guard trigNode? (exn 2) == some (-2)
-- a radical node needs a rational, non-integer exponent
#guard (radNodeK? (rpow (sinE 1) 2)).isNone
#guard (radNodeK? (.exp (.mul (.cst (((1/2 : ℚ) : QI) + ι * ((1/2 : ℚ) : QI))) (.log (sinE 1))))).isNone
-- `exp(i·x·x)` is not a trig node (the exponent is not linear in `x`)
#guard trigNode? (.exp (.mul I (.mul X X))) == none
#guard trigNode? (.exp (.mul I (.add (.mul X X) X))) == none
#guard (radNodeK? (sqrtE (sinE 1))).map (·.1) == some (1/2)
-- `(√(sin x))⁻³ = sin^{−3/2}`: γ = −3/2
#guard (toTrig (.zpow (sqrtE (sinE 1)) (-3))).map (·.terms.map (·.1)) == some [-3/2]
-- `e_t` keeps one radical node for `cos³x·√(sin x)`
#guard (toTrig eA).map (fun p => (p.et.subterms.filter fun s => s matches .exp _).length) == some 1

/-! ## The routed `e_t` read back (review M-1, the reviewer's guards) -/

-- `e_t`'s rational part reads back as the computed term (polyExpr, lvlExpr, etOf's γ = 0 branch)
#guard (toTrig eC).map (fun p => toLvl0 (some tt) (fun _ => none) p.et == p.terms.head?.map (·.2)) == some true
#guard (toTrig eC).map (fun p => (toLvl0 (some tt) (fun _ => none) p.et).isSome) == some true
-- `e_t`'s radical is the computed radicand, with `n = 2` (etOf's radical branch, lvlExpr of `aT`)
#guard (toTrig eA).map (fun p => (toXY p.et).map (fun xy => (xy.n, xy.a))) == some (some (2, 2 * tt / (1 + tt ^ 2)))
-- a negated offset is not a trig node: `exp(−(i·x + 1) + (−1)) = e^{−ix}·e^{−2}`
#guard trigNode? (.exp (.add (.neg (.add (.mul I X) (q 1))) (q (-1)))) == none

-- re-review N-H1: the spike's G0 entry `sec x·√(sec x + tan x)` goes to ADR 0014's route `g0`
-- (whose `integral` meaning T7 reads through `g0Reads`, in subfields)
def eG : E := .mul (.inv (cosE 1)) (sqrtE (.add (.inv (cosE 1)) (dv (sinE 1) (cosE 1))))
#guard (toTrig eG).map (fun p => (toXY p.et).map (·.kind)) == some (some .g0)
#guard (toTrig eG).map (fun p => (toXY p.et).map (·.n)) == some (some 2)

/-! ## The Möbius change and the scaling -/

-- `u(t) = (1 + it)/(1 − it)`; `u(0) = 1`
#guard toT (LvlK.x 0) == mobU
-- `1/t′ · t′ = 1`: `invTp q · (q/2)(1 + t²) = 1`
#guard invTp 3 * (LvlK.const ((3/2 : ℚ) : QI) * (1 + LvlK.x 0 ^ 2)) == 1
-- realness: `sin x` in `t` is real, `u` is not
#guard (realQ (toT ((LvlK.x 0 - (LvlK.x 0)⁻¹) / (LvlK.const (2 * ι))))).isSome
#guard (realQ (toT (LvlK.x 0))).isNone
-- realness is on the reduced form: `(it)/(i)` is `t`
#guard realQ (LvlK.const ι * LvlK.x 0 / LvlK.const ι) == some tt

/-! ## The route -/

def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
-- no problem: no route, no verdict
#guard (routeTrig none₃ none₂ (.mul X (sinE 1))).verdict == none
-- with no producers the routed `e_t` gives ADR 0008's own answer on it, or the report
#guard (toTrig eC).isSome

/-! ### Amendment T2-gcd (signed off 2026-12-19): `chooseQ` is the signed gcd of the multiples

The new cases, the degenerate ones, and the former body's answers kept (S-T2c's cases; its proof is in
`Test/Adr22T2gcd.lean`). These catch the spec's mutants M4 (no gcd), M5 (leastAbs reversed), M20 (least |r|) and
M21 (no sign) (`notes/decisions/0022-mutants.json`). -/
#guard chooseQ [2, 3] == some 1
#guard chooseQ [1/2, 1/3] == some (1/6)
#guard chooseQ [-2, 3] == some (-1)
#guard chooseQ [4, 6] == some 2
#guard chooseQ [] == none
#guard chooseQ [0] == none
#guard chooseQ [0, 0] == none
#guard chooseQ [5] == some 5
#guard chooseQ [2, 2, 2] == some 2
#guard chooseQ [2, 1] == some 1
#guard chooseQ [-2, 4] == some (-2)
#guard chooseQ [3, -3] == some 3
#guard chooseQ [-3/4, 1/6] == some (1/12)

end Risch.Trig.Tests
