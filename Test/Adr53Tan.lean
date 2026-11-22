import Risch.TanP.Complete


/-!
# ADR 0053: tests (Appendix B of the signed-off ADR, v3), on the library

The `#guard`s of ADR 0053 Appendix B, unchanged, run on `Risch.TanP`'s definitions: the pulled-back
integrand exactly (G1–G6), the generator `q` and the readers, the refusals with their reasons
(the zero multiple of review H-1 in both orders, an irrational ratio, a shift that is not the same
multiple, a bare `x`, an undefined inverse), `inTanClass?`, the run's answers, the `FQ 1` guards,
and re-review L-1's fixed counterpart of `not_mono` (`TanCompleteOn.mono`, proved).
-/

namespace Risch.TanP.Tests

open Risch Risch.TanP Risch.S2 Risch.FF

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e : ExprT K} :
    TanResult e → String
  | .ran _ _ r => match r with
    | .integral .. => "integral" | .notElementary => "notElementary"
    | .unknown => "unknown" | .invalidTower _ => "invalidTower"
  | .refused .outOfClass => "outOfClass"
  | .refused .undefined => "undefined"

abbrev E := ExprT ℚ
def X : E := .x
def c (q : ℚ) : E := .cst q
def t : LvlK ℚ 0 := LvlK.x 0
def gOf (e : E) : Option (LvlK ℚ 0) := (toTan e).toOption.map (·.g)
def qOf (e : E) : Option ℚ := (toTan e).toOption.map (·.q)

/-! ## G1–G6: the pulled-back integrand, exactly (`t = tan(θ₀/2)`) -/

-- G1 `sin x`: `g = (2t/(1+t²))·(2/(1+t²))`
#guard gOf (.sin X) == some (4 * t / (1 + t ^ 2) ^ 2)
-- G2 `cos x`: `g = 2(1−t²)/(1+t²)²`
#guard gOf (.cos X) == some (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
-- G3 `sin 2x` beside `sin x` (θ₀ = x): `sin 2θ₀ = 2·s·c`
#guard gOf (.add (.sin X) (.sin (.mul (c 2) X))) ==
  some ((2 * t / (1 + t ^ 2) + 2 * (2 * t / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) *
    (2 / (1 + t ^ 2)))
-- G4 `cos 2x` beside `cos x`: `cos 2θ₀ = c² − s²`
#guard gOf (.add (.cos X) (.cos (.mul (c 2) X))) ==
  some (((1 - t ^ 2) / (1 + t ^ 2) + ((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2) *
    (2 / (1 + t ^ 2)))
-- G5 parity: `sin(−x)`, a negative multiple of the first form
#guard gOf (.add (.cos X) (.sin (.neg X))) ==
  some (((1 - t ^ 2) - 2 * t) / (1 + t ^ 2) * (2 / (1 + t ^ 2)))
-- G6 the scale `t′ = q·a₀·(1+t²)/2`: `sin(3x)` alone (θ₀ = 3x)
#guard gOf (.sin (.mul (c 3) X)) == some (4 * t / (3 * (1 + t ^ 2) ^ 2))

/-! ## G7–G9: the generator -/

-- G7 `sin 2x + sin 3x`: ratios 1, 3/2 to the first form; `q = 1/2` (θ₀ = x, not a node)
#guard qOf (.add (.sin (.mul (c 2) X)) (.sin (.mul (c 3) X))) == some (1 / 2)
-- G8 `sin(x/2) + sin(x/3)`: ratios 1, 2/3; `q = 1/3`
#guard qOf (.add (.sin (.mul (c (1/2)) X)) (.sin (.mul (c (1/3)) X))) == some (1 / 3)
-- G9 `qgcd`
#guard qgcd [2, 3] == 1
#guard qgcd [1/2, 1/3] == 1/6
#guard qgcd [-4, 6] == 2
#guard qgcd [] == 0

/-! ## G10–G12: the readers -/

#guard ratOf? (3/4 : ℚ) == some (3/4)
#guard ratOf? (FQ.fvar 0 0) == none
#guard ratOf? ((5 : ℚ) : FQ 1) == some 5
#guard linT (.mul (c 2) (.add X (c 1)) : E) == some (2, 2)
#guard linT (.mul X X : E) == none
#guard linT (.inv (c 0) : E) == none
#guard linT (.inv (c 4) : E) == some (0, 1/4)
#guard linT (.sin X : E) == none

/-! ## G13–G16: the answer on honest inputs (checklist item 3) -/

#guard kind (tanRun (.sin X)) == "integral"
#guard kind (tanRun (.mul (.sin X) (.cos X))) == "integral"
#guard kind (tanRun (.inv (.add (c 2) (.cos X)))) == "integral"
#guard kind (tanRun (.zpow (.add (c 2) (.cos X)) (-2))) == "integral"
#guard kind (tanRun (ExprT.tan (.mul (c (1/2)) X))) == "integral"
#guard kind (tanRun (ExprT.sec X)) == "integral"
-- zero integrand (`0·sin x`) and a zero power of a zero expression (`(s²+c²−1)²`)
#guard kind (tanRun (.mul (c 0) (.sin X))) == "integral"
#guard gOf (.mul (c 0) (.sin X)) == some 0
#guard kind (tanRun (.zpow (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) 2)) ==
  "integral"

/-! ## G17–G28: every refusal exit, with a deliberately wrong input -/

-- `x` outside a trig node
#guard kind (tanRun (.mul X (.sin X))) == "outOfClass"
-- a nonlinear argument
#guard kind (tanRun (.sin (.mul X X))) == "outOfClass"
-- no trig node
#guard kind (tanRun (c 3)) == "outOfClass"
-- a constant argument (`a₀ = 0`)
#guard kind (tanRun (.sin (c 2))) == "outOfClass"
-- the inverse of zero (`1/(s² + c² − 1)`): undefined
#guard kind (tanRun (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))))) ==
  "undefined"
-- a negative power of zero
#guard kind (tanRun (.zpow (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) (-1))) ==
  "undefined"
-- nested trig
#guard kind (tanRun (.sin (.sin X))) == "outOfClass"
-- two forms with different shifts (`sin x + sin(x + 1)`: same slope, not a rational multiple)
#guard kind (tanRun (.add (.sin X) (.sin (.add X (c 1))))) == "outOfClass"
-- `sin 0` (`a₀ = 0`, `b₀ = 0`): refused at `ratioTo`'s `r ≠ 0` (review L-5, M11's path)
#guard kind (tanRun (.sin (c 0))) == "outOfClass"
#guard front (.sin (c 0) : E) == none

/-! ## G29–G33: the zero multiple (review H-1), in both orders, and through `cos(x − x)` -/

#guard kind (tanRun (.add (.sin X) (.sin (.mul (c 0) X)))) == "outOfClass"
#guard kind (tanRun (.add (.sin (.mul (c 0) X)) (.sin X))) == "outOfClass"
#guard kind (tanRun (.mul (.sin X) (.cos (.add X (.neg X))))) == "outOfClass"
#guard ratioTo (1 : ℚ) 0 (0, 0) == none
-- honest neighbour: `sin x + sin(2·x)` is answered
#guard kind (tanRun (.add (.sin X) (.sin (.mul (c 2) X)))) == "integral"

/-! ## G34–G40: the class decided on the input alone (`inTanClass?`, TP-S9; review M-1) -/

#guard inTanClass? (.sin X : E) == true
#guard inTanClass? (.add (.sin (.mul (c 2) X)) (.sin (.mul (c 3) X)) : E) == true
-- in the class but undefined: `inTanClass?` says yes, the run says `undefined`
#guard inTanClass? (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1)))) : E) == true
#guard inTanClass? (.mul X (.sin X) : E) == false
#guard inTanClass? (.add (.sin X) (.sin (.mul (c 0) X)) : E) == false
#guard inTanClass? (c 3 : E) == false
#guard inTanClass? (.add (.sin X) (.sin (.add X (c 1))) : E) == false
-- `x` outside a trig node is out of class even where the pullback would first meet an undefined
-- inverse (the class check comes first; TP-S8a)
#guard kind (tanRun (.add (.inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1))))) X)) ==
  "outOfClass"

/-! ## G41–G45: parameters (`FQ 1`: `a = c₀`, `b = c₁`) -/

abbrev F := ExprT (FQ 1)
def a : F := .cst (FQ.fvar 1 0)
def b : F := .cst (FQ.fvar 1 1)

#guard kind (tanRun (.sin (.add (.mul a .x) b))) == "integral"
#guard kind (tanRun (.inv (.add a (.cos .x)))) == "integral"
-- the zero multiple over `FQ 1` (review P4)
#guard kind (tanRun (.add (.sin (.mul a .x)) (.cos (.mul (.cst 0) .x)))) == "outOfClass"
-- an irrational ratio (`sin x + sin(a·x)`)
#guard kind (tanRun (.add (.sin .x) (.sin (.mul a .x)))) == "outOfClass"
-- a shift that is not the same multiple (`sin(a x) + sin(a x + b)`)
#guard kind (tanRun (.add (.sin (.mul a .x)) (.sin (.add (.mul a .x) b)))) == "outOfClass"

/-! ## Re-review L-1: `TanCompleteOn` is monotone in the scope (the fixed counterpart of the
re-review's `not_mono`) -/

theorem TanCompleteOn.mono {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    {S S' : ExprT K → Prop} {run : (e : ExprT K) → TanResult e} (hS : ∀ e, S' e → S e)
    (h : TanCompleteOn S run) : TanCompleteOn S' run where
  sound := h.sound
  total e hv hs := h.total e hv (hS e hs)
  refused_of_invalid := h.refused_of_invalid
  refused_meaning e why hr := by
    have hm := h.refused_meaning e why hr
    cases why with
    | outOfClass => exact fun hs => hm (hS e hs)
    | undefined => exact hm

/-- The re-review's `eU = 1/(sin² x + cos² x − 1)` (guard G-undef): the meaning of its
`undefined` refusal, for the smaller scope `InTanClass e ∧ e ≠ eU` of `not_mono`, no longer
mentions the scope, so the refusal's meaning no longer claims `S' eU`. -/
def eU : E := .inv (.add (.zpow (.sin X) 2) (.add (.zpow (.cos X) 2) (c (-1))))

example : TanRefuse.undefined.Meaning (fun e => InTanClass e ∧ e ≠ eU) eU ↔ ¬ TanValid eU :=
  Iff.rfl

#guard kind (tanRun eU) == "undefined"

end Risch.TanP.Tests
