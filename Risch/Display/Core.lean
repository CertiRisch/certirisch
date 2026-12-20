import Risch.Printed.Semantics
import Risch.Trig.T0

/-!
# ADR 0074: proved displays, the checker's library core (frozen draft, for sign-off)

A printed answer `d : DForm` (ADR 0072's F1) is checked **exactly** against the integrand `fD : DExpr`: the symbolic
derivative of the display (`derivD`) and the integrand are encoded into a field where equality is decidable, and
compared. Where the check passes, the display is an antiderivative on every set where `defCond` holds (D-S3): the
display itself is the witness (rule 9c). Part 1 (trig): `ℚ(i)(E)`, `E = e^{iqx}`, the encoding of ADR 0075's T0.
Part 2 (radicals): `ℚ(x)[y]/(yⁿ − p)`, inverses as witnesses (`Risch/Display/Radical.lean`).

Definitions for sign-off: D-1 `derivD`, D-2 `Cond`, `Cond.Holds`, `defCond`, D-3 `linX`, `trigMults`, `encT`, D-5T
`checkT`, and the evaluation `evalE` used by D-S2T. Statements: D-S1 `derivD_hasDerivAt`, D-S2T `encT_sound`, D-S3T
`checkT_antiderivOn`.
-/

namespace Risch.Display

open Risch Risch.Printed Risch.Trig Risch.Trig.T0

/-! ## D-1: the symbolic derivative -/

/-- **D-1.** The derivative of a printed formula in `x` (parameters and constants have derivative `0`). The chain rule
throughout, with `(c·a)′ = c·a′` for a rational `c` (no `0·x` term is left); `log |a|` is differentiated as `a′/a` (where `a ≠ 0`), so no `abs` is left; `zpow a 0` has derivative
`0` (no `a⁻¹` appears); `floor` has derivative `0` (off its jumps, `defCond`). -/
def derivD : DExpr → DExpr
  | .x => .rat 1
  | .param _ | .rat _ | .pi | .algRoot _ _ | .floor _ => .rat 0
  | .add a b => .add (derivD a) (derivD b)
  | .mul (.rat c) a => .mul (.rat c) (derivD a)
  | .mul a b => .add (.mul (derivD a) b) (.mul a (derivD b))
  | .neg a => .neg (derivD a)
  | .inv a => .neg (.mul (derivD a) (.inv (.zpow a 2)))
  | .zpow a k => if k = 0 then .rat 0 else .mul (.mul (.rat k) (.zpow a (k - 1))) (derivD a)
  | .rpow a q => .mul (.mul (.rat q) (.rpow a (q - 1))) (derivD a)
  | .exp a => .mul (.exp a) (derivD a)
  | .log (.abs a) => .mul (derivD a) (.inv a)
  | .log a => .mul (derivD a) (.inv a)
  | .abs a => .mul (.mul a (.inv (.abs a))) (derivD a)
  | .sin a => .mul (.cos a) (derivD a)
  | .cos a => .neg (.mul (.sin a) (derivD a))
  | .tan a => .mul (.zpow (.sec a) 2) (derivD a)
  | .cot a => .neg (.mul (.zpow (.csc a) 2) (derivD a))
  | .sec a => .mul (.mul (.sec a) (.tan a)) (derivD a)
  | .csc a => .neg (.mul (.mul (.csc a) (.cot a)) (derivD a))
  | .sinh a => .mul (.cosh a) (derivD a)
  | .cosh a => .mul (.sinh a) (derivD a)
  | .tanh a => .mul (.zpow (.sech a) 2) (derivD a)
  | .coth a => .neg (.mul (.zpow (.csch a) 2) (derivD a))
  | .sech a => .neg (.mul (.mul (.sech a) (.tanh a)) (derivD a))
  | .csch a => .neg (.mul (.mul (.csch a) (.coth a)) (derivD a))
  | .arctan a => .mul (derivD a) (.inv (.add (.rat 1) (.zpow a 2)))
  | .arcsin a => .mul (derivD a) (.inv (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2)))

/-! ## D-2: where the display is defined and differentiable -/

/-- **D-2.** One condition at a point. -/
inductive Cond where
  | ne0 (a : DExpr)
  | pos (a : DExpr)
  | cosNe0 (a : DExpr)
  | sinNe0 (a : DExpr)
  | absLt1 (a : DExpr)
  | nonInt (a : DExpr)
  | rootOK (P : Polynomial ℚ) (k : ℕ)
  /-- an element of `ℚ(x)` the encoding introduces (part 2's witnesses): its reduced denominator is nonzero -/
  | denNe0 (c : Lvl 0)

/-- **D-2.** What a condition says at `t`. -/
def Cond.Holds (env : ℕ → ℝ) (t : ℝ) : Cond → Prop
  | .ne0 a => a.val env t ≠ 0
  | .pos a => 0 < a.val env t
  | .cosNe0 a => Real.cos (a.val env t) ≠ 0
  | .sinNe0 a => Real.sin (a.val env t) ≠ 0
  | .absLt1 a => |a.val env t| < 1
  | .nonInt a => ∀ n : ℤ, a.val env t ≠ n
  | .rootOK P k => P ≠ 0 ∧ k < (realRoots P).length
  | .denNe0 c => ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0

/-- **D-2.** The conditions of a formula, from every subterm: a divisor (and a negative power's base) nonzero; a `log`'s
and a rational power's base positive; an `abs`'s argument nonzero (`|·|` is not differentiable at `0`); `tan`, `sec`
off the zeros of `cos`, `cot`, `csc` off those of `sin`; `coth`, `csch` off `0`; `arcsin` on `(−1, 1)`; a `floor`'s
argument off the integers (its jumps); an `algRoot`'s root exists. Every denominator the encodings introduce is one of
these: `tan`'s and `sec`'s `cos`, `cot`'s and `csc`'s `sin`, and the formula's own divisors (D-S2's proof: the reduced
form's denominator divides their product). -/
def defCond : DExpr → List Cond
  | .x | .param _ | .rat _ | .pi => []
  | .algRoot P k => [.rootOK P k]
  | .add a b | .mul a b => defCond a ++ defCond b
  | .neg a | .exp a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a => defCond a
  | .inv a => .ne0 a :: defCond a
  | .zpow a k => (if k < 0 then [.ne0 a] else []) ++ defCond a
  | .rpow a _ | .log a => .pos a :: defCond a
  | .abs a => .ne0 a :: defCond a
  | .tan a | .sec a => .cosNe0 a :: defCond a
  | .cot a | .csc a => .sinNe0 a :: defCond a
  | .coth a | .csch a => .ne0 a :: defCond a
  | .arcsin a => .absLt1 a :: defCond a
  | .floor a => .nonInt a :: defCond a

/-- Every condition holds at `t`. -/
def CondsAt (env : ℕ → ℝ) (t : ℝ) (cs : List Cond) : Prop := ∀ c ∈ cs, c.Holds env t

/-! ## D-3: the trig encoding into `ℚ(i)(E)`, `E = e^{iqx}` -/

/-- **D-3.** A linear argument `r·x` (`r ∈ ℚ`): its `r`. -/
def linX : DExpr → Option ℚ
  | .x => some 1
  | .mul (.rat c) a => (c * ·) <$> linX a
  | .mul a (.rat c) => (· * c) <$> linX a
  | .neg a => (- ·) <$> linX a
  | .add a b => do pure ((← linX a) + (← linX b))
  | _ => none

/-- **D-3.** The multiples `r` of the trig functions' arguments. -/
def trigMults : DExpr → List ℚ
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (linX a).toList ++ trigMults a
  | .add a b | .mul a b => trigMults a ++ trigMults b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sinh a | .cosh a | .tanh a | .coth a
  | .sech a | .csch a | .arctan a | .arcsin a | .floor a => trigMults a
  | _ => []

/-- `sin(rx)` in `ℚ(i)(E)`: `(E^k − E^{−k})/(2i)`, `k = r/q` (computable; ADR 0075's `sinV`). -/
def sinE (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num - LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹
/-- `cos(rx)`: `(E^k + E^{−k})/2` (ADR 0075's `cosV`). -/
def cosE (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num + LvlK.x 0 ^ (-(r / q).num)) * LvlK.const ((1 / 2 : ℚ) : QI)

theorem sinE_eq (q r : ℚ) : sinE q r = sinV q r := rfl
theorem cosE_eq (q r : ℚ) : cosE q r = cosV q r := rfl

/-- `r/q ∈ ℤ` and `r ≠ 0`: the multiple `r` is a nonzero integer multiple of `q`. -/
def okMult (q r : ℚ) : Bool := r != 0 && (r / q).den == 1

/-- **D-3.** The encoding into `ℚ(i)(E)` (`sinE`, `cosE`: ADR 0075's `sinV`, `cosV`): rational constants, `+ · − ⁻¹`, integer powers,
and the six trig functions of `r·x` (`r/q ∈ ℤ`, `r ≠ 0`); `none` otherwise (`x` outside a trig function, `exp`, `log`,
`abs`, `rpow`, `π`, parameters, …). -/
def encT (q : ℚ) : DExpr → Option (LvlK QI 0)
  | .rat c => some (LvlK.const (c : QI))
  | .add a b => do pure ((← encT q a) + (← encT q b))
  | .mul a b => do pure ((← encT q a) * (← encT q b))
  | .neg a => (- ·) <$> encT q a
  | .inv a => (·⁻¹) <$> encT q a
  | .zpow a k => (· ^ k) <$> encT q a
  | .sin a => do let r ← linX a; if okMult q r then pure (sinE q r) else none
  | .cos a => do let r ← linX a; if okMult q r then pure (cosE q r) else none
  | .tan a => do let r ← linX a; if okMult q r then pure (sinE q r * (cosE q r)⁻¹) else none
  | .cot a => do let r ← linX a; if okMult q r then pure (cosE q r * (sinE q r)⁻¹) else none
  | .sec a => do let r ← linX a; if okMult q r then pure (cosE q r)⁻¹ else none
  | .csc a => do let r ← linX a; if okMult q r then pure (sinE q r)⁻¹ else none
  | _ => none

/-! ## D-5T: the check -/

/-- **D-5T.** The trig check: no root sums, and the display's derivative and the integrand have the same encoding, with
`q` the gcd of their multiples (ADR 0022's `chooseQ`). -/
def checkT (d : DForm) (fD : DExpr) : Bool :=
  d.sums.isEmpty &&
    match chooseQ (trigMults (derivD d.main) ++ trigMults fD) with
    | none => false
    | some q =>
      match encT q (derivD d.main), encT q fD with
      | some u, some v => u == v
      | _, _ => false

/-! ## The evaluation at a point -/

/-- `i ↦ i`: `ℚ(i) → ℂ`. -/
noncomputable def σI : QI →+* ℂ :=
  (QF.liftF (A := ℂ) Complex.I (by simp)).toRingHom

/-- The value of `c ∈ ℚ(i)(E)` at `E = e^{iqt}`: its reduced numerator over its reduced denominator. -/
noncomputable def evalE (q t : ℝ) (c : LvlK QI 0) : ℂ :=
  let E := Complex.exp (Complex.I * (q * t))
  ((show Frac QI from c).1.num : Polynomial QI).eval₂ σI E / ((show Frac QI from c).1.den : Polynomial QI).eval₂ σI E

/-! ## Statements -/

/-- **D-S1.** Where every condition of `a` holds, `a` is differentiable with derivative `derivD a`. -/
theorem derivD_hasDerivAt (env : ℕ → ℝ) (t : ℝ) (a : DExpr) (h : CondsAt env t (defCond a)) :
    HasDerivAt (fun s => a.val env s) ((derivD a).val env t) t := by
  sorry

/-- **D-S2T.** Where every condition of `a` holds, its encoding's value at `E = e^{iqt}` is `a`'s value. -/
theorem encT_sound (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) {a : DExpr} {v : LvlK QI 0} (h : encT q a = some v) (t : ℝ)
    (hd : CondsAt env t (defCond a)) : evalE q t v = (a.val env t : ℂ) := by
  sorry

/-- **D-S3T, the reading.** If the trig check passes, the display is an antiderivative of the integrand on every set
where the conditions of the display and of the integrand hold. -/
theorem checkT_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} (h : checkT d fD = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  sorry

end Risch.Display
