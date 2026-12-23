import Risch.Analytic.QI.RealNV
import Risch.Display.Tower

/-!
# ADR 0076 §15 (b′): the anchor (frozen draft v1, for sign-off; 2026-12-23)

Option (a)'s `AdmQ` anchors A3b's domain at `0`: every trigonometric argument must have a rational value at `0`, and
every arctan argument the value `0`. (b′) moves the anchor to a rational `c`, **a checked witness**: the arguments'
values at `c` are computed by syntax (`valAt c`), and the statements hold for **any** `c` that passes, at every point
`s` **reachable from `c`**: the trigonometric, arctan and log arguments are defined along the segment between `c` and
`s` (`SegOK`). The whole integrand may be undefined at `c`.

At `c = 0` it reduces to today's `AdmQ` (`admQ_imp_at0`, `segOK_of_admQ`): no current answer gets a weaker claim.
-/

set_option autoImplicit false

namespace Risch.Analytic.QI

open Topology Filter
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.M2I Risch.Analytic
  Risch.Printed Risch.Trig Risch.Analytic.AC3 Risch.Analytic.A6b Risch.Analytic.AC1

/-! ## Definitions (for sign-off) -/

/-- **QI-D9 `valAt c`.** A rational value at `x = c`, decided by syntax: `val0` at `c`, with inverses of any nonzero
value, integer powers, `log` of an argument whose value is `1` (value `0`), and `exp`, `sin`, `cos`, `arctan` of an
argument whose value is `0`. Sufficient, not complete. -/
def valAt (c : ℚ) : DExpr → Option ℚ
  | .x => some c
  | .rat q => some q
  | .add a b => do pure ((← valAt c a) + (← valAt c b))
  | .mul a b => do pure ((← valAt c a) * (← valAt c b))
  | .neg a => do pure (-(← valAt c a))
  | .inv a => do let v ← valAt c a; if v ≠ 0 then some v⁻¹ else none
  | .zpow a k => do let v ← valAt c a; if 0 ≤ k ∨ v ≠ 0 then some (v ^ k) else none
  | .exp a => if valAt c a = some 0 then some 1 else none
  | .log a => if valAt c a = some 1 then some 0 else none
  | .sin a => if valAt c a = some 0 then some 0 else none
  | .cos a => if valAt c a = some 0 then some 1 else none
  | .arctan a => if valAt c a = some 0 then some 0 else none
  | _ => none

/-- **QI-D9 `AdmQAt c`.** Every trigonometric argument has a rational value at `c`, and every arctan argument the
value `0` (arctan of a nonzero rational is irrational). `AdmQ`'s recursion otherwise. -/
def AdmQAt (c : ℚ) : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQAt c a && AdmQAt c b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQAt c a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (valAt c a).isSome && AdmQAt c a
  | .arctan a => AdmQAt c a && valAt c a == some 0
  | _ => false

/-- The arguments whose germs `KHypsκ` reads at `s`: trigonometric, arctan and log arguments (with their own). -/
def segArgs : DExpr → List DExpr
  | .add a b | .mul a b => segArgs a ++ segArgs b
  | .neg a | .inv a | .zpow a _ | .exp a => segArgs a
  | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .arctan a => a :: segArgs a
  | _ => []

/-- **QI-D9 `SegOK c s e`** (reachability, a hypothesis): every trigonometric, arctan and log argument of `e` is defined
at every point of the segment between `c` and `s` (for a log argument `DefinedAt` asks a positive value). -/
def SegOK (c : ℚ) (s : ℝ) (e : DExpr) : Prop :=
  ∀ a ∈ segArgs e, ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t

/-- **QI-D9 the domain at an anchor.** A3b's `Cset` with the anchor `c` for `0`: germs at `r` whose imaginary part on
the reals near `r` continues analytically to the segment `[c, r]` with a rational value at `c`. -/
def ImAdmAt (c : ℚ) (r : ℝ) (u : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ u (Set.uIcc (c : ℝ) r) ∧ ∃ β : ℚ, u c = β

def CsetAt (c : ℚ) (r : ℝ) : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ u : ℝ → ℝ, ImAdmAt c r u ∧
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- `acDom` at the anchor (an `ExpDomain`: `exp` injective on `CsetAt c r`, by `Ec_injOn`'s proof with `c` for `0`). -/
def acDomAt (c : ℚ) (s : ℝ) : ExpDomain (s : ℂ) := sorry

/-! ## Statements (for sign-off) -/

/-- At `c = 0` the domain is A3b's. -/
theorem csetAt_zero (r : ℝ) : CsetAt 0 r = Cset r := by sorry

/-- **QI-D9's reduction:** `AdmQ` implies `AdmQAt 0`, and then every point is reachable from `0` (the arguments of an
`AdmQ` input are defined everywhere). So option (a)'s claims are among (b′)'s, with `c = 0`. -/
theorem admQ_imp_at0 (e : DExpr) (h : AdmQ e = true) : AdmQAt 0 e = true := by sorry
theorem segOK_of_admQ (e : DExpr) (h : AdmQ e = true) (s : ℝ) : SegOK 0 s e := by sorry

/-- **QI-NV′** (`runQ_khyps_exist` with the anchor): for any checked anchor `c` and any `s` reachable from `c` where
the input is defined, a domain exists (`acDomAt c s`, principal branches). -/
theorem runQ_khyps_exist_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (c : ℚ) (hc : AdmQAt c e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (r : RischResultK o.T o.top) (hr : runQ PE ιI pr e = .ran k' rc o h r) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1)
    (s : ℝ) (hseg : SegOK c s e) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D := by sorry

/-- **QI-NE′** (`runQ_notElementary_on` with the anchor): non-elementary on every set through a point reachable from a
checked anchor where the input is defined. -/
theorem runQ_notElementary_on_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hseg : SegOK c s e) (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by sorry

/-- **QI-NV′** (`runQ_real_nonvacuous` with the anchor). -/
theorem runQ_real_nonvacuous_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (cc : TowerIntegralCertK o.T o.top)
    (hcc : checkTowerIntegralK o.T o.top cc = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral cc hcc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hseg : SegOK c r e) (hdef : e.DefinedAt (fun _ => 0) r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
      RealReadOn κ o.top cc (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS := by sorry

end Risch.Analytic.QI

/-! ## checkQ with the anchor (the same change; Q3b-D2 and Q3b-S amended, for sign-off) -/

namespace Risch.Display
open Risch Risch.Printed Risch.M2I Risch.Analytic.QI

/-- **Q3b-W′.** The witness gains the anchor (`0` is today's). -/
structure CheckQW' where
  intFirst : Bool
  rc : RepCertK
  c : ℚ := 0

/-- **Q3b-D2′.** `checkQ` with `AdmQAt w.c` for `AdmQ`. -/
def checkQ' (d : DForm) (fD : DExpr) (w : CheckQW') : Bool :=
  d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&
    match lowerQ ιI (diffQ d fD w.intFirst) with
    | none => false
    | some k =>
      match repOfK k w.rc with
      | .ok o => decide (o.top = 0)
      | .error _ => false

/-- **Q3b-S′.** As Q3b-S, at the points of `I` reachable from the anchor. -/
theorem checkQ'_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {w : CheckQW'} (h : checkQ' d fD w = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      SegOK w.c t (diffQ d fD w.intFirst)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by sorry

end Risch.Display

