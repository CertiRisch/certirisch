import Risch
/-!
# ADR 0076 option (a) draft (scratch, PROPOSED, not signed): QI-D8 `val0`, `AdmQ`, and the three amended statements.
-/
set_option autoImplicit false
noncomputable section
namespace Risch.Analytic.QI
open Filter Topology
open Risch Risch.Printed Risch.M2I Risch.Analytic Risch.S2 Risch.S2b
open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b
open scoped Differential

/-- **QI-D8 (proposed).** The value at `0` of a real-analytic-everywhere argument, when it is decided rational by
syntax: `x`, rationals and inverses of nonzero rationals, `+ × −`, nonnegative powers, and `exp`, `sin`, `cos` of arguments whose value at 0 is `0`.
`none` otherwise (a sufficient test only). -/
def val0 : DExpr → Option ℚ
  | .x => some 0
  | .rat q => some q
  | .add a b => do pure ((← val0 a) + (← val0 b))
  | .mul a b => do pure ((← val0 a) * (← val0 b))
  | .neg a => do pure (-(← val0 a))
  | .inv (.rat q) => if q ≠ 0 then some q⁻¹ else none
  | .zpow a k => if 0 ≤ k then do pure ((← val0 a) ^ k.toNat) else none
  | .exp a => if val0 a = some 0 then some 1 else none
  | .sin a => if val0 a = some 0 then some 0 else none
  | .cos a => if val0 a = some 0 then some 1 else none
  | _ => none

/-- **QI-D8 (proposed).** A3b's admissibility, decided by syntax: every trigonometric argument has a rational value at
`0` by `val0` (so it is entire on `ℝ` with a rational value at 0, and its germ `±ι·a` is in `cS s` at every `s`). -/
def AdmQ : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQ a && AdmQ b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQ a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (val0 a).isSome && AdmQ a
  | _ => false

/-! Sanity (`#guard`): the failing classes and their honest neighbours. -/
#guard !AdmQ (.cos (.log (.add (.mul (.rat 3) .x) (.rat 6))))        -- cos(log(3x+6)): value log 6
#guard !AdmQ (.sin (.log .x))                                        -- sin(log x): singular at 0
#guard !AdmQ (.sin (.mul .x (.log .x)))                              -- sin(x log x)
#guard !AdmQ (.sin (.exp (.add (.mul (.rat 3) .x) (.rat (-1)))))     -- sin(e^{3x−1}): value e⁻¹
#guard !AdmQ (.sin (.sin (.add .x (.rat 1))))                        -- sin(sin(x+1)): value sin 1
#guard !AdmQ (.sin (.tan .x))                                        -- tan: not decided (sufficient test only)
#guard AdmQ (.sin (.add .x (.rat 1)))                                -- sin(x+1): value 1
#guard AdmQ (.mul (.exp .x) (.sin (.exp .x)))                        -- eˣ·sin(eˣ)
#guard AdmQ (.sec (.add (.exp .x) (.rat (-1))))                      -- sec(eˣ − 1)
#guard AdmQ (.sin (.sin .x))                                         -- sin(sin x)
#guard AdmQ (.mul (.log (.sin .x)) (.exp (.sin .x)))                 -- log(sin x)·e^{sin x}: logs are real
#guard AdmQ (.inv (.add (.rat 5) (.mul (.rat 3) (.cos .x))))         -- 1/(5+3cos x)
#guard AdmQ (.mul (.exp .x) (.sin (.zpow .x 2)))                     -- eˣ·sin(x²)
#guard AdmQ (.sin (.mul .x (.inv (.rat 2))))                         -- sin(x/2)
#guard !AdmQ (.sin (.inv (.add .x (.rat 1))))                        -- sin(1/(x+1)): singular at −1
#guard !AdmQ (.sin (.inv (.rat 0)))                                  -- 0⁻¹ refused

/-- **QI-NV (option (a), proposed).** As signed, with `hadm`. -/
theorem runQ_khyps_exist (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
    (hr : runQ PE ιI pr e = .ran k' rc o h r)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D := by
  sorry

/-- **QI-NE (option (a), proposed).** As signed, with `hadm`. -/
theorem runQ_notElementary_on (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  sorry

/-- **QI-NV, the real reading (option (a), proposed).** As signed, with `hadm`. -/
theorem runQ_real_nonvacuous (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true)
    (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc))
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hdef : e.DefinedAt (fun _ => 0) r) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
      RealReadOn κ o.top c (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS := by
  sorry

end Risch.Analytic.QI
