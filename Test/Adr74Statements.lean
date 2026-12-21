import Risch.Display.Core

/-!
# ADR 0074's statements, part 1 (the display checker: `derivD`, `defCond`, the trig encoding, the reading)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their equations
(`rfl`, case by case). Negative controls: `scripts/test_adr74_statements.py`. Docstrings are not compared.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

/-! ## ADR 0074 part 1 -/

namespace Adr74Check

set_option linter.unusedVariables false

open Risch Risch.Printed Risch.Trig Risch.Trig.T0 Risch.Display

-- D-1 `derivD`
example : derivD .x = .rat 1 := rfl
example (q : ℚ) : derivD (.rat q) = .rat 0 := rfl
example (a : DExpr) : derivD (.floor a) = .rat 0 := rfl
example (a b : DExpr) : derivD (.add a b) = .add (derivD a) (derivD b) := rfl
example (c : ℚ) (a : DExpr) : derivD (.mul (.rat c) a) = .mul (.rat c) (derivD a) := rfl
example (a b : DExpr) : derivD (.mul (.add a b) a) = .add (.mul (derivD (.add a b)) a) (.mul (.add a b) (derivD a)) := rfl
example (a : DExpr) : derivD (.inv a) = .neg (.mul (derivD a) (.inv (.zpow a 2))) := rfl
example (a : DExpr) (k : ℤ) : derivD (.zpow a k) =
    if k = 0 then .rat 0 else .mul (.mul (.rat k) (.zpow a (k - 1))) (derivD a) := rfl
example (a : DExpr) (q : ℚ) : derivD (.rpow a q) = .mul (.mul (.rat q) (.rpow a (q - 1))) (derivD a) := rfl
example (a : DExpr) : derivD (.exp a) = .mul (.exp a) (derivD a) := rfl
example (a : DExpr) : derivD (.log (.abs a)) = .mul (derivD a) (.inv a) := rfl
example : derivD (.log .x) = .mul (derivD .x) (.inv .x) := rfl
example (a : DExpr) : derivD (.abs a) = .mul (.mul a (.inv (.abs a))) (derivD a) := rfl
example (a : DExpr) : derivD (.sin a) = .mul (.cos a) (derivD a) := rfl
example (a : DExpr) : derivD (.cos a) = .neg (.mul (.sin a) (derivD a)) := rfl
example (a : DExpr) : derivD (.tan a) = .mul (.zpow (.sec a) 2) (derivD a) := rfl
example (a : DExpr) : derivD (.cot a) = .neg (.mul (.zpow (.csc a) 2) (derivD a)) := rfl
example (a : DExpr) : derivD (.sec a) = .mul (.mul (.sec a) (.tan a)) (derivD a) := rfl
example (a : DExpr) : derivD (.csc a) = .neg (.mul (.mul (.csc a) (.cot a)) (derivD a)) := rfl
example (a : DExpr) : derivD (.arctan a) = .mul (derivD a) (.inv (.add (.rat 1) (.zpow a 2))) := rfl
example (a : DExpr) : derivD (.arcsin a) =
    .mul (derivD a) (.inv (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2))) := rfl

-- D-2 `Cond.Holds`, `defCond`
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.ne0 a) = (a.val env t ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.pos a) = (0 < a.val env t) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.cosNe0 a) = (Real.cos (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.sinNe0 a) = (Real.sin (a.val env t) ≠ 0) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.absLt1 a) = (|a.val env t| < 1) := rfl
example (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : Cond.Holds env t (.nonInt a) = (∀ n : ℤ, a.val env t ≠ n) := rfl
example (a : DExpr) : defCond (.inv a) = .ne0 a :: defCond a := rfl
example (a : DExpr) (k : ℤ) : defCond (.zpow a k) = (if k < 0 then [.ne0 a] else []) ++ defCond a := rfl
example (a : DExpr) : defCond (.log a) = .pos a :: defCond a := rfl
example (a : DExpr) (q : ℚ) : defCond (.rpow a q) = .pos a :: defCond a := rfl
example (a : DExpr) : defCond (.abs a) = .ne0 a :: defCond a := rfl
example (a : DExpr) : defCond (.tan a) = .cosNe0 a :: defCond a := rfl
example (a : DExpr) : defCond (.sec a) = .cosNe0 a :: defCond a := rfl
example (a : DExpr) : defCond (.cot a) = .sinNe0 a :: defCond a := rfl
example (a : DExpr) : defCond (.csc a) = .sinNe0 a :: defCond a := rfl
example (a : DExpr) : defCond (.arcsin a) = .absLt1 a :: defCond a := rfl
example (a : DExpr) : defCond (.floor a) = .nonInt a :: defCond a := rfl
example (a b : DExpr) : defCond (.mul a b) = defCond a ++ defCond b := rfl

-- D-3 the trig encoding
example (q r : ℚ) : sinE q r =
    (LvlK.x 0 ^ (r / q).num - LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹ := rfl
example (q r : ℚ) : cosE q r =
    (LvlK.x 0 ^ (r / q).num + LvlK.x 0 ^ (-(r / q).num)) * LvlK.const ((1 / 2 : ℚ) : QI) := rfl
example (q r : ℚ) : okMult q r = (r != 0 && (r / q).den == 1) := rfl
example (c : ℚ) (a : DExpr) : linX (.mul (.rat c) a) = (c * ·) <$> linX a := rfl
example (q c : ℚ) : encT q (.rat c) = some (LvlK.const (c : QI)) := rfl
example (q : ℚ) (a : DExpr) : encT q (.inv a) = (·⁻¹) <$> encT q a := rfl
example (q : ℚ) (a : DExpr) : encT q (.tan a) =
    (do let r ← linX a; if okMult q r then pure (sinE q r * (cosE q r)⁻¹) else none) := rfl
example (q : ℚ) (a : DExpr) : encT q (.sec a) =
    (do let r ← linX a; if okMult q r then pure (cosE q r)⁻¹ else none) := rfl
example (q : ℚ) : encT q .x = none := rfl
example (q : ℚ) : encT q .pi = none := rfl

-- D-5T the check
example (d : DForm) (fD : DExpr) : checkT d fD = (d.sums.isEmpty &&
    match chooseQ (trigMults (derivD d.main) ++ trigMults fD) with
    | none => false
    | some q =>
      match encT q (derivD d.main), encT q fD with
      | some u, some v => u == v
      | _, _ => false) := rfl

-- derivD_hasDerivAt
theorem derivD_hasDerivAt :
    ∀ (env : ℕ → ℝ) (t : ℝ) (a : DExpr) (h : CondsAt env t (defCond a)),
    HasDerivAt (fun s => a.val env s) ((derivD a).val env t) t :=
  @_root_.Risch.Display.derivD_hasDerivAt
example : type_of% @derivD_hasDerivAt = type_of% @_root_.Risch.Display.derivD_hasDerivAt := rfl
#same_binders derivD_hasDerivAt _root_.Risch.Display.derivD_hasDerivAt

-- encT_sound
theorem encT_sound :
    ∀ (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) {a : DExpr} {v : LvlK QI 0} (h : encT q a = some v) (t : ℝ)
    (hd : CondsAt env t (defCond a)),
    evalE q t v = (a.val env t : ℂ) :=
  @_root_.Risch.Display.encT_sound
example : type_of% @encT_sound = type_of% @_root_.Risch.Display.encT_sound := rfl
#same_binders encT_sound _root_.Risch.Display.encT_sound

-- checkT_antiderivOn
theorem checkT_antiderivOn :
    ∀ (env : ℕ → ℝ) {d : DForm} {fD : DExpr} (h : checkT d fD = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)),
    d.AntiderivOn env (fun t => fD.val env t) I :=
  @_root_.Risch.Display.checkT_antiderivOn
example : type_of% @checkT_antiderivOn = type_of% @_root_.Risch.Display.checkT_antiderivOn := rfl
#same_binders checkT_antiderivOn _root_.Risch.Display.checkT_antiderivOn

end Adr74Check
