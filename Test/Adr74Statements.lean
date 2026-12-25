import Risch.Display.Radical
import Risch.Display.Curve
import Risch.Display.CurvePoint
import Tool.CurvePoint

/-!
# ADR 0074's statements (the display checker: `derivD`, `defCond`, the trig and radical encodings, the readings)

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


/-! ## ADR 0074 part 2 (radicals) -/

-- D-4 `RElt` and its operations
example (v : RElt) (i : ℕ) : v.coef i = v.getD i 0 := rfl
example (v w : RElt) : RElt.add v w = (List.range (max v.length w.length)).map fun i => v.coef i + w.coef i := rfl
example (v : RElt) : RElt.neg v = v.map (- ·) := rfl
example (n : ℕ) (p : Lvl 0) (v w : RElt) : RElt.mul n p v w =
    (List.range n).map fun k =>
      ((List.range n).map fun i => ((List.range n).map fun j =>
        if (i + j) % n = k then v.coef i * w.coef j * (if n ≤ i + j then p else 1) else 0).sum).sum := rfl
example (n : ℕ) (p : Lvl 0) (v : RElt) : RElt.pow n p v 0 = [1] := rfl
example (n m : ℕ) (p : Lvl 0) (v : RElt) : RElt.pow n p v (m + 1) = RElt.mul n p (RElt.pow n p v m) v := rfl
example (n : ℕ) (v w : RElt) : RElt.eqR n v w = (List.range n).all fun i => v.coef i == w.coef i := rfl
example (n : ℕ) (v : RElt) : RElt.yFree n v = (List.range n).all fun i => i == 0 || v.coef i == 0 := rfl

-- D-4 `encQ`
example : encQ .x = some (Lvl.x 0) := rfl
example (c : ℚ) : encQ (.rat c) = some (c : Lvl 0) := rfl
example (a b : DExpr) : encQ (.add a b) = (do pure ((← encQ a) + (← encQ b))) := rfl
example (a b : DExpr) : encQ (.mul a b) = (do pure ((← encQ a) * (← encQ b))) := rfl
example (a : DExpr) : encQ (.neg a) = (- ·) <$> encQ a := rfl
example (a : DExpr) : encQ (.inv a) = (·⁻¹) <$> encQ a := rfl
example (a : DExpr) (k : ℤ) : encQ (.zpow a k) = (· ^ k) <$> encQ a := rfl
example (a : DExpr) (q : ℚ) : encQ (.rpow a q) = none := rfl
example (a : DExpr) : encQ (.exp a) = none := rfl

-- D-4 `radOf`
example (a : DExpr) (q : ℚ) : radOf (.rpow a q) = if q.den ≠ 1 then (encQ a).map (·, q.den) else radOf a := rfl
example (a b : DExpr) : radOf (.add a b) = (radOf a).orElse fun _ => radOf b := rfl
example (a b : DExpr) : radOf (.mul a b) = (radOf a).orElse fun _ => radOf b := rfl
example (a : DExpr) : radOf (.log a) = radOf a := rfl
example (a : DExpr) : radOf (.sin a) = none := rfl
example : radOf .x = none := rfl

-- D-4 `encR`
example (n : ℕ) (p : Lvl 0) (wit : List RElt) : encR n p wit .x = some [Lvl.x 0] := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (c : ℚ) : encR n p wit (.rat c) = some [(c : Lvl 0)] := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a b : DExpr) :
    encR n p wit (.add a b) = (do pure (RElt.add (← encR n p wit a) (← encR n p wit b))) := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a b : DExpr) :
    encR n p wit (.mul a b) = (do pure (RElt.mul n p (← encR n p wit a) (← encR n p wit b))) := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a : DExpr) : encR n p wit (.neg a) = RElt.neg <$> encR n p wit a := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a : DExpr) : encR n p wit (.inv a) = (do
      let u ← encR n p wit a
      if RElt.yFree n u then pure [(u.coef 0)⁻¹]
      else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]) := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a : DExpr) (k : ℤ) : encR n p wit (.zpow a k) = (do
      let u ← encR n p wit a
      if 0 ≤ k then pure (RElt.pow n p u k.toNat)
      else
        let v ← if RElt.yFree n u then some [(u.coef 0)⁻¹] else wit.find? fun v => RElt.eqR n (RElt.mul n p u v) [1]
        pure (RElt.pow n p v (-k).toNat)) := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a : DExpr) (q : ℚ) : encR n p wit (.rpow a q) = (do
      let c ← encQ a
      if c = p ∧ (q * n).den = 1 then
        let m := (q * n).num
        pure ((List.range (m % n).toNat).map (fun _ => (0 : Lvl 0)) ++ [p ^ (m / n)])
      else if q.den = 1 then pure [c ^ q.num] else none) := rfl
example (n : ℕ) (p : Lvl 0) (wit : List RElt) (a : DExpr) : encR n p wit (.exp a) = none := rfl

-- D-4 `witConds`, D-2 `denNe0`
example (wit : List RElt) : witConds wit = wit.flatMap fun v => v.map Cond.denNe0 := rfl
example (env : ℕ → ℝ) (t : ℝ) (c : Lvl 0) : Cond.Holds env t (.denNe0 c) =
    (((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0) := rfl

-- D-5R the check
example (d : DForm) (fD : DExpr) (wit : List RElt) : checkR d fD wit = (d.sums.isEmpty &&
    match (radOf (derivD d.main)).orElse fun _ => radOf fD with
    | none => false
    | some (p, n) =>
      decide (2 ≤ n) && decide (p ≠ 0) &&
      match encR n p wit (derivD d.main), encR n p wit fD with
      | some u, some v => RElt.eqR n u v
      | _, _ => false) := rfl

-- the evaluations
example (c : Lvl 0) (t : ℝ) : evalQ c t =
    ((show Frac ℚ from c).1.num : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t /
      ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t := rfl
example (n : ℕ) (p : Lvl 0) (t : ℝ) (v : RElt) : evalR n p t v =
    ((List.range n).map fun i => evalQ (v.coef i) t * Real.rpow (evalQ p t) ((1 : ℝ) / n) ^ i).sum := rfl

-- encR_sound
theorem encR_sound :
    ∀ (env : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {p : Lvl 0} {wit : List RElt} {a : DExpr} {v : RElt}
    (h : encR n p wit a = some v) (t : ℝ) (hd : CondsAt env t (defCond a)) (hw : CondsAt env t (witConds wit))
    (hp : 0 < evalQ p t) (hpd : Cond.Holds env t (.denNe0 p)),
    evalR n p t v = a.val env t :=
  @_root_.Risch.Display.encR_sound
example : type_of% @encR_sound = type_of% @_root_.Risch.Display.encR_sound := rfl
#same_binders encR_sound _root_.Risch.Display.encR_sound

-- checkR_antiderivOn
theorem checkR_antiderivOn :
    ∀ (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {wit : List RElt} (h : checkR d fD wit = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      CondsAt env t (witConds wit)),
    d.AntiderivOn env (fun t => fD.val env t) I :=
  @_root_.Risch.Display.checkR_antiderivOn
example : type_of% @checkR_antiderivOn = type_of% @_root_.Risch.Display.checkR_antiderivOn := rfl
#same_binders checkR_antiderivOn _root_.Risch.Display.checkR_antiderivOn

end Adr74Check

/-! ## ADR 0074 §17.4: the curve variable's meaning and `checkC` (signed 2026-12-23, with amendment (A)) -/

namespace Adr74CurveCheck

set_option linter.unusedVariables false

open Risch Risch.Printed Risch.Display Risch.Display.Curve

-- D-Y1 `CurveQ` and its evaluations
example : type_of% @CurveQ.mk = (List (Lvl 0) → CurveQ) := rfl
example (C : CurveQ) (t u : ℝ) : C.ev t u = ∑ i : Fin C.F.length, evalQ (C.F.get i) t * u ^ (i : ℕ) := rfl
example (C : CurveQ) (t u : ℝ) : C.evx t u =
    ∑ i : Fin C.F.length, evalQ ((Risch.TowerK.base : Risch.TowerK ℚ 0).D (C.F.get i)) t * u ^ (i : ℕ) := rfl
example (C : CurveQ) (t u : ℝ) : C.evy t u = ∑ i : Fin C.F.length, (i : ℝ) * evalQ (C.F.get i) t * u ^ ((i : ℕ) - 1) :=
  rfl

-- D-Y2 `IsBranch`, with the fifth condition (amendment (A))
example (C : CurveQ) (I : Set ℝ) (yb : ℝ → ℝ) : IsBranch C I yb =
    (IsOpen I ∧ ContinuousOn yb I ∧ (∀ t ∈ I, C.ev t (yb t) = 0 ∧ C.evy t (yb t) ≠ 0) ∧
      ∀ t ∈ I, ∀ c ∈ C.F, ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0) := rfl

-- the implicit derivative
theorem IsBranch.hasDerivAt :
    ∀ {C : CurveQ} {I : Set ℝ} {yb : ℝ → ℝ} (h : IsBranch C I yb) {t : ℝ} (ht : t ∈ I),
    HasDerivAt yb (-(C.evx t (yb t)) / C.evy t (yb t)) t :=
  @_root_.Risch.Printed.IsBranch.hasDerivAt
example : type_of% @IsBranch.hasDerivAt = type_of% @_root_.Risch.Printed.IsBranch.hasDerivAt := rfl
#same_binders IsBranch.hasDerivAt _root_.Risch.Printed.IsBranch.hasDerivAt

-- D-Y3 `valY`, D-Y4 `DefinedAtY`, `hasY` (the cases `.y` changes, and samples of the rest)
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : DExpr.valY env yb t .y = yb t := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : DExpr.valY env yb t .x = t := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) : DExpr.valY env yb t (.inv a) = (DExpr.valY env yb t a)⁻¹ := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) :
    DExpr.valY env yb t (.log a) = Real.log (DExpr.valY env yb t a) := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) :
    DExpr.valY env yb t (.arccos a) = Real.arccos (DExpr.valY env yb t a) := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : DExpr.DefinedAtY env yb t .y = True := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) :
    DExpr.DefinedAtY env yb t (.inv a) = (DExpr.DefinedAtY env yb t a ∧ DExpr.valY env yb t a ≠ 0) := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) :
    DExpr.DefinedAtY env yb t (.log a) = (DExpr.DefinedAtY env yb t a ∧ 0 < DExpr.valY env yb t a) := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) :
    DExpr.DefinedAtY env yb t (.arccos a) = (DExpr.DefinedAtY env yb t a ∧ |DExpr.valY env yb t a| < 1) := rfl
example : DExpr.hasY .y = true := rfl
example : DExpr.hasY .x = false := rfl
example (a b : DExpr) : DExpr.hasY (.add a b) = (DExpr.hasY a || DExpr.hasY b) := rfl

-- agreement on a y-free formula
theorem DExpr.valY_eq_val :
    ∀ (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ), ∀ a : DExpr, a.hasY = false → a.valY env yb t = a.val env t :=
  @_root_.Risch.Printed.DExpr.valY_eq_val
example : type_of% @DExpr.valY_eq_val = type_of% @_root_.Risch.Printed.DExpr.valY_eq_val := rfl
#same_binders DExpr.valY_eq_val _root_.Risch.Printed.DExpr.valY_eq_val
theorem DExpr.definedAtY_iff :
    ∀ (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ),
    ∀ a : DExpr, a.hasY = false → (a.DefinedAtY env yb t ↔ a.DefinedAt env t) :=
  @_root_.Risch.Printed.DExpr.definedAtY_iff
example : type_of% @DExpr.definedAtY_iff = type_of% @_root_.Risch.Printed.DExpr.definedAtY_iff := rfl
#same_binders DExpr.definedAtY_iff _root_.Risch.Printed.DExpr.definedAtY_iff

-- D-Y5 the readings
example (env : ℕ → ℝ) (C : CurveQ) (d : DForm) (fD : DExpr) (I : Set ℝ) : d.AntiderivOnY env C fD I =
    (d.sums = [] ∧ ∀ yb, IsBranch C I yb → ∀ t ∈ I,
      d.main.DefinedAtY env yb t ∧ HasDerivAt (fun s => d.main.valY env yb s) (fD.valY env yb t) t) := rfl
example (env : ℕ → ℝ) (d : DForm) (fD : DExpr) (I : Set ℝ) (yb : ℝ → ℝ) : d.AntiderivAlongY env fD I yb =
    (d.sums = [] ∧ ∀ t ∈ I,
      d.main.DefinedAtY env yb t ∧ HasDerivAt (fun s => d.main.valY env yb s) (fD.valY env yb t) t) := rfl

-- non-vacuity: y² = x, yb = √t on (0, ∞)
theorem isBranch_sqrt : IsBranch ⟨[-(Risch.LvlK.x 0), 0, 1]⟩ (Set.Ioi 0) Real.sqrt :=
  @_root_.Risch.Printed.isBranch_sqrt
example : type_of% @isBranch_sqrt = type_of% @_root_.Risch.Printed.isBranch_sqrt := rfl

-- the checker and its conditions
example (d : DForm) (fD : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : checkC d fD C W wit =
    (d.sums.isEmpty && 1 ≤ C.n && C.lead != 0 && C.polyCoeffs && eqC C (mulC C (reduce C C.Fy) W) [1] &&
      match encC C wit d.main, encC C wit fD with
      | some v, some f => eqC C (derivC C W v) f
      | _, _ => false) := rfl
example (d : DForm) (fD : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : condsC d fD C W wit =
    defCondY d.main ++ defCondY fD ++ witConds (W :: wit) ++ C.F.map Cond.denNe0 ++ [.denNe0 C.lead⁻¹] := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (a : DExpr) : Cond.HoldsY env yb t (.ne0 a) = (a.valY env yb t ≠ 0) := rfl
example (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) (c : Lvl 0) : Cond.HoldsY env yb t (.denNe0 c) =
    (((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0) := rfl
example : defCondY .y = [] := rfl
example (a : DExpr) : defCondY (.inv a) = .ne0 a :: defCondY a := rfl
example (a : DExpr) : defCondY (.log a) = .pos a :: defCondY a := rfl

-- D-YS
theorem checkC_antiderivAlongY :
    ∀ (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {C : CurveC} {W : RElt}
    {wit : List RElt} (h : checkC d fD C W wit = true) {I : Set ℝ} {yb : ℝ → ℝ} (hb : IsBranch C I yb)
    (hI : ∀ t ∈ I, ∀ c ∈ condsC d fD C W wit, Cond.HoldsY env yb t c),
    d.AntiderivAlongY env fD I yb :=
  @_root_.Risch.Display.Curve.checkC_antiderivAlongY
example : type_of% @checkC_antiderivAlongY = type_of% @_root_.Risch.Display.Curve.checkC_antiderivAlongY := rfl
#same_binders checkC_antiderivAlongY _root_.Risch.Display.Curve.checkC_antiderivAlongY

-- the point check (Preview.4; signed 2026-12-25): `y₀` for `y`, exact values at `x₀`, `branchAt`
example (y₀ : ℚ) : Curve.atY y₀ .y = .rat y₀ := rfl
example (y₀ : ℚ) : Curve.atY y₀ .x = .x := rfl
example (y₀ : ℚ) (a b : DExpr) : Curve.atY y₀ (.mul a b) = .mul (Curve.atY y₀ a) (Curve.atY y₀ b) := rfl
example (y₀ : ℚ) (a : DExpr) : Curve.atY y₀ (.log a) = .log (Curve.atY y₀ a) := rfl
example (y₀ : ℚ) (a : DExpr) : Curve.Cond.atY y₀ (.ne0 a) = .ne0 (Curve.atY y₀ a) := rfl
example (y₀ : ℚ) (a : DExpr) : Curve.Cond.atY y₀ (.pos a) = .pos (Curve.atY y₀ a) := rfl
example (y₀ : ℚ) (c : Lvl 0) : Curve.Cond.atY y₀ (.denNe0 c) = .denNe0 c := rfl
example (c : Lvl 0) (x₀ : ℚ) : denQ c x₀ = (show Frac ℚ from c).1.den.eval x₀ := rfl
example (c : Lvl 0) (x₀ : ℚ) : valQ c x₀ = (show Frac ℚ from c).1.num.eval x₀ / denQ c x₀ := rfl
example (C : CurveQ) (x₀ y₀ : ℚ) (d f : DExpr) : branchAt C x₀ y₀ d f =
    (C.F.all (fun c => denQ c x₀ != 0) &&
      (∑ i : Fin C.F.length, valQ (C.F.get i) x₀ * y₀ ^ (i : ℕ)) == 0 &&
      (∑ i : Fin C.F.length, (i : ℚ) * valQ (C.F.get i) x₀ * y₀ ^ ((i : ℕ) - 1)) != 0 &&
      Atoms.parLt 0 d && Atoms.parLt 0 f &&
      (defCondY d ++ defCondY f).all fun c => Atoms.condAt x₀ [] (Curve.Cond.atY y₀ c)) := rfl

-- a real branch through a checked point
theorem branchAt_sound :
    ∀ {C : CurveQ} {x₀ y₀ : ℚ} {d f : DExpr} (h : branchAt C x₀ y₀ d f = true),
    ∃ p q : ℝ, p < x₀ ∧ x₀ < q ∧ ∃ yb : ℝ → ℝ, IsBranch C (Set.Ioo p q) yb ∧ yb x₀ = y₀ ∧
      ∀ t ∈ Set.Ioo p q, (∀ c ∈ defCondY d, Cond.HoldsY (Atoms.penv []) yb t c) ∧
        ∀ c ∈ defCondY f, Cond.HoldsY (Atoms.penv []) yb t c :=
  @_root_.Risch.Display.Curve.branchAt_sound
example : type_of% @branchAt_sound = type_of% @_root_.Risch.Display.Curve.branchAt_sound := rfl
#same_binders branchAt_sound _root_.Risch.Display.Curve.branchAt_sound

-- the tool's two checks together (`Tool/`, outside the axiom audit: its axioms are pinned here)
example (d : DForm) (f : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : Risch.Tool.Proved.byC d f C W wit =
    (checkC d f C W wit && (Risch.Tool.Proved.condPolys C W wit).all Risch.Tool.Proved.nzAll) := rfl
example : type_of% @_root_.Risch.Tool.Proved.byC_branch =
    (∀ {m f : DExpr} {C : CurveC} {W : RElt} {wit : List RElt} {x₀ y₀ : ℚ}
      (h : Risch.Tool.Proved.byC ⟨m, []⟩ f C W wit = true) (hp : branchAt C x₀ y₀ m f = true),
      ∃ p q : ℝ, p < x₀ ∧ x₀ < q ∧ ∃ yb : ℝ → ℝ, IsBranch C (Set.Ioo p q) yb ∧ yb x₀ = y₀ ∧
        (∀ t ∈ Set.Ioo p q, (∀ c ∈ defCondY m, Cond.HoldsY (Atoms.penv []) yb t c) ∧
          ∀ c ∈ defCondY f, Cond.HoldsY (Atoms.penv []) yb t c) ∧
        DForm.AntiderivAlongY (Atoms.penv []) ⟨m, []⟩ f (Set.Ioo p q) yb) := rfl
/-- info: 'Risch.Tool.Proved.byC_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms _root_.Risch.Tool.Proved.byC_branch

end Adr74CurveCheck
