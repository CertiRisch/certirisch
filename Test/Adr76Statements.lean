import Risch.Analytic.QI.Lower
import Risch.Analytic.QI.RealFormK
import Risch.Analytic.QI.Route
import Risch.Analytic.QI.RealNV
import Risch.Analytic.QI.SegCheck
import Risch.Analytic.QI.ArcAffine
import Risch.Display.Tower

/-!
# ADR 0076's statements (the ℚ(i) transcendental path)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their equations
(recursive ones case by case; the structure `KHypsκ` by its constructor). Negative controls:
`scripts/test_adr76_statements.py`. Docstrings are not compared.

Q1: QI-D0–D2, QI-D6, QI-D7; QI-KB, QI-L1, QI-L, QI-CJ and the bridge `cvalκ_σC`. Q2: QI-D3–D5 (v2); QI-RB, QI-T,
QI-I, QI-NEg, QI-RE, QI-R; option (a) (ADR 0076 §7, signed 2026-12-22): QI-D8 (`val0`, `AdmQ`), QI-NV
(`runQ_khyps_exist`, `runQ_real_nonvacuous`) and QI-NE (`runQ_notElementary_on`), each with `hadm`. §13 (signed
2026-12-23): `arctan` in QI-D1/D2/D8 (`atanQ`). Q3b (§11, signed
2026-12-22): Q3b-D1 `diffQ`, Q3b-W `CheckQW`, Q3b-D2 `checkQ`, Q3b-S `checkQ_antiderivOn`.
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

/-! ## ADR 0076 -/

namespace Adr76Check

set_option linter.unusedVariables false

open Filter Topology
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.M2I Risch.Analytic Risch.Printed
open Risch.Trig
open Risch.Analytic.QI Risch.Analytic.AC3 Risch.Analytic.A6b Risch.Analytic.AC1
open scoped Differential

/-! ### QI-D0 -/

-- mi
example : mi = ofList [1, 0, 1] := rfl
-- Pi
example : Pi = nfParams mi mid := rfl
-- KI
example : KI = NF Pi := rfl
-- ιI
example : ιI = NF.gen := rfl
-- PE
example : PE = RunParamsE.dyn (rootSystemNF Pi).toRootFinder := rfl

/-! ### QI-D1 `InQI` (every constructor) -/

example : InQI .x = true := rfl
example (q : ℚ) : InQI (.rat q) = true := rfl
example (a b : DExpr) : InQI (.add a b) = (InQI a && InQI b) := rfl
example (a b : DExpr) : InQI (.mul a b) = (InQI a && InQI b) := rfl
example (a : DExpr) : InQI (.neg a) = InQI a := rfl
example (a : DExpr) : InQI (.inv a) = InQI a := rfl
example (a : DExpr) (k : ℤ) : InQI (.zpow a k) = InQI a := rfl
example (a : DExpr) : InQI (.exp a) = InQI a := rfl
example (a : DExpr) : InQI (.log a) = InQI a := rfl
example (a : DExpr) : InQI (.sin a) = InQI a := rfl
example (a : DExpr) : InQI (.cos a) = InQI a := rfl
example (a : DExpr) : InQI (.tan a) = InQI a := rfl
example (a : DExpr) : InQI (.cot a) = InQI a := rfl
example (a : DExpr) : InQI (.sec a) = InQI a := rfl
example (a : DExpr) : InQI (.csc a) = InQI a := rfl
example (i : ℕ) : InQI (.param i) = false := rfl
example : InQI .pi = false := rfl
example (a : DExpr) (q : ℚ) : InQI (.rpow a q) = false := rfl
example (a : DExpr) : InQI (.abs a) = false := rfl
example (a : DExpr) : InQI (.sinh a) = false := rfl
example (a : DExpr) : InQI (.cosh a) = false := rfl
example (a : DExpr) : InQI (.tanh a) = false := rfl
example (a : DExpr) : InQI (.coth a) = false := rfl
example (a : DExpr) : InQI (.sech a) = false := rfl
example (a : DExpr) : InQI (.csch a) = false := rfl
example (a : DExpr) : InQI (.arctan a) = InQI a := rfl  -- ADR 0076 §13
example (a : DExpr) : InQI (.arcsin a) = false := rfl
example (a : DExpr) : InQI (.arccos a) = false := rfl
example : InQI .y = false := rfl
example (a : DExpr) : InQI (.floor a) = false := rfl
example (P : Polynomial ℚ) (k : ℕ) : InQI (.algRoot P k) = false := rfl

/-! ### QI-D2 `sinQ`, `cosQ`, `lowerQ` (every constructor) -/

section Lower
variable {K : Type} [Field K]

-- sinQ
example (ι : K) (a : ExprK K) : sinQ ι a =
    .mul (.add (.exp (.mul (.cst ι) a)) (.neg (.exp (.neg (.mul (.cst ι) a))))) (.inv (.mul (.cst 2) (.cst ι))) := rfl
-- cosQ
example (ι : K) (a : ExprK K) : cosQ ι a =
    .mul (.add (.exp (.mul (.cst ι) a)) (.exp (.neg (.mul (.cst ι) a)))) (.cst ((1 / 2 : ℚ) : K)) := rfl
-- atanQ (ADR 0076 §13)
example (ι : K) (b : ExprK K) : atanQ ι b =
    .mul (.cst (ι / 2)) (.add (.log (.add (.cst 1) (.neg (.mul (.cst ι) b))))
                              (.neg (.log (.add (.cst 1) (.mul (.cst ι) b))))) := rfl

-- lowerQ
example (ι : K) : lowerQ ι .x = some .x := rfl
example (ι : K) (q : ℚ) : lowerQ ι (.rat q) = some (.cst (q : K)) := rfl
example (ι : K) (a b : DExpr) : lowerQ ι (.add a b) = (do pure (.add (← lowerQ ι a) (← lowerQ ι b))) := rfl
example (ι : K) (a b : DExpr) : lowerQ ι (.mul a b) = (do pure (.mul (← lowerQ ι a) (← lowerQ ι b))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.neg a) = (do pure (.neg (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.inv a) = (do pure (.inv (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) (k : ℤ) : lowerQ ι (.zpow a k) = (do pure (.zpow (← lowerQ ι a) k)) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.exp a) = (do pure (.exp (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.log a) = (do pure (.log (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.sin a) = (do pure (sinQ ι (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.cos a) = (do pure (cosQ ι (← lowerQ ι a))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.tan a) =
    (do let b ← lowerQ ι a; pure (.mul (sinQ ι b) (.inv (cosQ ι b)))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.cot a) =
    (do let b ← lowerQ ι a; pure (.mul (cosQ ι b) (.inv (sinQ ι b)))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.sec a) = (do pure (.inv (cosQ ι (← lowerQ ι a)))) := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.csc a) = (do pure (.inv (sinQ ι (← lowerQ ι a)))) := rfl
example (ι : K) (i : ℕ) : lowerQ ι (.param i) = none := rfl
example (ι : K) : lowerQ ι .pi = none := rfl
example (ι : K) (a : DExpr) (q : ℚ) : lowerQ ι (.rpow a q) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.abs a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.sinh a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.cosh a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.tanh a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.coth a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.sech a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.csch a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.arctan a) = (do pure (atanQ ι (← lowerQ ι a))) := rfl  -- §13
example (ι : K) (a : DExpr) : lowerQ ι (.arcsin a) = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.arccos a) = none := rfl
example (ι : K) : lowerQ ι .y = none := rfl
example (ι : K) (a : DExpr) : lowerQ ι (.floor a) = none := rfl
example (ι : K) (P : Polynomial ℚ) (k : ℕ) : lowerQ ι (.algRoot P k) = none := rfl

end Lower

/-! ### QI-D6 `cvalκ`, `cvalP`, `LprinK`, `KHypsκ` -/

section Reading
variable {K : Type} [Field K] [DecidableEq K]

-- cvalκ
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) : cvalκ κ L .x = fun z => z := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (c : K) : cvalκ κ L (.cst c) = fun _ => κ c := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a b : ExprK K) :
    cvalκ κ L (.add a b) = fun z => cvalκ κ L a z + cvalκ κ L b z := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a b : ExprK K) :
    cvalκ κ L (.mul a b) = fun z => cvalκ κ L a z * cvalκ κ L b z := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a : ExprK K) : cvalκ κ L (.neg a) = fun z => -cvalκ κ L a z := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a : ExprK K) : cvalκ κ L (.inv a) = fun z => (cvalκ κ L a z)⁻¹ := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a : ExprK K) (k : ℤ) :
    cvalκ κ L (.zpow a k) = fun z => cvalκ κ L a z ^ k := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a : ExprK K) :
    cvalκ κ L (.exp a) = fun z => Complex.exp (cvalκ κ L a z) := rfl
example (κ : K →+* ℂ) (L : ExprK K → ℂ → ℂ) (a : ExprK K) : cvalκ κ L (.log a) = L a := rfl

-- cvalP
example (κ : K →+* ℂ) : cvalP κ .x = fun z => z := rfl
example (κ : K →+* ℂ) (c : K) : cvalP κ (.cst c) = fun _ => κ c := rfl
example (κ : K →+* ℂ) (a b : ExprK K) : cvalP κ (.add a b) = fun z => cvalP κ a z + cvalP κ b z := rfl
example (κ : K →+* ℂ) (a b : ExprK K) : cvalP κ (.mul a b) = fun z => cvalP κ a z * cvalP κ b z := rfl
example (κ : K →+* ℂ) (a : ExprK K) : cvalP κ (.neg a) = fun z => -cvalP κ a z := rfl
example (κ : K →+* ℂ) (a : ExprK K) : cvalP κ (.inv a) = fun z => (cvalP κ a z)⁻¹ := rfl
example (κ : K →+* ℂ) (a : ExprK K) (k : ℤ) : cvalP κ (.zpow a k) = fun z => cvalP κ a z ^ k := rfl
example (κ : K →+* ℂ) (a : ExprK K) : cvalP κ (.exp a) = fun z => Complex.exp (cvalP κ a z) := rfl
example (κ : K →+* ℂ) (a : ExprK K) : cvalP κ (.log a) = fun z => Complex.log (cvalP κ a z) := rfl

-- LprinK
example (κ : K →+* ℂ) : LprinK κ = fun a z => Complex.log (cvalP κ a z) := rfl

-- KHypsκ (the structure: its constructor's fields, in order)
example (κ : K →+* ℂ) (e : ExprK K) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) :
    type_of% (@KHypsκ.mk K _ _ κ e z₀ L D) =
    ((∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalκ κ L a z) →
    (∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalκ κ L a z₀ ≠ 0) →
    (∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalκ κ L a) z₀,
      mk z₀ (cvalκ κ L a) h.meromorphicAt ∈ D.A) →
    (∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) → KHypsκ κ e z₀ L D) := rfl

end Reading

/-! ### QI-D7 `realFormK`, `RealReadOn` -/

section RealFormK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {n : ℕ} {T : TowerK K n} {f : LvlK K n}

-- realFormK
example (κ : K →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ)
    (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ)
    (t : ℝ) : realFormK κ c V U θU S θS t =
    ((V t).re + (c.logs.map fun cu => (κ cu.1).re * Real.log ‖U cu.2 t‖ - (κ cu.1).im * θU cu.2 t).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsCK κ rs, (α.re * Real.log ‖S rs α t‖ - α.im * θS rs α t)).sum : ℝ) := rfl

-- RealReadOn
example (κ : K →+* ℂ) (top : LvlK K n) (c : TowerIntegralCertK T top) (J : Set ℝ) (F : ℝ → ℝ)
    (φ : ∀ s : ℝ, s ∈ J → (LvlK K n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ) (θU : LvlK K n → ℝ → ℝ)
    (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ) :
    RealReadOn κ top c J F φ V U θU S θS =
  ((∀ s (hs : s ∈ J), (∀ a, φ s hs (T.D a) = (φ s hs a)′) ∧
    ∀ c₀, φ s hs (LvlK.cst n c₀) = algebraMap ℂ (M (s : ℂ)) (κ c₀)) ∧
  RealRep J (fun s hs => φ s hs top) (fun t => (F t : ℂ)) ∧
  RealRep J (fun s hs => φ s hs c.v) V ∧
  (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2) ∧ (∀ s ∈ J, U cu.2 s ≠ 0) ∧
    ContArg J (U cu.2) (θU cu.2)) ∧
  (∀ rs ∈ c.roots, ∀ α ∈ rootsCK κ rs,
    RealRep J (fun s hs => rootArgK (s : ℂ) (φ s hs) rs α) (S rs α) ∧ (∀ s ∈ J, S rs α s ≠ 0) ∧
    (α.im ≠ 0 → ContArg J (S rs α) (θS rs α))) : Prop) := rfl

end RealFormK

/-! ### QI-D3 (v2) rebasing -/

section Rebase
variable {K : Type} [Field K] [DecidableEq K]

-- RebaseW (the structure)
example : type_of% @RebaseW.mk = ∀ {K : Type}, List (ExprK K × List ℤ) → List (List ℤ) → RebaseW K := rfl

-- combW
example (w : RebaseW K) (n : List ℤ) : combW w n =
    ((w.coords.map (·.1)).zip n).foldr (fun an acc => .add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0) := rfl
-- basW
example (w : RebaseW K) : basW w = w.basis.map (combW w) := rfl
-- monoW
example (w : RebaseW K) (m : List ℤ) : monoW w m =
    ((basW w).zip m).foldr (fun bk acc => .mul (.zpow (.exp bk.1) bk.2) acc) (.cst 1) := rfl
-- linW
example (w : RebaseW K) (m : List ℤ) : linW w m =
    ((basW w).zip m).foldr (fun bk acc => .add (.mul (.cst (bk.2 : K)) bk.1) acc) (.cst 0) := rfl
-- rebase (every constructor)
example (w : RebaseW K) : rebase w .x = .x := rfl
example (w : RebaseW K) (c : K) : rebase w (.cst c) = .cst c := rfl
example (w : RebaseW K) (a b : ExprK K) : rebase w (.add a b) = .add (rebase w a) (rebase w b) := rfl
example (w : RebaseW K) (a b : ExprK K) : rebase w (.mul a b) = .mul (rebase w a) (rebase w b) := rfl
example (w : RebaseW K) (a : ExprK K) : rebase w (.neg a) = .neg (rebase w a) := rfl
example (w : RebaseW K) (a : ExprK K) : rebase w (.inv a) = .inv (rebase w a) := rfl
example (w : RebaseW K) (a : ExprK K) (k : ℤ) : rebase w (.zpow a k) = .zpow (rebase w a) k := rfl
example (w : RebaseW K) (a : ExprK K) : rebase w (.exp a) = match w.coords.lookup a with
    | some m => monoW w m
    | none => .exp (rebase w a) := rfl
example (w : RebaseW K) (a : ExprK K) : rebase w (.log a) = .log (rebase w a) := rfl
-- idsW
example (w : RebaseW K) : idsW w = w.coords.map fun am => .add am.1 (.neg (linW w am.2)) := rfl
-- coordsIn
example (w : RebaseW K) (k : ExprK K) : coordsIn w k = w.coords.all fun am => decide (ExprK.exp am.1 ∈ k.subterms) := rfl
-- chkQ
example (w : RebaseW K) : chkQ w = (idsW w).foldr .add (.cst 0) := rfl
-- idsZero
example [CharZero K] (w : RebaseW K) (c : ExprK K) (o : RepOutK K) : idsZero w c o =
    (idsW w).all fun d => (o.vals.lookup (c.subterms.idxOf d)) == some 0 := rfl

end Rebase

/-! ### QI-D4, QI-D5 v2 -/

section Run
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

-- QRefuse (the constructors)
example : type_of% @QRefuse.notInFragment = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K], QRefuse K := rfl
example : type_of% @QRefuse.report = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K], ReportK K → QRefuse K := rfl
example : type_of% @QRefuse.buildFailed = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K], QRefuse K := rfl
-- QResult (the constructors)
example : type_of% @QResult.ran = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K]
    [inst_3 : ConstCoords K] (k' : ExprK K) (rc : RepCertK) (o : RepOutK K), repOfK k' rc = .ok o →
    RischResultK o.T o.top → QResult K := rfl
example : type_of% @QResult.refused = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K] [inst_3 : ConstCoords K], QRefuse K → QResult K := rfl

-- runOn
example (P : RunParamsE K) (k' : ExprK K) : runOn P k' =
    match buildK k' with
    | .report rw => .refused (.report rw.rep)
    | .failed _ => .refused .buildFailed
    | .rep rc =>
      match h : repOfK k' rc with
      | .error _ => .refused .buildFailed
      | .ok o => .ran k' rc o h (rischK₀E P checkTowerS o.T o.top) := rfl

-- runQ
example (P : RunParamsE K) (ι : K) (pr : ExprK K → RebaseW K) (e : DExpr) : runQ P ι pr e =
    if InQI e then
      match lowerQ ι e with
      | none => .refused .notInFragment
      | some k =>
        let w := pr k
        if w.coords.isEmpty || !coordsIn w k then runOn P k
        else
          let c := chkQ w
          match buildK c with
          | .rep rc =>
            match repOfK c rc with
            | .ok o => if idsZero w c o then runOn P (rebase w k) else runOn P k
            | .error _ => runOn P k
          | _ => runOn P k
    else .refused .notInFragment := rfl

end Run

/-! ### QI-D8 `val0`, `AdmQ` (every constructor; option (a)) -/

-- val0
example : val0 .x = some 0 := rfl
example (q : ℚ) : val0 (.rat q) = some q := rfl
example (a b : DExpr) : val0 (.add a b) = (do pure ((← val0 a) + (← val0 b))) := rfl
example (a b : DExpr) : val0 (.mul a b) = (do pure ((← val0 a) * (← val0 b))) := rfl
example (a : DExpr) : val0 (.neg a) = (do pure (-(← val0 a))) := rfl
example (q : ℚ) : val0 (.inv (.rat q)) = if q ≠ 0 then some q⁻¹ else none := rfl
example (a : DExpr) (h : ∀ q, a ≠ .rat q) : val0 (.inv a) = none := by cases a <;> simp_all [val0]
example (a : DExpr) (k : ℤ) : val0 (.zpow a k) = if 0 ≤ k then (do pure ((← val0 a) ^ k.toNat)) else none := rfl
example (a : DExpr) : val0 (.exp a) = if val0 a = some 0 then some 1 else none := rfl
example (a : DExpr) : val0 (.sin a) = if val0 a = some 0 then some 0 else none := rfl
example (a : DExpr) : val0 (.cos a) = if val0 a = some 0 then some 1 else none := rfl
example (i : ℕ) : val0 (.param i) = none := rfl
example : val0 .pi = none := rfl
example (a : DExpr) (q : ℚ) : val0 (.rpow a q) = none := rfl
example (a : DExpr) : val0 (.log a) = none := rfl
example (a : DExpr) : val0 (.abs a) = none := rfl
example (a : DExpr) : val0 (.tan a) = none := rfl
example (a : DExpr) : val0 (.cot a) = none := rfl
example (a : DExpr) : val0 (.sec a) = none := rfl
example (a : DExpr) : val0 (.csc a) = none := rfl
example (a : DExpr) : val0 (.sinh a) = none := rfl
example (a : DExpr) : val0 (.cosh a) = none := rfl
example (a : DExpr) : val0 (.tanh a) = none := rfl
example (a : DExpr) : val0 (.coth a) = none := rfl
example (a : DExpr) : val0 (.sech a) = none := rfl
example (a : DExpr) : val0 (.csch a) = none := rfl
example (a : DExpr) : val0 (.arctan a) = if val0 a = some 0 then some 0 else none := rfl  -- §13
example (a : DExpr) : val0 (.arcsin a) = none := rfl
example (a : DExpr) : val0 (.arccos a) = none := rfl
example : val0 .y = none := rfl
example (a : DExpr) : val0 (.floor a) = none := rfl
example (P : Polynomial ℚ) (k : ℕ) : val0 (.algRoot P k) = none := rfl

-- AdmQ
example : AdmQ .x = true := rfl
example (q : ℚ) : AdmQ (.rat q) = true := rfl
example (a b : DExpr) : AdmQ (.add a b) = (AdmQ a && AdmQ b) := rfl
example (a b : DExpr) : AdmQ (.mul a b) = (AdmQ a && AdmQ b) := rfl
example (a : DExpr) : AdmQ (.neg a) = AdmQ a := rfl
example (a : DExpr) : AdmQ (.inv a) = AdmQ a := rfl
example (a : DExpr) (k : ℤ) : AdmQ (.zpow a k) = AdmQ a := rfl
example (a : DExpr) : AdmQ (.exp a) = AdmQ a := rfl
example (a : DExpr) : AdmQ (.log a) = AdmQ a := rfl
example (a : DExpr) : AdmQ (.sin a) = ((val0 a).isSome && AdmQ a) := rfl
example (a : DExpr) : AdmQ (.cos a) = ((val0 a).isSome && AdmQ a) := rfl
example (a : DExpr) : AdmQ (.tan a) = ((val0 a).isSome && AdmQ a) := rfl
example (a : DExpr) : AdmQ (.cot a) = ((val0 a).isSome && AdmQ a) := rfl
example (a : DExpr) : AdmQ (.sec a) = ((val0 a).isSome && AdmQ a) := rfl
example (a : DExpr) : AdmQ (.csc a) = ((val0 a).isSome && AdmQ a) := rfl
example (i : ℕ) : AdmQ (.param i) = false := rfl
example : AdmQ .pi = false := rfl
example (a : DExpr) (q : ℚ) : AdmQ (.rpow a q) = false := rfl
example (a : DExpr) : AdmQ (.abs a) = false := rfl
example (a : DExpr) : AdmQ (.sinh a) = false := rfl
example (a : DExpr) : AdmQ (.cosh a) = false := rfl
example (a : DExpr) : AdmQ (.tanh a) = false := rfl
example (a : DExpr) : AdmQ (.coth a) = false := rfl
example (a : DExpr) : AdmQ (.sech a) = false := rfl
example (a : DExpr) : AdmQ (.csch a) = false := rfl
example (a : DExpr) : AdmQ (.arctan a) = (AdmQ a && val0 a == some 0) := rfl  -- §13
example (a : DExpr) : AdmQ (.arcsin a) = false := rfl
example (a : DExpr) : AdmQ (.arccos a) = false := rfl
example : AdmQ .y = false := rfl
example (a : DExpr) : AdmQ (.floor a) = false := rfl
example (P : Polynomial ℚ) (k : ℕ) : AdmQ (.algRoot P k) = false := rfl

/-! ### Statements -/

-- cvalκ_σC
theorem cvalκ_σC :
    ∀ (L : ExprK QI → ℂ → ℂ), cvalκ σC L = cvalL L :=
  @_root_.Risch.Analytic.QI.cvalκ_σC
example : type_of% @cvalκ_σC = type_of% @_root_.Risch.Analytic.QI.cvalκ_σC := rfl
#same_binders cvalκ_σC _root_.Risch.Analytic.QI.cvalκ_σC

-- kbridgeκ
theorem kbridgeκ :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ)
      (D : ExpDomain z₀) (e : ExprK K) (hk : KHypsκ κ e z₀ L D),
      e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L e) z₀,
        e.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L e) hF.meromorphicAt :=
  @_root_.Risch.Analytic.QI.kbridgeκ
example : type_of% @kbridgeκ = type_of% @_root_.Risch.Analytic.QI.kbridgeκ := rfl
#same_binders kbridgeκ _root_.Risch.Analytic.QI.kbridgeκ

-- lowerQ_isSome
theorem lowerQ_isSome :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] (ι : K) (e : DExpr)
      (h : InQI e = true), (lowerQ ι e).isSome = true :=
  @_root_.Risch.Analytic.QI.lowerQ_isSome
example : type_of% @lowerQ_isSome = type_of% @_root_.Risch.Analytic.QI.lowerQ_isSome := rfl
#same_binders lowerQ_isSome _root_.Risch.Analytic.QI.lowerQ_isSome

-- lowerQ_none
theorem lowerQ_none :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] (ι : K) (e : DExpr)
      (h : InQI e = false), lowerQ ι e = none :=
  @_root_.Risch.Analytic.QI.lowerQ_none
example : type_of% @lowerQ_none = type_of% @_root_.Risch.Analytic.QI.lowerQ_none := rfl
#same_binders lowerQ_none _root_.Risch.Analytic.QI.lowerQ_none

-- lowerQ_real
theorem lowerQ_real :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] (κ : K →+* ℂ) (ι : K)
      (hκ : κ ι * κ ι = -1) (e : DExpr) (k : ExprK K) (hk : lowerQ ι e = some k) (s : ℝ)
      (hs : e.DefinedAt (fun _ => 0) s),
      AnalyticAt ℂ (cvalP κ k) s ∧ ∀ᶠ t : ℝ in 𝓝 s, cvalP κ k t = (e.val (fun _ => 0) t : ℂ) :=
  @_root_.Risch.Analytic.QI.lowerQ_real
example : type_of% @lowerQ_real = type_of% @_root_.Risch.Analytic.QI.lowerQ_real := rfl
#same_binders lowerQ_real _root_.Risch.Analytic.QI.lowerQ_real

-- cvalκ_conj
theorem cvalκ_conj :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] (κ : K →+* ℂ)
      (L : ExprK K → ℂ → ℂ) (e : ExprK K) (z : ℂ),
      cvalκ ((starRingEnd ℂ).comp κ) (fun a z => (starRingEnd ℂ) (L a ((starRingEnd ℂ) z))) e z =
        (starRingEnd ℂ) (cvalκ κ L e ((starRingEnd ℂ) z)) :=
  @_root_.Risch.Analytic.QI.cvalκ_conj
example : type_of% @cvalκ_conj = type_of% @_root_.Risch.Analytic.QI.cvalκ_conj := rfl
#same_binders cvalκ_conj _root_.Risch.Analytic.QI.cvalκ_conj

-- realFormK_conj
theorem realFormK_conj :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] {n : ℕ} {T : TowerK K n}
      {f : LvlK K n} (κ : K →+* ℂ) (c : TowerIntegralCertK T f) (V : ℝ → ℂ) (U : LvlK K n → ℝ → ℂ)
      (θU : LvlK K n → ℝ → ℝ) (S : RootSumC K (LvlK K n) → ℂ → ℝ → ℂ) (θS : RootSumC K (LvlK K n) → ℂ → ℝ → ℝ)
      (t : ℝ),
      realFormK ((starRingEnd ℂ).comp κ) c (fun t => (starRingEnd ℂ) (V t))
          (fun u t => (starRingEnd ℂ) (U u t)) (fun u t => -θU u t)
          (fun rs α t => (starRingEnd ℂ) (S rs ((starRingEnd ℂ) α) t))
          (fun rs α t => -θS rs ((starRingEnd ℂ) α) t) t =
        realFormK κ c V U θU S θS t :=
  @_root_.Risch.Analytic.QI.realFormK_conj
example : type_of% @realFormK_conj = type_of% @_root_.Risch.Analytic.QI.realFormK_conj := rfl
#same_binders realFormK_conj _root_.Risch.Analytic.QI.realFormK_conj

-- rebase_germ
theorem rebase_germ :
    ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] [inst_2 : CharZero K] [inst_3 : ConstCoords K] (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK) (o : RepOutK K) (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true) (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsκ κ k z₀ L D),
      ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z :=
  @_root_.Risch.Analytic.QI.rebase_germ
example : type_of% @rebase_germ = type_of% @_root_.Risch.Analytic.QI.rebase_germ := rfl
#same_binders rebase_germ _root_.Risch.Analytic.QI.rebase_germ

-- runQ_ne_unknown
theorem runQ_ne_unknown :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o),
      runQ PE ιI pr e ≠ .ran k' rc o h .unknown :=
  @_root_.Risch.Analytic.QI.runQ_ne_unknown
example : type_of% @runQ_ne_unknown = type_of% @_root_.Risch.Analytic.QI.runQ_ne_unknown := rfl
#same_binders runQ_ne_unknown _root_.Risch.Analytic.QI.runQ_ne_unknown

-- runQ_ne_invalid
theorem runQ_ne_invalid :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (w : TowerRelationK o.T),
      runQ PE ιI pr e ≠ .ran k' rc o h (.invalidTower w) :=
  @_root_.Risch.Analytic.QI.runQ_ne_invalid
example : type_of% @runQ_ne_invalid = type_of% @_root_.Risch.Analytic.QI.runQ_ne_invalid := rfl
#same_binders runQ_ne_invalid _root_.Risch.Analytic.QI.runQ_ne_invalid

-- runQ_ne_buildFailed
theorem runQ_ne_buildFailed :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr),
      runQ PE ιI pr e ≠ .refused .buildFailed :=
  @_root_.Risch.Analytic.QI.runQ_ne_buildFailed
example : type_of% @runQ_ne_buildFailed = type_of% @_root_.Risch.Analytic.QI.runQ_ne_buildFailed := rfl
#same_binders runQ_ne_buildFailed _root_.Risch.Analytic.QI.runQ_ne_buildFailed

-- runQ_integral_germ
theorem runQ_integral_germ :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc)) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀) (hkh : KHypsκ κ k z₀ L D),
      ∃ hF : AnalyticAt ℂ (cvalκ κ L k) z₀, CertGerm z₀ κ o.T o.top c (mk z₀ (cvalκ κ L k) hF.meromorphicAt) :=
  @_root_.Risch.Analytic.QI.runQ_integral_germ
example : type_of% @runQ_integral_germ = type_of% @_root_.Risch.Analytic.QI.runQ_integral_germ := rfl
#same_binders runQ_integral_germ _root_.Risch.Analytic.QI.runQ_integral_germ

-- runQ_notElementary_germ
theorem runQ_notElementary_germ :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (z₀ : ℂ) (L : ExprK KI → ℂ → ℂ) (D : ExpDomain z₀) (hkh : KHypsκ κ k z₀ L D),
      ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧
      g′ = k.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) :=
  @_root_.Risch.Analytic.QI.runQ_notElementary_germ
example : type_of% @runQ_notElementary_germ = type_of% @_root_.Risch.Analytic.QI.runQ_notElementary_germ := rfl
#same_binders runQ_notElementary_germ _root_.Risch.Analytic.QI.runQ_notElementary_germ

-- runQ_real_on
theorem runQ_real_on :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc)) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (J : Set ℝ) (hJ : IsOpen J) (hdef : ∀ s ∈ J, e.DefinedAt (fun _ => 0) s) (φ : ∀ s : ℝ, s ∈ J → (LvlK KI o.n →+* M (s : ℂ))) (V : ℝ → ℂ) (U : LvlK KI o.n → ℝ → ℂ) (θU : LvlK KI o.n → ℝ → ℝ) (S : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℂ) (θS : RootSumC KI (LvlK KI o.n) → ℂ → ℝ → ℝ) (hR : RealReadOn κ o.top c J (fun t => e.val (fun _ => 0) t) φ V U θU S θS),
      ∀ t ∈ J, HasDerivAt (realFormK κ c V U θU S θS) (e.val (fun _ => 0) t) t :=
  @_root_.Risch.Analytic.QI.runQ_real_on
example : type_of% @runQ_real_on = type_of% @_root_.Risch.Analytic.QI.runQ_real_on := rfl
#same_binders runQ_real_on _root_.Risch.Analytic.QI.runQ_real_on

-- runQ_refused
theorem runQ_refused :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (why : QRefuse KI) (hr : runQ PE ιI pr e = .refused why),
      (why = .notInFragment ∧ InQI e = false) ∨
      ∃ k : ExprK KI, lowerQ ιI e = some k ∧ ∃ k' : ExprK KI, (k' = k ∨ k' = rebase (pr k) k) ∧
        ∃ (w : ReportCertK KI) (out : ReportOutK KI), buildK k' = .report w ∧ why = .report w.rep ∧
          checkReportK k' w = .ok out :=
  @_root_.Risch.Analytic.QI.runQ_refused
example : type_of% @runQ_refused = type_of% @_root_.Risch.Analytic.QI.runQ_refused := rfl
#same_binders runQ_refused _root_.Risch.Analytic.QI.runQ_refused

-- runQ_khyps_exist
theorem runQ_khyps_exist :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k) (hadm : AdmQ e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top) (hr : runQ PE ιI pr e = .ran k' rc o h r) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s),
      ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D :=
  @_root_.Risch.Analytic.QI.runQ_khyps_exist
example : type_of% @runQ_khyps_exist = type_of% @_root_.Risch.Analytic.QI.runQ_khyps_exist := rfl
#same_binders runQ_khyps_exist _root_.Risch.Analytic.QI.runQ_khyps_exist

-- runQ_notElementary_on
theorem runQ_notElementary_on :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s) (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.QI.runQ_notElementary_on
example : type_of% @runQ_notElementary_on = type_of% @_root_.Risch.Analytic.QI.runQ_notElementary_on := rfl
#same_binders runQ_notElementary_on _root_.Risch.Analytic.QI.runQ_notElementary_on

-- runQ_real_nonvacuous
theorem runQ_real_nonvacuous :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (c : TowerIntegralCertK o.T o.top) (hc : checkTowerIntegralK o.T o.top c = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral c hc)) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hdef : e.DefinedAt (fun _ => 0) r) (ε : ℝ) (hε : 0 < ε),
      ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
        RealReadOn κ o.top c (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS :=
  @_root_.Risch.Analytic.QI.runQ_real_nonvacuous
example : type_of% @runQ_real_nonvacuous = type_of% @_root_.Risch.Analytic.QI.runQ_real_nonvacuous := rfl
#same_binders runQ_real_nonvacuous _root_.Risch.Analytic.QI.runQ_real_nonvacuous

/-! ### Q3b-D1 `diffQ`, Q3b-W `CheckQW`, Q3b-D2 `checkQ` (ADR 0076 §11) -/

section Q3b
open Risch.Display

-- diffQ
example (d : DForm) (fD : DExpr) : diffQ d fD true = .add (.neg fD) (derivD d.main) := rfl
example (d : DForm) (fD : DExpr) : diffQ d fD false = .add (derivD d.main) (.neg fD) := rfl

-- CheckQW (amended §15: the anchor; the structure's constructor fields, in order)
example : (CheckQW.mk : Bool → RepCertK → ℚ → CheckQW) = CheckQW.mk := rfl
example (w : CheckQW) : w = ⟨w.intFirst, w.rc, w.c⟩ := rfl
example (b : Bool) (rc : RepCertK) : ({ intFirst := b, rc := rc } : CheckQW).c = 0 := rfl

-- checkQ
example (d : DForm) (fD : DExpr) (w : CheckQW) : checkQ d fD w =
    (d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&
      match lowerQ ιI (diffQ d fD w.intFirst) with
      | none => false
      | some k =>
        match repOfK k w.rc with
        | .ok o => decide (o.top = 0)
        | .error _ => false) := rfl

-- checkQ_antiderivOn
theorem checkQ_antiderivOn :
    ∀ (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {w : CheckQW} (h : checkQ d fD w = true) {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧ SegOK w.c t (diffQ d fD w.intFirst)),
      d.AntiderivOn env (fun t => fD.val env t) I :=
  @_root_.Risch.Display.checkQ_antiderivOn
example : type_of% @checkQ_antiderivOn = type_of% @_root_.Risch.Display.checkQ_antiderivOn := rfl
#same_binders checkQ_antiderivOn _root_.Risch.Display.checkQ_antiderivOn

end Q3b

/-! ### §15 (b′): QI-D9 and the statements at an anchor (signed 2026-12-23) -/

section B15
-- valAt (every constructor it reads; the rest `none`)
example (c : ℚ) : valAt c .x = some c := rfl
example (c q : ℚ) : valAt c (.rat q) = some q := rfl
example (c : ℚ) (a : DExpr) : valAt c (.log a) = if valAt c a = some 1 then some 0 else none := rfl
example (c : ℚ) (a : DExpr) : valAt c (.exp a) = if valAt c a = some 0 then some 1 else none := rfl
example (c : ℚ) (a : DExpr) : valAt c (.sin a) = if valAt c a = some 0 then some 0 else none := rfl
example (c : ℚ) (a : DExpr) : valAt c (.cos a) = if valAt c a = some 0 then some 1 else none := rfl
example (c : ℚ) (a : DExpr) : valAt c (.arctan a) = if valAt c a = some 0 then some 0 else none := rfl
example (c : ℚ) (a : DExpr) : valAt c (.inv a) = (do let v ← valAt c a; if v ≠ 0 then some v⁻¹ else none) := rfl
example (c : ℚ) (a : DExpr) : valAt c (.tan a) = none := rfl
-- AdmQAt
example (c : ℚ) (a : DExpr) : AdmQAt c (.sin a) = ((valAt c a).isSome && AdmQAt c a) := rfl
example (c : ℚ) (a : DExpr) : AdmQAt c (.arctan a) = (AdmQAt c a && valAt c a == some 0) := rfl
example (c : ℚ) (a : DExpr) : AdmQAt c (.log a) = AdmQAt c a := rfl
example (c : ℚ) : AdmQAt c .pi = false := rfl
-- segArgs, SegOK
example (a : DExpr) : segArgs (.sin a) = a :: segArgs a := rfl
example (a : DExpr) : segArgs (.arctan a) = a :: segArgs a := rfl
example (a : DExpr) : segArgs (.log a) = segArgs a := rfl
example (c : ℚ) (s : ℝ) (e : DExpr) : SegOK c s e = ∀ a ∈ segArgs e, ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t := rfl
-- ImAdmAt, CsetAt
example (c : ℚ) (r : ℝ) (u : ℝ → ℝ) : ImAdmAt c r u = (AnalyticOnNhd ℝ u (Set.uIcc (c : ℝ) r) ∧ ∃ β : ℚ, u c = β) := rfl

-- admQ_imp_at0
theorem admQ_imp_at0 : ∀ e : DExpr, AdmQ e = true → AdmQAt 0 e = true := @_root_.Risch.Analytic.QI.admQ_imp_at0
example : type_of% @admQ_imp_at0 = type_of% @_root_.Risch.Analytic.QI.admQ_imp_at0 := rfl

-- segOK_of_admQ
theorem segOK_of_admQ : ∀ (e : DExpr), AdmQ e = true → ∀ s : ℝ, SegOK 0 s e := @_root_.Risch.Analytic.QI.segOK_of_admQ
example : type_of% @segOK_of_admQ = type_of% @_root_.Risch.Analytic.QI.segOK_of_admQ := rfl

-- csetAt_zero
theorem csetAt_zero : ∀ (r : ℝ), CsetAt 0 r = Cset r := @_root_.Risch.Analytic.QI.csetAt_zero
example : type_of% @csetAt_zero = type_of% @_root_.Risch.Analytic.QI.csetAt_zero := rfl

-- runQ_khyps_exist_at
theorem runQ_khyps_exist_at :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k) (c : ℚ) (hc : AdmQAt c e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top) (hr : runQ PE ιI pr e = .ran k' rc o h r) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hseg : SegOK c s e) (hs : e.DefinedAt (fun _ => 0) s),
      ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D :=
  @_root_.Risch.Analytic.QI.runQ_khyps_exist_at
example : type_of% @runQ_khyps_exist_at = type_of% @_root_.Risch.Analytic.QI.runQ_khyps_exist_at := rfl
#same_binders runQ_khyps_exist_at _root_.Risch.Analytic.QI.runQ_khyps_exist_at

-- runQ_notElementary_on_at
theorem runQ_notElementary_on_at :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (hseg : SegOK c s e) (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s) (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.QI.runQ_notElementary_on_at
example : type_of% @runQ_notElementary_on_at = type_of% @_root_.Risch.Analytic.QI.runQ_notElementary_on_at := rfl
#same_binders runQ_notElementary_on_at _root_.Risch.Analytic.QI.runQ_notElementary_on_at

-- runQ_real_nonvacuous_at
theorem runQ_real_nonvacuous_at :
    ∀ (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (cc : TowerIntegralCertK o.T o.top) (hcc : checkTowerIntegralK o.T o.top cc = true) (hr : runQ PE ιI pr e = .ran k' rc o h (.integral cc hcc)) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (r : ℝ) (hseg : SegOK c r e) (hdef : e.DefinedAt (fun _ => 0) r) (ε : ℝ) (hε : 0 < ε),
      ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧ ∃ φ V U θU S θS,
        RealReadOn κ o.top cc (Set.Ioo a b) (fun t => e.val (fun _ => 0) t) φ V U θU S θS :=
  @_root_.Risch.Analytic.QI.runQ_real_nonvacuous_at
example : type_of% @runQ_real_nonvacuous_at = type_of% @_root_.Risch.Analytic.QI.runQ_real_nonvacuous_at := rfl
#same_binders runQ_real_nonvacuous_at _root_.Risch.Analytic.QI.runQ_real_nonvacuous_at

end B15

/-! ### §17: the interval check (signed 2026-12-23) -/

section B17
-- linD (every constructor it reads; the rest `none`)
example : linD .x = some (1, 0) := rfl
example (r : ℚ) : linD (.rat r) = some (0, r) := rfl
example (a b : DExpr) : linD (.add a b) = (match linD a, linD b with
    | some l, some m => some (l.1 + m.1, l.2 + m.2) | _, _ => none) := rfl
example (a : DExpr) : linD (.neg a) = (match linD a with | some l => some (-l.1, -l.2) | none => none) := rfl
example (a b : DExpr) : linD (.mul a b) = (match linD a, linD b with
    | some l, some m => if l.1 = 0 then some (l.2 * m.1, l.2 * m.2)
        else if m.1 = 0 then some (l.1 * m.2, l.2 * m.2) else none
    | _, _ => none) := rfl
example (a : DExpr) : linD (.inv a) = (match linD a with
    | some l => if l.1 = 0 then some (0, l.2⁻¹) else none | none => none) := rfl
example (a : DExpr) : linD (.log a) = none := rfl
example : linD .y = none := rfl
example (a : DExpr) : linD (.arccos a) = none := rfl
-- the interval, and the sign tests
example (lo hi : Option ℚ) (t : ℝ) : InIv lo hi t = ((∀ a ∈ lo, (a : ℝ) < t) ∧ ∀ b ∈ hi, t < (b : ℝ)) := rfl
example (lo hi : Option ℚ) (l : ℚ × ℚ) : posOn lo hi l = (if l.1 = 0 then decide (0 < l.2)
    else if 0 < l.1 then (match lo with | some a => decide (0 ≤ l.1 * a + l.2) | none => false)
    else (match hi with | some b => decide (0 ≤ l.1 * b + l.2) | none => false)) := rfl
example (lo hi : Option ℚ) (l : ℚ × ℚ) : nzOn lo hi l = (posOn lo hi l || posOn lo hi (-l.1, -l.2)) := rfl
-- defOn
example (lo hi : Option ℚ) (a b : DExpr) : defOn lo hi (.add a b) = (defOn lo hi a && defOn lo hi b) := rfl
example (lo hi : Option ℚ) (a b : DExpr) : defOn lo hi (.mul a b) = (defOn lo hi a && defOn lo hi b) := rfl
example (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.sin a) = defOn lo hi a := rfl
example (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.inv a) =
    (defOn lo hi a && (match linD a with | some l => nzOn lo hi l | none => false)) := rfl
example (lo hi : Option ℚ) (a : DExpr) (k : ℤ) : defOn lo hi (.zpow a k) =
    (defOn lo hi a && (decide (0 ≤ k) || (match linD a with | some l => nzOn lo hi l | none => false))) := rfl
example (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.log a) =
    (defOn lo hi a && (match linD a with | some l => posOn lo hi l | none => false)) := rfl
example (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.tan a) = false := rfl
example (lo hi : Option ℚ) : defOn lo hi .y = false := rfl
example (lo hi : Option ℚ) (a : DExpr) : defOn lo hi (.arccos a) = false := rfl
-- segCheck
example (c : ℚ) (lo hi : Option ℚ) (e : DExpr) : segCheck c lo hi e =
    (InQI e &&
     (match lo with | some a => decide (a < c) | none => true) &&
     (match hi with | some b => decide (c < b) | none => true) && (segArgs e).all (defOn lo hi)) := rfl

-- segCheck_sound
theorem segCheck_sound :
    ∀ {c : ℚ} {lo hi : Option ℚ} {e : DExpr} (h : segCheck c lo hi e = true) {s : ℝ} (hs : InIv lo hi s),
      SegOK c s e :=
  @_root_.Risch.Analytic.QI.segCheck_sound
example : type_of% @segCheck_sound = type_of% @_root_.Risch.Analytic.QI.segCheck_sound := rfl
#same_binders segCheck_sound _root_.Risch.Analytic.QI.segCheck_sound

end B17

/-! ### §16: arcsin and arccos at genus 0 (signed 2026-12-23) -/

section B16
open Risch.Display Risch.Analytic.ArcG0
-- the witness and its checks
example : ParamW → DExpr × DExpr × DExpr := fun ⟨X, Y, S⟩ => (X, Y, S)
example (u : DExpr) (w : ParamW) : checkParam u w = (checkCurve u w && checkLeft w && checkRight u w) := rfl
example (u : DExpr) (w : ParamW) : checkCurve u w =
  (match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs 0 u with
    | some uX => eqR (Ys * Ys) (1 - uX * uX)
    | none => false
  | _, _ => false) := rfl
example (u : DExpr) (w : ParamW) : checkRight u w =
  (match evalR sVar 0 u with
  | none => false
  | some ux =>
    match evalQY (1 - ux * ux) w.S with
    | some Sxy =>
      match composeQY (1 - ux * ux) w.X Sxy, composeQY (1 - ux * ux) w.Y Sxy with
      | some xs, some ys => eqR xs.a sVar && eqR xs.b 0 && eqR ys.a 0 && eqR ys.b 1
      | _, _ => false
    | none => false) := rfl
example (f g : RatFn ℚ) : eqR f g = decide (RatFn.Equiv f g) := rfl
example (vx vy : RatFn ℚ) (a : DExpr) : evalR vx vy (.inv a) =
  (do let v ← evalR vx vy a; if v.num == 0 then none else pure v⁻¹) := rfl
-- the transform
example (u : DExpr) (w : ParamW) : fwd u w .x = w.X := rfl
example (u a : DExpr) (w : ParamW) (q : ℚ) : fwd u w (.rpow a q) =
  if sameV a (circ u) && q.den == 2 then .zpow w.Y q.num else .rpow (fwd u w a) q := rfl
example (u a : DExpr) (w : ParamW) : fwd u w (.arcsin a) =
  if sameV a u then .mul (.rat 2) (.arctan (Tof u w)) else .arcsin (fwd u w a) := rfl
example (u a : DExpr) (w : ParamW) : fwd u w (.arccos a) =
  if sameV a u then .mul (.rat 2) (.arctan (Tac u w)) else .arccos (fwd u w a) := rfl
example (u : DExpr) (w : ParamW) : Tof u w = .mul (uX u w) (.inv (.add (.rat 1) w.Y)) := rfl
example (u : DExpr) (w : ParamW) : Tac u w = .mul w.Y (.inv (.add (.rat 1) (uX u w))) := rfl
example (u : DExpr) : circ u = .add (.rat 1) (.neg (.mul u u)) := rfl
example (u e : DExpr) (w : ParamW) : gOf u w e = .mul (fwd u w e) (derivD w.X) := rfl
example : Plain .y = false ∧ ∀ i, Plain (.param i) = false := ⟨rfl, fun _ => rfl⟩
example (a : DExpr) : Plain (.abs a) = false ∧ Plain (.floor a) = false := ⟨rfl, rfl⟩
-- where the parametrization is usable
example (u : DExpr) (w : ParamW) (x : ℝ) : sig u w x = (w.S).val (envY u x) x := rfl
example (u : DExpr) (x : ℝ) : envY u x 0 = Real.sqrt (1 - (u.val (fun _ => 0) x) ^ 2) := by simp [envY]
example (u : DExpr) (w : ParamW) (x : ℝ) : ParamAt u w x =
  (u.DefinedAt (fun _ => 0) x ∧ |u.val (fun _ => 0) x| < 1 ∧ (w.S).DefinedAt (envY u x) x ∧
    (w.X).DefinedAt (fun _ => 0) (sig u w x) ∧ (w.Y).DefinedAt (fun _ => 0) (sig u w x)) := rfl
-- `u = αx + β`
example (α β : ℚ) : uAff α β = .add (.mul (.rat α) .x) (.rat β) := rfl
example (e : DExpr) : segAll e = (InQI e && (segArgs e).all definedEverywhere) := rfl
-- §16.5: the one definedness check (it replaces `defAll` and the tool's own)
example (d : DExpr) : definedEverywhere d = (defCond d).all condEverywhere := rfl
example (q : ℚ) : condEverywhere (.ne0 (.rat q)) = (q != 0) ∧ condEverywhere (.pos (.rat q)) = decide (0 < q) := ⟨rfl, rfl⟩
example : ∀ a : DExpr, (∀ q, a ≠ .rat q) → condEverywhere (.ne0 a) = (Plain a && nz a) ∧ condEverywhere (.pos a) = false := by
  intro a h; cases a <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (h _)
example (a : DExpr) : condEverywhere (.cosNe0 a) = false ∧ condEverywhere (.sinNe0 a) = false ∧
    condEverywhere (.absLt1 a) = false ∧ condEverywhere (.nonInt a) = false := ⟨rfl, rfl, rfl, rfl⟩
example (a : DExpr) : nz a = match evalR sVar 0 a with | some v => noRoot v.num | none => false := rfl

example (α β : ℚ) (cos : Bool) (e P : DExpr) (q : CheckQW) : checkArc α β cos e P q =
  (checkParam (uAff α β) (wAff α β cos) && Plain e && Plain P &&
    checkQ ⟨fwd (uAff α β) (wAff α β cos) P, []⟩ (gOf (uAff α β) (wAff α β cos) e) q &&
    segAll (diffQ ⟨fwd (uAff α β) (wAff α β cos) P, []⟩ (gOf (uAff α β) (wAff α β cos) e) q.intFirst)) := rfl
example (α β : ℚ) (cos : Bool) (e : DExpr) (c : ℚ) : checkArcNE α β cos e c =
  (checkParam (uAff α β) (wAff α β cos) && Plain e && AdmQAt c (gOf (uAff α β) (wAff α β cos) e) &&
    segAll (gOf (uAff α β) (wAff α β cos) e)) := rfl

-- compose_sound
theorem compose_sound :
    ∀ (u : DExpr) (w : ParamW) (hw : checkParam u w = true) (f g : ℝ → ℝ) (G σ : ℝ → ℝ)
    (hσ : ∀ x, σ x = (w.S).val (envY u x) x) (x : ℝ) (hu : u.DefinedAt (fun _ => 0) x)
    (hux : |u.val (fun _ => 0) x| < 1) (hS : (w.S).DefinedAt (envY u x) x) (hX : (w.X).DefinedAt (fun _ => 0) (σ x))
    (hg : g (σ x) = f ((w.X).val (fun _ => 0) (σ x)) * deriv (fun s => (w.X).val (fun _ => 0) s) (σ x))
    (hG : HasDerivAt G (g (σ x)) (σ x)),
      HasDerivAt (G ∘ σ) (f x) x :=
  @_root_.Risch.Analytic.ArcG0.compose_sound
example : type_of% @compose_sound = type_of% @_root_.Risch.Analytic.ArcG0.compose_sound := rfl
#same_binders compose_sound _root_.Risch.Analytic.ArcG0.compose_sound

-- arc_printed
theorem arc_printed :
    ∀ {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {x : ℝ} (hx : ParamAt u w x)
    (hed : e.DefinedAt e0 x) (hPd : P.DefinedAt e0 x)
    (hseg : SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)),
      HasDerivAt (fun t => P.val e0 t) (e.val e0 x) x :=
  @_root_.Risch.Analytic.ArcG0.arc_printed
example : type_of% @arc_printed = type_of% @_root_.Risch.Analytic.ArcG0.arc_printed := rfl
#same_binders arc_printed _root_.Risch.Analytic.ArcG0.arc_printed

-- arc_printed_on
theorem arc_printed_on :
    ∀ {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {I : Set ℝ}
    (hI : ∀ x ∈ I, ParamAt u w x ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x ∧
      SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)),
      (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t) I :=
  @_root_.Risch.Analytic.ArcG0.arc_printed_on
example : type_of% @arc_printed_on = type_of% @_root_.Risch.Analytic.ArcG0.arc_printed_on := rfl
#same_binders arc_printed_on _root_.Risch.Analytic.ArcG0.arc_printed_on

-- arc_notElementary_on
theorem arc_notElementary_on :
    ∀ {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ} (hxJ : x ∈ J)
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e))
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x) (hfe : ∀ᶠ t : ℝ in 𝓝 x, f t = (e.val e0 t : ℂ)),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  @_root_.Risch.Analytic.ArcG0.arc_notElementary_on
example : type_of% @arc_notElementary_on = type_of% @_root_.Risch.Analytic.ArcG0.arc_notElementary_on := rfl
#same_binders arc_notElementary_on _root_.Risch.Analytic.ArcG0.arc_notElementary_on

-- arc_notElementary_near
theorem arc_notElementary_near :
    ∀ {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {x : ℝ}
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e)),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn {x} F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) :=
  @_root_.Risch.Analytic.ArcG0.arc_notElementary_near
example : type_of% @arc_notElementary_near = type_of% @_root_.Risch.Analytic.ArcG0.arc_notElementary_near := rfl
#same_binders arc_notElementary_near _root_.Risch.Analytic.ArcG0.arc_notElementary_near

-- definedEverywhere_sound
theorem definedEverywhere_sound :
    ∀ (env : ℕ → ℝ) (t : ℝ) {d : DExpr} (_ : definedEverywhere d = true),
      CondsAt env t (defCond d) :=
  @_root_.Risch.Analytic.ArcG0.definedEverywhere_sound
example : type_of% @definedEverywhere_sound = type_of% @_root_.Risch.Analytic.ArcG0.definedEverywhere_sound := rfl

-- segAll_sound
theorem segAll_sound :
    ∀ {e : DExpr} (h : segAll e = true) (c : ℚ) (s : ℝ),
      SegOK c s e :=
  @_root_.Risch.Analytic.ArcG0.segAll_sound
example : type_of% @segAll_sound = type_of% @_root_.Risch.Analytic.ArcG0.segAll_sound := rfl
#same_binders segAll_sound _root_.Risch.Analytic.ArcG0.segAll_sound

-- wAff_usable
theorem wAff_usable :
    ∀ (α β : ℚ) (cos : Bool) {x : ℝ} (hx : |(α : ℝ) * x + β| < 1),
      ParamAt (uAff α β) (wAff α β cos) x :=
  @_root_.Risch.Analytic.ArcG0.wAff_usable
example : type_of% @wAff_usable = type_of% @_root_.Risch.Analytic.ArcG0.wAff_usable := rfl
#same_binders wAff_usable _root_.Risch.Analytic.ArcG0.wAff_usable

-- affine_printed_on
theorem affine_printed_on :
    ∀ {α β : ℚ} {cos : Bool} {e P : DExpr} {q : CheckQW} (h : checkArc α β cos e P q = true),
      (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t)
      {x | |(α : ℝ) * x + β| < 1 ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x} :=
  @_root_.Risch.Analytic.ArcG0.affine_printed_on
example : type_of% @affine_printed_on = type_of% @_root_.Risch.Analytic.ArcG0.affine_printed_on := rfl
#same_binders affine_printed_on _root_.Risch.Analytic.ArcG0.affine_printed_on

-- affine_notElementary_on
theorem affine_notElementary_on :
    ∀ {α β : ℚ} {cos : Bool} {e : DExpr} {c : ℚ} (hc : checkArcNE α β cos e c = true)
    (pr : ExprK KI → RebaseW KI) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf (uAff α β) (wAff α β cos) e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ}
    (hxJ : x ∈ J) (hx : |(α : ℝ) * x + β| < 1) (hed : e.DefinedAt e0 x),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) :=
  @_root_.Risch.Analytic.ArcG0.affine_notElementary_on
example : type_of% @affine_notElementary_on = type_of% @_root_.Risch.Analytic.ArcG0.affine_notElementary_on := rfl
#same_binders affine_notElementary_on _root_.Risch.Analytic.ArcG0.affine_notElementary_on

end B16

section B18
open Risch.Display Risch.Analytic.ArcG0 Risch.Analytic.Conic

-- §18: the checks and the transform
example (a b : List (DExpr × DExpr)) (c : List DExpr) : RootW := ⟨a, b, c⟩
example (q : DExpr) (w : ParamW) : checkCurveC q w =
  (match evalR sVar 0 w.X, evalR sVar 0 w.Y with
  | some Xs, some Ys => match evalR Xs 0 q with
    | some qX => eqR (Ys * Ys) qX
    | none => false
  | _, _ => false) := by
  rfl
example (q : DExpr) (w : ParamW) : checkRightC q w =
  (match evalR sVar 0 q with
  | none => false
  | some qx =>
    match evalQY qx w.S with
    | some Sxy =>
      match composeQY qx w.X Sxy, composeQY qx w.Y Sxy with
      | some xs, some ys => eqR xs.a sVar && eqR xs.b 0 && eqR ys.a 0 && eqR ys.b 1
      | _, _ => false
    | none => false) := by
  rfl
example (q : DExpr) (w : ParamW) : checkConic q w =
  (checkCurveC q w && checkLeft w && checkRightC q w) := by
  rfl
example (q : DExpr) (rs : RootW) : checkRoots q rs =
  (rs.rad.all (fun p => sameV p.1 (.mul q (.mul p.2 p.2))) && rs.arc.all (fun p => sameV (circ p.1) (.mul q (.mul p.2 p.2))) &&
    rs.red.all fun t => (evalR sVar 0 t).isSome) := by
  rfl
example (r : DExpr) : isOne r = match r with | .rat c => c == 1 | _ => false := rfl
example (w : ParamW) (r : DExpr) : rootS w r = if isOne r then w.Y else .mul (uX r w) w.Y := rfl
example (l : List (DExpr × DExpr)) (a : DExpr) : findR l a = l.find? fun p => sameV a p.1 := rfl
example (rs : RootW) (raw : DExpr) : argT rs raw = (rs.red.find? fun t => sameV raw t).getD raw := rfl
section
variable (w : ParamW) (rs : RootW) (a b : DExpr)
example : fwdC w rs .x = w.X := rfl
example (c : ℚ) (k : ℤ) : fwdC w rs (.rat c) = .rat c ∧ fwdC w rs (.zpow a k) = .zpow (fwdC w rs a) k := ⟨rfl, rfl⟩
example : fwdC w rs (.add a b) = .add (fwdC w rs a) (fwdC w rs b) ∧ fwdC w rs (.mul a b) = .mul (fwdC w rs a) (fwdC w rs b) ∧
    fwdC w rs (.neg a) = .neg (fwdC w rs a) ∧ fwdC w rs (.inv a) = .inv (fwdC w rs a) := ⟨rfl, rfl, rfl, rfl⟩
example (p : ℚ) : fwdC w rs (.rpow a p) = match (if p.den == 2 then findR rs.rad a else none) with
    | some b => .zpow (rootS w b.2) p.num
    | none => .rpow (fwdC w rs a) p := rfl
example : fwdC w rs (.exp a) = .exp (fwdC w rs a) ∧ fwdC w rs (.log a) = .log (fwdC w rs a) ∧ fwdC w rs (.sin a) = .sin (fwdC w rs a) ∧
    fwdC w rs (.cos a) = .cos (fwdC w rs a) ∧ fwdC w rs (.tan a) = .tan (fwdC w rs a) ∧ fwdC w rs (.cot a) = .cot (fwdC w rs a) ∧
    fwdC w rs (.sec a) = .sec (fwdC w rs a) ∧ fwdC w rs (.csc a) = .csc (fwdC w rs a) ∧ fwdC w rs (.arctan a) = .arctan (fwdC w rs a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example : fwdC w rs (.arcsin a) = match findR rs.arc a with
    | some b => .mul (.rat 2) (.arctan (argT rs (.mul (uX b.1 w) (.inv (.add (.rat 1) (rootS w b.2))))))
    | none => .arcsin (fwdC w rs a) := rfl
example : fwdC w rs (.arccos a) = match findR rs.arc a with
    | some b => .mul (.rat 2) (.arctan (argT rs (.mul (rootS w b.2) (.inv (.add (.rat 1) (uX b.1 w))))))
    | none => .arccos (fwdC w rs a) := rfl
example (i : ℕ) : fwdC w rs (.param i) = .param i ∧ fwdC w rs .pi = .pi ∧ fwdC w rs .y = .y ∧ fwdC w rs (.abs a) = .abs a ∧
    fwdC w rs (.floor a) = .floor a ∧ fwdC w rs (.sinh a) = .sinh a ∧ fwdC w rs (.cosh a) = .cosh a ∧ fwdC w rs (.tanh a) = .tanh a ∧
    fwdC w rs (.coth a) = .coth a ∧ fwdC w rs (.sech a) = .sech a ∧ fwdC w rs (.csch a) = .csch a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example : gOfC w rs a = .mul (fwdC w rs a) (derivD w.X) := rfl
end
-- where it is usable
example (q : DExpr) (x : ℝ) (i : ℕ) : envQ q x i = if i = 0 then Real.sqrt (q.val e0 x) else 0 := rfl
example (q : DExpr) (w : ParamW) (x : ℝ) : sigC q w x = (w.S).val (envQ q x) x := rfl
example (q : DExpr) (w : ParamW) (rs : RootW) (x : ℝ) : ConicAt q w rs x =
  (q.DefinedAt e0 x ∧ 0 < q.val e0 x ∧ (w.S).DefinedAt (envQ q x) x ∧ (w.X).DefinedAt e0 (sigC q w x) ∧
    (w.Y).DefinedAt e0 (sigC q w x) ∧ (∀ p ∈ rs.rad ++ rs.arc, p.1.DefinedAt e0 x ∧ p.2.DefinedAt e0 x ∧ 0 < p.2.val e0 x) ∧
    ∀ t ∈ rs.red, t.DefinedAt e0 (sigC q w x)) := rfl

-- conic_compose
theorem conic_compose :
    ∀ {q : DExpr} {w : ParamW} (hw : checkConic q w = true) (f g : ℝ → ℝ) (G : ℝ → ℝ) (x : ℝ)
    (hq : q.DefinedAt e0 x) (hpos : 0 < q.val e0 x) (hS : (w.S).DefinedAt (envQ q x) x)
    (hX : (w.X).DefinedAt e0 (sigC q w x))
    (hg : g (sigC q w x) = f ((w.X).val e0 (sigC q w x)) * deriv (fun s => (w.X).val e0 s) (sigC q w x))
    (hG : HasDerivAt G (g (sigC q w x)) (sigC q w x)),
      HasDerivAt (G ∘ sigC q w) (f x) x :=
  @_root_.Risch.Analytic.Conic.conic_compose
example : type_of% @conic_compose = type_of% @_root_.Risch.Analytic.Conic.conic_compose := rfl
#same_binders conic_compose _root_.Risch.Analytic.Conic.conic_compose

-- conic_printed_on
theorem conic_printed_on :
    ∀ {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true)
    {e P : DExpr} (he : Plain e = true) (hP : Plain P = true) {cq : CheckQW}
    (h : checkQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq = true) {I : Set ℝ}
    (hI : ∀ x ∈ I, ConicAt q w rs x ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x ∧
      SegOK cq.c (sigC q w x) (diffQ ⟨fwdC w rs P, []⟩ (gOfC w rs e) cq.intFirst)),
      (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t) I :=
  @_root_.Risch.Analytic.Conic.conic_printed_on
example : type_of% @conic_printed_on = type_of% @_root_.Risch.Analytic.Conic.conic_printed_on := rfl
#same_binders conic_printed_on _root_.Risch.Analytic.Conic.conic_printed_on

-- conic_notElementary_on
theorem conic_notElementary_on :
    ∀ {q : DExpr} {w : ParamW} {rs : RootW} (hw : checkConic q w = true) (hr : checkRoots q rs = true)
    {e : DExpr} (he : Plain e = true) (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOfC w rs e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hrun : runQ PE ιI pr (gOfC w rs e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ} (hxJ : x ∈ J)
    (hx : ConicAt q w rs x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sigC q w x) (gOfC w rs e)),
      ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) :=
  @_root_.Risch.Analytic.Conic.conic_notElementary_on
example : type_of% @conic_notElementary_on = type_of% @_root_.Risch.Analytic.Conic.conic_notElementary_on := rfl
#same_binders conic_notElementary_on _root_.Risch.Analytic.Conic.conic_notElementary_on

-- conic_segOK
theorem conic_segOK :
    ∀ {q : DExpr} {w : ParamW} {g : DExpr} {c : ℚ} {x₀ x : ℝ}
    (hσ : ContinuousOn (sigC q w) (insert x (openSegment ℝ x₀ x)))
    (hlim : (c : ℝ) ∈ closure (sigC q w '' insert x (openSegment ℝ x₀ x)))
    (hc : ∀ a ∈ segArgs g, a.DefinedAt e0 c)
    (ha : ∀ a ∈ segArgs g, ∀ t ∈ insert x (openSegment ℝ x₀ x), a.DefinedAt e0 (sigC q w t)),
      SegOK c (sigC q w x) g :=
  @_root_.Risch.Analytic.Conic.conic_segOK
example : type_of% @conic_segOK = type_of% @_root_.Risch.Analytic.Conic.conic_segOK := rfl
#same_binders conic_segOK _root_.Risch.Analytic.Conic.conic_segOK

end B18

end Adr76Check
