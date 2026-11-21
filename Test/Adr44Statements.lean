import Risch

/-!
# ADR 0044's signed-off statements and definitions, machine-checked against the repository

ADR 0044 (the parametric front end; signed off by the lead 2026-11-20 as draft v2, Appendix A).
Each theorem copy is the signed-off text (P-S0–P-S9; P-S9A from amendment A), proved by the repository theorem of the same
name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0039's
check). The definitions P-D1–P-D7 are pinned by copies of their bodies equal to the repository's
(`rfl`; `logTowerB` by induction), `ParamResult` by its constructors' types and an exhaustive `match`.
The producer P-D8 (`decideS`, `buildS`) is an untrusted helper, not signed off, and not pinned.
If a repository statement or definition drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr44_statements.py`. Docstrings are not compared.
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


universe u

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Adr44Check

open Risch Risch.Run Risch.Exp Risch.P11b Risch.M2I Risch.S2 Risch.PF
open Risch.Build (ExpLog)
open scoped Differential

/-! ## Theorems -/

-- logTowerB_iff (P-S0): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem logTowerB_iff : {n : ℕ} → (T : TowerK K n) → (logTowerB T = true ↔ T.IsLogTower) := by
  apply _root_.Risch.PF.logTowerB_iff <;> assumption

example : type_of% @logTowerB_iff = type_of% @_root_.Risch.PF.logTowerB_iff := rfl
#same_binders logTowerB_iff _root_.Risch.PF.logTowerB_iff
end

-- regularS_iff (P-S0): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem regularS_iff {n : ℕ} (T : TowerK K n) : regularS T = true ↔ IsRegularTowerK T := by
  apply _root_.Risch.PF.regularS_iff <;> assumption

example : type_of% @regularS_iff = type_of% @_root_.Risch.PF.regularS_iff := rfl
#same_binders regularS_iff _root_.Risch.PF.regularS_iff
end

-- repOfS_ok (P-S1): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem repOfS_ok {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h : repOfS e c = .ok o) :
    ∃ s : St K, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  apply _root_.Risch.PF.repOfS_ok <;> assumption

example : type_of% @repOfS_ok = type_of% @_root_.Risch.PF.repOfS_ok := rfl
#same_binders repOfS_ok _root_.Risch.PF.repOfS_ok
end

-- exists_baseS (P-S2): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
theorem exists_baseS [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  apply _root_.Risch.PF.exists_baseS <;> assumption

example : type_of% @exists_baseS.{u} = type_of% @_root_.Risch.PF.exists_baseS.{u} := rfl
#same_binders exists_baseS _root_.Risch.PF.exists_baseS
end

-- walk_repS (P-S3): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
theorem walk_repS [CharZero L] {σ : K →+* L} (hσ : ∀ c, (σ c)′ = 0) {e : ExprK K} {S : ExpLog L}
    {X : L} (hX : X′ = 1) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}
    (hw : walk e.subterms vs = .ok s) (hreg : IsRegularTowerK s.T) :
    ∃ φ, RepInvK σ e.subterms S X s φ := by
  apply _root_.Risch.PF.walk_repS <;> assumption

example : type_of% @walk_repS.{u} = type_of% @_root_.Risch.PF.walk_repS.{u} := rfl
#same_binders walk_repS _root_.Risch.PF.walk_repS
end

-- repOfS_sound (P-S4): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
theorem repOfS_sound [CharZero L] (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L), (∀ c, (σ c)′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  apply _root_.Risch.PF.repOfS_sound <;> assumption

example : type_of% @repOfS_sound.{u} = type_of% @_root_.Risch.PF.repOfS_sound.{u} := rfl
#same_binders repOfS_sound _root_.Risch.PF.repOfS_sound
end

-- towerModelS (P-S6): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem towerModelS (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  apply _root_.Risch.PF.towerModelS <;> assumption

example : type_of% @towerModelS = type_of% @_root_.Risch.PF.towerModelS := rfl
#same_binders towerModelS _root_.Risch.PF.towerModelS
end

-- adjoin_range_of_isRepS (P-S5 (helper)): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {L : Type u} [Field L] [Differential L]
theorem adjoin_range_of_isRepS {C : Type u} [Field C] [Algebra C L] (σ : K →+* L) (e : ExprK K)
    (o : RepOutK K) (hcov : ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) (S : ExpLog L) (X : L)
    (φ : LvlK K o.n →+* L) (hφ : IsRepK σ e.subterms o.T o.vals S X φ)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  apply _root_.Risch.PF.adjoin_range_of_isRepS <;> assumption

example : type_of% @adjoin_range_of_isRepS.{u} = type_of% @_root_.Risch.PF.adjoin_range_of_isRepS.{u} := rfl
#same_binders adjoin_range_of_isRepS _root_.Risch.PF.adjoin_range_of_isRepS
end

-- integrateP_sound (P-S5): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
theorem integrateP_sound (prod : ExprK K → Option RepCertK) (e : ExprK K) {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :
    (integrateP prod e).Holds κ S X := by
  apply _root_.Risch.PF.integrateP_sound <;> assumption

example : type_of% @integrateP_sound.{u} = type_of% @_root_.Risch.PF.integrateP_sound.{u} := rfl
#same_binders integrateP_sound _root_.Risch.PF.integrateP_sound
end

-- integrateP_nonvacuous (P-S7): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem integrateP_nonvacuous (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (κ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ ∧
      e.Defined ((algebraMap C L).comp κ) S X := by
  apply _root_.Risch.PF.integrateP_nonvacuous <;> assumption

example : type_of% @integrateP_nonvacuous = type_of% @_root_.Risch.PF.integrateP_nonvacuous := rfl
#same_binders integrateP_nonvacuous _root_.Risch.PF.integrateP_nonvacuous
end

-- PD_total (P-S8): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem PD_total : (PD : RunParamsK K).Total checkTowerS := by
  apply _root_.Risch.PF.PD_total <;> assumption

example : type_of% @PD_total = type_of% @_root_.Risch.PF.PD_total := rfl
#same_binders PD_total _root_.Risch.PF.PD_total
end

-- integrateP_ne_unknown (P-S8): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (hT : T.IsLogTower) (f : LvlK K n) :
    rischK₀ PD checkTowerS T f ≠ .unknown := by
  apply _root_.Risch.PF.integrateP_ne_unknown <;> assumption

example : type_of% @integrateP_ne_unknown = type_of% @_root_.Risch.PF.integrateP_ne_unknown := rfl
#same_binders integrateP_ne_unknown _root_.Risch.PF.integrateP_ne_unknown
end

-- integrateP_sound_indep (P-S9): text of ADR 0044 Appendix A (signed off 2026-11-20, draft v2)
section

theorem integrateP_sound_indep (k : ℕ) (prod : ExprK (QT k) → Option RepCertK) (e : ExprK (QT k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : QT k →+* C, (∀ i, κ (cvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X := by
  apply _root_.Risch.PF.integrateP_sound_indep <;> assumption

example : type_of% @integrateP_sound_indep = type_of% @_root_.Risch.PF.integrateP_sound_indep := rfl
#same_binders integrateP_sound_indep _root_.Risch.PF.integrateP_sound_indep
end

-- integrateP_sound_indepFQ (P-S9A): text of ADR 0044 amendment A (signed off 2026-11-21, draft v1)
section
open Risch.FF

theorem integrateP_sound_indepFQ (k : ℕ) (prod : ExprK (FQ k) → Option RepCertK) (e : ExprK (FQ k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X := by
  apply _root_.Risch.PF.integrateP_sound_indepFQ <;> assumption

example : type_of% @integrateP_sound_indepFQ = type_of% @_root_.Risch.PF.integrateP_sound_indepFQ :=
  rfl
#same_binders integrateP_sound_indepFQ _root_.Risch.PF.integrateP_sound_indepFQ
end

/-! ## Definitions (P-D1–P-D7): copies of the signed-off bodies -/

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

-- P-D1
def regularS_C {n : ℕ} (T : TowerK K n) : Bool :=
  match checkTowerS T with
  | .regular => true
  | _ => false

example : @regularS_C = @Risch.PF.regularS := rfl

-- P-D2
def repOfS_C (e : ExprK K) (c : RepCertK) : Except String (RepOutK K) := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !Risch.PF.regularS s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

example : @repOfS_C = @Risch.PF.repOfS := rfl

-- P-D3 (structural recursion: pinned by cases)
def logTowerB_C : {n : ℕ} → TowerK K n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => logTowerB_C T
  | _, .snoc _ (.exp _) => false

example : ∀ {n : ℕ} (T : TowerK K n), logTowerB_C T = Risch.PF.logTowerB T := by
  intro n T
  induction T with
  | base => rfl
  | snoc T s ih =>
    cases s with
    | log u hu => simp only [logTowerB_C, Risch.PF.logTowerB]; exact ih
    | exp b => rfl

-- P-D4
def PD_C : RunParamsK K :=
  RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))
    (fun T lc w => limitedIntegrateXK T lc w)

example : @PD_C = @Risch.PF.PD := rfl

-- P-D5: the constructors' types, and the constructor set (an exhaustive match)
example : type_of% @Risch.PF.ParamResult.ran =
    ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e : ExprK K}
      (c : RepCertK) (o : RepOutK K), Risch.PF.repOfS e c = .ok o →
      Risch.PF.logTowerB o.T = true → RischResultK o.T o.top → Risch.PF.ParamResult e := rfl

example : type_of% @Risch.PF.ParamResult.refused =
    ∀ {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e : ExprK K},
      String → Risch.PF.ParamResult e := rfl

def ctorIdx {e : ExprK K} : Risch.PF.ParamResult e → ℕ
  | .ran .. => 0
  | .refused _ => 1

-- P-D6
def integrateP_C (prod : ExprK K → Option RepCertK) (e : ExprK K) : Risch.PF.ParamResult e :=
  match prod e with
  | none => .refused "no representation offered"
  | some c =>
    match h : Risch.PF.repOfS e c with
    | .error m => .refused m
    | .ok o =>
      if hL : Risch.PF.logTowerB o.T = true then
        .ran c o h hL (rischK₀ Risch.PF.PD checkTowerS o.T o.top)
      else .refused "an exp step (S2b)"

example : @integrateP_C = @Risch.PF.integrateP := rfl

end

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

-- P-D7
def Holds_C {e : ExprK K} (κ : K →+* C) (S : ExpLog L) (X : L) :
    Risch.PF.ParamResult e → Prop
  | .ran _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .refused _ => True

example {e : ExprK K} (κ : K →+* C) (S : ExpLog L) (X : L) (r : Risch.PF.ParamResult e) :
    Holds_C κ S X r = r.Holds κ S X := by
  cases r with
  | ran c o h hL r => cases r <;> rfl
  | refused _ => rfl

end

end Adr44Check
