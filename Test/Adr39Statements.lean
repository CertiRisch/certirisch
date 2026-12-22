import Risch.BuildK.Check
import Risch.Const.CheckSpanK
import Risch.Const.F5K
import Risch.G0.Sub.Defs
import Risch.NumField.Complete
import Risch.NumField.Embed
import Risch.NumField.PlaceCheck

/-!
# ADR 0039's signed-off statements at M0 and M1, machine-checked against the repository

The statements of ADR 0039 Part 1 (D1–D4, S1′–S5, S8, S8b, S8c, S12; signed off by the lead
2026-11-17 on draft v2, Appendix A) that M0 merges. Each theorem copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0036's and ADR 0038's checks). The class fields of D1
(`ConstSpan`) and D4 (`ToRatLawful`) are pinned by their types; the definitions of D2 (`denP`,
`clearP`, `degB`, `lowFam`, `fracWidth`, `fracFrame`), D3 (`QT`, `cvar`) and D4 (`nfToRat`) by
copies of the signed-off bodies, equal to the repository's by `rfl`. If a repository statement or
definition drifts from its signed-off text, this file stops compiling. Negative control:
`scripts/test_adr39_statements.py`. Docstrings are not compared. **M1** (the lead, 2026-11-18:
pinned in the same merge) adds Part 2's statements proved at M1 (Appendix C, v3.2):
`lvlToConst_lawful`, `logStageK_ofQ`, `logStageK_dyn_ok`, `logStageK0_dyn_ok`, S9a
`integralK_holds`, and M2's `exists_realizationK` (built at M1), and **D5–D6's definitions**
(the lead, 2026-11-18): copies of the bodies equal to the repository's by `rfl` (structural
recursions by induction), `logStageK`'s M1 body with its helpers, the structures and inductives by
their constructors' types and the inductives' constructor sets by exhaustive `match`es. Later
milestones add the rest of Part 2 (S7, S9–S11, `Sound`, `Total`, `F5Model`) as they merge.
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



set_option linter.unusedVariables false

namespace Adr39Check

open Risch Risch.Run Risch.S2

/-! ## Theorems -/

-- ofConstCoords_frame (S1′): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem ofConstCoords_frame (K : Type) [Field K] [CharZero K] [ConstCoords K] (F : List K) (a : K) :
    (ConstSpan.ofConstCoords K).frame F a = ConstCoords.coords a := by
  apply _root_.Risch.S2.ofConstCoords_frame

example : type_of% @ofConstCoords_frame = type_of% @_root_.Risch.S2.ofConstCoords_frame := rfl
#same_binders ofConstCoords_frame _root_.Risch.S2.ofConstCoords_frame

-- fracFrame_lin (S2): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem fracFrame_lin {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (F : List (Frac K)) (c : Fin F.length → ℚ) :
    fracFrame F (∑ i, (c i : Frac K) * F.get i) = ∑ i, c i • fracFrame F (F.get i) := by
  apply _root_.Risch.S2.fracFrame_lin

example : type_of% @fracFrame_lin = type_of% @_root_.Risch.S2.fracFrame_lin := rfl
#same_binders fracFrame_lin _root_.Risch.S2.fracFrame_lin

-- fracFrame_inj (S3): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem fracFrame_inj {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (F : List (Frac K)) (c : Fin F.length → ℚ)
    (h : fracFrame F (∑ i, (c i : Frac K) * F.get i) = 0) : ∑ i, (c i : Frac K) * F.get i = 0 := by
  exact _root_.Risch.S2.fracFrame_inj F c h

example : type_of% @fracFrame_inj = type_of% @_root_.Risch.S2.fracFrame_inj := rfl
#same_binders fracFrame_inj _root_.Risch.S2.fracFrame_inj

-- toRatLawful_iff (D4): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem toRatLawful_iff (K : Type) [Field K] [CharZero K] [ToRat K] :
    ToRatLawful K ↔ Risch.Exp.OracleSpec.ToRatLawful K := by
  apply _root_.Risch.S2.toRatLawful_iff

example : type_of% @toRatLawful_iff = type_of% @_root_.Risch.S2.toRatLawful_iff := rfl
#same_binders toRatLawful_iff _root_.Risch.S2.toRatLawful_iff

-- toRatLawful_frac (S5): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem toRatLawful_frac {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [hK : ToRatLawful K] : ToRatLawful (Frac K) := by
  apply _root_.Risch.S2.toRatLawful_frac

example : type_of% @toRatLawful_frac = type_of% @_root_.Risch.S2.toRatLawful_frac := rfl
#same_binders toRatLawful_frac _root_.Risch.S2.toRatLawful_frac

-- evalQT_zero_none (S8): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by
  apply _root_.Risch.S2.evalQT_zero_none

example : type_of% @evalQT_zero_none = type_of% @_root_.Risch.S2.evalQT_zero_none := rfl
#same_binders evalQT_zero_none _root_.Risch.S2.evalQT_zero_none

-- evalQT_one_none (S8b): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem evalQT_one_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 1 := by
  apply _root_.Risch.S2.evalQT_one_none

example : type_of% @evalQT_one_none = type_of% @_root_.Risch.S2.evalQT_one_none := rfl
#same_binders evalQT_one_none _root_.Risch.S2.evalQT_one_none

-- evalQT_square_none (S8c): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem evalQT_square_none :
    ¬ ∃ ρ : QT 1 →+* QT 0, ρ (cvar 1 0) = cvar 0 0 ∧ ρ (cvar 1 1) = cvar 0 0 ^ 2 := by
  apply _root_.Risch.S2.evalQT_square_none

example : type_of% @evalQT_square_none = type_of% @_root_.Risch.S2.evalQT_square_none := rfl
#same_binders evalQT_square_none _root_.Risch.S2.evalQT_square_none

-- nfToRat_lawful (S12): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem nfToRat_lawful {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (a : Risch.NumField.NF P) (q : ℚ) : nfToRat a = some q ↔ a = (q : Risch.NumField.NF P) := by
  apply _root_.Risch.S2.nfToRat_lawful

example : type_of% @nfToRat_lawful = type_of% @_root_.Risch.S2.nfToRat_lawful := rfl
#same_binders nfToRat_lawful _root_.Risch.S2.nfToRat_lawful


/-! ## M1's statements (ADR 0039 Part 2, Appendix C; signed off 2026-11-18, v3.2) -/

universe u

section M1Read
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

-- lvlToConst_lawful (goal, M1): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem lvlToConst_lawful [CharZero K₀] (n : ℕ) : ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := by
  apply _root_.Risch.S2.lvlToConst_lawful

end M1Read

example : type_of% @lvlToConst_lawful = type_of% @_root_.Risch.S2.lvlToConst_lawful := rfl
#same_binders lvlToConst_lawful _root_.Risch.S2.lvlToConst_lawful

-- logStageK_ofQ (goal, M1): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem logStageK_ofQ {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
    [FastResultant K] (η₀ : K) (f : Frac K) :
    logStageK (Rat.castHom K) (FactorProducer.ofQ K) η₀ f = (logStage η₀ f).toC := by
  apply _root_.Risch.S2.logStageK_ofQ

example : type_of% @logStageK_ofQ = type_of% @_root_.Risch.S2.logStageK_ofQ := rfl
#same_binders logStageK_ofQ _root_.Risch.S2.logStageK_ofQ

section M1Stage
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

-- logStageK_dyn_ok (goal, M1): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem logStageK_dyn_ok (hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n)) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f = .no ∨
      ∃ v₀ logs roots p, logStageK (LvlK.cst n) (FactorProducer.dyn K₀ (LvlK K₀ n)) (T.D u / u) f =
        .ok v₀ logs roots ∧ checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  exact _root_.Risch.S2.logStageK_dyn_ok hlaw T u hu f hT hreg

-- logStageK0_dyn_ok (goal, M1): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem logStageK0_dyn_ok (f : Frac K₀) :
    letI : Differential K₀ := ⟨0⟩
    ∃ v₀ logs roots p, logStageK (RingHom.id K₀) (FactorProducer.dyn0 K₀) 1 f = .ok v₀ logs roots ∧
      checkOkK (RingHom.id K₀) 1 f v₀ logs roots = some p ∧ ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  exact _root_.Risch.S2.logStageK0_dyn_ok f

-- integralK_holds (S9a, goal, M1): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem integralK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n}
    (c : TowerIntegralCertK T f) (h : checkTowerIntegralK T f c = true) (ρ : RealizationK T C L) :
    HasElementaryIntegral L (ρ.ρ f) := by
  exact _root_.Risch.S2.integralK_holds c h ρ

end M1Stage

example : type_of% @logStageK_dyn_ok = type_of% @_root_.Risch.S2.logStageK_dyn_ok := rfl
#same_binders logStageK_dyn_ok _root_.Risch.S2.logStageK_dyn_ok
example : type_of% @logStageK0_dyn_ok = type_of% @_root_.Risch.S2.logStageK0_dyn_ok := rfl
#same_binders logStageK0_dyn_ok _root_.Risch.S2.logStageK0_dyn_ok
example : type_of% @integralK_holds.{u} = type_of% @_root_.Risch.S2.integralK_holds.{u} := rfl
#same_binders integralK_holds _root_.Risch.S2.integralK_holds

-- exists_realizationK (goal, M2; proved at M1, option (a)): text of ADR 0039 Appendix C
-- (signed off 2026-11-18, v3.2)
theorem exists_realizationK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    (T : TowerK K₀ n) (hT : IsRegularTowerK T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (κ : K₀ →+* C) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ρ : RealizationK T C L),
      ρ.κ = κ := by
  exact _root_.Risch.S2.exists_realizationK T hT C κ

example : type_of% @exists_realizationK.{u} = type_of% @_root_.Risch.S2.exists_realizationK.{u} := rfl
#same_binders exists_realizationK _root_.Risch.S2.exists_realizationK

/-! ## M2's statements (ADR 0039 Part 2, Appendix C; signed off 2026-11-18, v3.2) -/

open scoped Differential

section M2Stmts
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

-- rischK₀_sound (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem rischK₀_sound (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{u} P check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀ P check T f).Holds ρ := by
  apply _root_.Risch.S2.rischK₀_sound <;> assumption

-- polyIntK_deriv (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem polyIntK_deriv (p : Poly K₀) :
    (TowerK.base : TowerK K₀ 0).D (Frac.mk (RatFn.ofPoly (polyIntK p))) =
      Frac.mk (RatFn.ofPoly p) := by
  apply _root_.Risch.S2.polyIntK_deriv <;> assumption

-- ippLoop_ne_err_chk (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem ippLoop_ne_err_chk {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)
    (hchk : ∀ (p : Poly K) (b c : K), LI p.leadingCoeff = .sol b c → ippCheckX η₀ p b c = true) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K), p.natDegree < fuel → ippLoop η₀ LI fuel p acc ≠ .err := by
  apply _root_.Risch.S2.ippLoop_ne_err_chk <;> assumption

-- RunParamsK.Total.ippLoop_ne_err (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.Total.ippLoop_ne_err {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by
  apply _root_.Risch.S2.RunParamsK.Total.ippLoop_ne_err <;> assumption

-- RunParamsK.Total.run_int_or_no_of (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.Total.run_int_or_no_of {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by
  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no_of <;> assumption

-- RunParamsK.Total.run_int_or_no (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.Total.run_int_or_no {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no := by
  apply _root_.Risch.S2.RunParamsK.Total.run_int_or_no <;> assumption

-- RunParamsK.ofFP_dyn_total (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.ofFP_dyn_total {Q : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hQ : Q.Total check) :
    (RunParamsK.ofFP (FactorProducer.dyn0 K₀) (fun n => FactorProducer.dyn K₀ (LvlK K₀ n))
      (fun T lc w => Q.LI T lc w)).Total check := by
  apply _root_.Risch.S2.RunParamsK.ofFP_dyn_total <;> assumption

-- rischK₀_total_log (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem rischK₀_total_log (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.Total check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀ P check T f ≠ .unknown := by
  apply _root_.Risch.S2.rischK₀_total_log <;> assumption

-- RunParamsK.ofQ_sound (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.ofQ_sound : RunParamsK.Sound.{u} RunParamsK.ofQ checkQ := by
  apply _root_.Risch.S2.RunParamsK.ofQ_sound <;> assumption

-- RunParamsK.ofQ_total (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RunParamsK.ofQ_total : RunParamsK.ofQ.Total checkQ := by
  apply _root_.Risch.S2.RunParamsK.ofQ_total <;> assumption

-- RischResult.toK_holds (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem RischResult.toK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L)
    (r : RischResult T f) : r.toK.Holds ρ.toK ↔ r.Holds ρ := by
  apply _root_.Risch.S2.RischResult.toK_holds <;> assumption

-- rischK₀_ofQ (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem rischK₀_ofQ {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) :
    (risch T f).toK = rischK₀ RunParamsK.ofQ checkQ T f := by
  apply _root_.Risch.S2.rischK₀_ofQ <;> assumption

-- runXK_exp (M2): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem runXK_exp {K₀' : Type} [Field K₀'] [DecidableEq K₀'] [CharZero K₀']
    (P : RunParamsK K₀') {n : ℕ} (T : TowerK K₀' n) (b : LvlK K₀' n)
    (f : LvlK K₀' (n + 1)) : runXK P (T.snoc (.exp b)) f = .notYetImplemented := by
  apply _root_.Risch.S2.runXK_exp

end M2Stmts

example : type_of% @rischK₀_sound.{u} = type_of% @_root_.Risch.S2.rischK₀_sound.{u} := rfl
#same_binders rischK₀_sound _root_.Risch.S2.rischK₀_sound
example : type_of% @polyIntK_deriv = type_of% @_root_.Risch.S2.polyIntK_deriv := rfl
#same_binders polyIntK_deriv _root_.Risch.S2.polyIntK_deriv
example : type_of% @ippLoop_ne_err_chk = type_of% @_root_.Risch.S2.ippLoop_ne_err_chk := rfl
#same_binders ippLoop_ne_err_chk _root_.Risch.S2.ippLoop_ne_err_chk
example : type_of% @RunParamsK.Total.ippLoop_ne_err = type_of% @_root_.Risch.S2.RunParamsK.Total.ippLoop_ne_err := rfl
#same_binders RunParamsK.Total.ippLoop_ne_err _root_.Risch.S2.RunParamsK.Total.ippLoop_ne_err
example : type_of% @RunParamsK.Total.run_int_or_no_of = type_of% @_root_.Risch.S2.RunParamsK.Total.run_int_or_no_of := rfl
#same_binders RunParamsK.Total.run_int_or_no_of _root_.Risch.S2.RunParamsK.Total.run_int_or_no_of
example : type_of% @RunParamsK.Total.run_int_or_no = type_of% @_root_.Risch.S2.RunParamsK.Total.run_int_or_no := rfl
#same_binders RunParamsK.Total.run_int_or_no _root_.Risch.S2.RunParamsK.Total.run_int_or_no
example : type_of% @RunParamsK.ofFP_dyn_total = type_of% @_root_.Risch.S2.RunParamsK.ofFP_dyn_total := rfl
#same_binders RunParamsK.ofFP_dyn_total _root_.Risch.S2.RunParamsK.ofFP_dyn_total
example : type_of% @rischK₀_total_log = type_of% @_root_.Risch.S2.rischK₀_total_log := rfl
#same_binders rischK₀_total_log _root_.Risch.S2.rischK₀_total_log
example : type_of% @RunParamsK.ofQ_sound.{u} = type_of% @_root_.Risch.S2.RunParamsK.ofQ_sound.{u} := rfl
#same_binders RunParamsK.ofQ_sound _root_.Risch.S2.RunParamsK.ofQ_sound
example : type_of% @RunParamsK.ofQ_total = type_of% @_root_.Risch.S2.RunParamsK.ofQ_total := rfl
#same_binders RunParamsK.ofQ_total _root_.Risch.S2.RunParamsK.ofQ_total
example : type_of% @RischResult.toK_holds.{u} = type_of% @_root_.Risch.S2.RischResult.toK_holds.{u} := rfl
#same_binders RischResult.toK_holds _root_.Risch.S2.RischResult.toK_holds
example : type_of% @rischK₀_ofQ = type_of% @_root_.Risch.S2.rischK₀_ofQ := rfl
#same_binders rischK₀_ofQ _root_.Risch.S2.rischK₀_ofQ
example : type_of% @runXK_exp = type_of% @_root_.Risch.S2.runXK_exp := rfl
#same_binders runXK_exp _root_.Risch.S2.runXK_exp

/-! ## M2: `RunParamsK.Sound` and `RunParamsK.Total` (D6, signed off), pinned by their fields' types -/

example : type_of% @RunParamsK.Sound.stage_no.{u} = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Sound.{u} P check →
    ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
        [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
        ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := rfl
example : type_of% @RunParamsK.Sound.LI_no.{u} = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Sound.{u} P check →
    ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
      P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
        [Differential L] [Algebra C L] (ρ : RealizationK T C L),
        ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w := rfl
example : type_of% @RunParamsK.Sound.check_relation.{u} = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Sound.{u} P check →
    ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
      ¬ IsRegularTowerK T := rfl
example : type_of% @RunParamsK.Sound.check_regular.{u} = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Sound.{u} P check →
    ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T := rfl
example : type_of% @RunParamsK.Total.stage_ok = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Total P check →
    ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
        ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := rfl
example : type_of% @RunParamsK.Total.stage0_ok = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Total P check →
    ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
      (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := rfl
example : type_of% @RunParamsK.Total.LI_ne_fail = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Total P check →
    ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.LI T lc (T.D u / u) ≠ .fail := rfl
example : type_of% @RunParamsK.Total.LI_sol_ok = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Total P check →
    ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
      (b c : LvlK K₀ n), (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true := rfl
example : type_of% @RunParamsK.Total.check_ne_failed = ∀ {K₀ : Type} [inst : Field K₀] [inst_1 : DecidableEq K₀] [inst_2 : CharZero K₀]
    {P : RunParamsK K₀} {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T},
    RunParamsK.Total P check →
    ∀ {n} (T : TowerK K₀ n), check T ≠ .failed := rfl

/-- `RischResult.toK` (D6, signed off; Appendix C v3.2), a copy that must equal the repository's. -/
def C_RischResult_toK {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → RischResultK T f
  | .integral c h => .integral c.toK ((checkTowerIntegralK_ofQ T f c).trans h)
  | .notElementary => .notElementary
  | .unknown _ => .unknown
  | .invalidTower w => .invalidTower w.toK

example : @C_RischResult_toK = @_root_.Risch.RischResult.toK := rfl

/-! ## M4's statements (ADR 0039 Part 1 Appendix A, S7; Part 2 Appendix C v3.2) -/

section M4Stmts

-- evalQT_exists (S7, M4): text of ADR 0039 Appendix A (signed off 2026-11-17, draft v2)
theorem evalQT_exists {C : Type} [Field C] [CharZero C] (k : ℕ) (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) : ∃ ρ : QT k →+* C, ∀ i, ρ (cvar k i) = γ i := by
  apply _root_.Risch.S2.evalQT_exists <;> assumption

-- exists_realizationK_QT (M4): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem exists_realizationK_QT (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : IsRegularTowerK T)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (RealizationK T C L) := by
  apply _root_.Risch.S2.exists_realizationK_QT <;> assumption

-- notElem_transfer_indep (S11, M4): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem notElem_transfer_indep (k : ℕ) (P : RunParamsK (QT k))
    (check : {n : ℕ} → (T : TowerK (QT k) n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{0} P check) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (f : LvlK (QT k) n) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (γ : Fin (k + 1) → C) (M : F5Model k T C L γ)
    (h : rischK₀ P check T f = .notElementary) :
    (∃ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) ∧
        ∀ j, σ (LvlK.gens n j) = M.gen j) ∧
      ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
        (∀ j, σ (LvlK.gens n j) = M.gen j) → ¬ HasElementaryIntegralAnyConstants L (σ f) := by
  apply _root_.Risch.S2.notElem_transfer_indep <;> assumption

-- F5Model.ofRealizationK (M4): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem F5Model.ofRealizationK (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) (γ : Fin (k + 1) → C)
    (hκ : ∀ i, ρ.κ (cvar k i) = γ i) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ M : F5Model k T C L γ, ∀ j, M.gen j = ρ.ρ (LvlK.gens n j) := by
  apply _root_.Risch.S2.F5Model.ofRealizationK <;> assumption

-- exists_F5Model (M4): text of ADR 0039 Appendix C (signed off 2026-11-18, v3.2)
theorem exists_F5Model (k : ℕ) {n : ℕ} (T : TowerK (QT k) n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (F5Model k T C L γ) := by
  apply _root_.Risch.S2.exists_F5Model <;> assumption

end M4Stmts

example : type_of% @evalQT_exists = type_of% @_root_.Risch.S2.evalQT_exists := rfl
#same_binders evalQT_exists _root_.Risch.S2.evalQT_exists
example : type_of% @exists_realizationK_QT = type_of% @_root_.Risch.S2.exists_realizationK_QT := rfl
#same_binders exists_realizationK_QT _root_.Risch.S2.exists_realizationK_QT
example : type_of% @notElem_transfer_indep = type_of% @_root_.Risch.S2.notElem_transfer_indep := rfl
#same_binders notElem_transfer_indep _root_.Risch.S2.notElem_transfer_indep
example : type_of% @F5Model.ofRealizationK = type_of% @_root_.Risch.S2.F5Model.ofRealizationK := rfl
#same_binders F5Model.ofRealizationK _root_.Risch.S2.F5Model.ofRealizationK
example : type_of% @exists_F5Model = type_of% @_root_.Risch.S2.exists_F5Model := rfl
#same_binders exists_F5Model _root_.Risch.S2.exists_F5Model

/-! ## M4: `F5Model` (signed off, Appendix C v3.2), pinned by its fields' types and constructor -/

example : type_of% @_root_.Risch.S2.F5Model.indep = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C},
    F5Model k T C L γ → AlgebraicIndependent ℚ γ := rfl
example : type_of% @_root_.Risch.S2.F5Model.gen = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C},
    F5Model k T C L γ → Fin (n + 1) → L := rfl
example : type_of% @_root_.Risch.S2.F5Model.gen_indep = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C} (self : F5Model k T C L γ),
    AlgebraicIndependent C self.gen := rfl
example : type_of% @_root_.Risch.S2.F5Model.eqns = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C} (self : F5Model k T C L γ),
    ∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
      (∀ j, σ (LvlK.gens n j) = self.gen j) → ∀ j, σ (T.D (LvlK.gens n j)) = (self.gen j)′ := rfl
example : type_of% @_root_.Risch.S2.F5Model.const = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C},
    F5Model k T C L γ → ∀ c : C, (algebraMap C L c)′ = 0 := rfl
example : type_of% @_root_.Risch.S2.F5Model.constants = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C},
    F5Model k T C L γ → ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range := rfl
example : type_of% @_root_.Risch.S2.F5Model.top = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C} (self : F5Model k T C L γ),
    IntermediateField.adjoin C (Set.range self.gen) = ⊤ := rfl
-- exactly these seven fields, in this order
example : type_of% @_root_.Risch.S2.F5Model.mk = ∀ {k : ℕ} {n : ℕ} {T : TowerK (QT k) n}
    {C L : Type} [inst : Field C] [inst_1 : CharZero C] [inst_2 : Field L] [inst_3 : Differential L]
    [inst_4 : Algebra C L] {γ : Fin (k + 1) → C},
    AlgebraicIndependent ℚ γ → ∀ (gen : Fin (n + 1) → L), AlgebraicIndependent C gen →
    (∀ σ : LvlK (QT k) n →+* L, (∀ i, σ (LvlK.cst n (cvar k i)) = algebraMap C L (γ i)) →
      (∀ j, σ (LvlK.gens n j) = gen j) → ∀ j, σ (T.D (LvlK.gens n j)) = (gen j)′) →
    (∀ c : C, (algebraMap C L c)′ = 0) → (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) →
    IntermediateField.adjoin C (Set.range gen) = ⊤ → F5Model k T C L γ := rfl

/-! ## D1 and D4: the class fields -/

example : type_of% @ConstSpan.frame_lin = ∀ {K : Type} [inst : Field K] [inst_1 : CharZero K]
    [self : ConstSpan K] (F : List K) (c : Fin F.length → ℚ),
    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = ∑ i, c i • ConstSpan.frame F (F.get i) := rfl
example : type_of% @ConstSpan.frame_inj = ∀ {K : Type} [inst : Field K] [inst_1 : CharZero K]
    [self : ConstSpan K] (F : List K) (c : Fin F.length → ℚ),
    ConstSpan.frame F (∑ i, (c i : K) * F.get i) = 0 → ∑ i, (c i : K) * F.get i = 0 := rfl
example : type_of% @ConstSpan.frame = ∀ {K : Type} [inst : Field K] [inst_1 : CharZero K]
    [self : ConstSpan K] (F : List K), K → Fin (ConstSpan.width F) → ℚ := rfl
example : type_of% @ToRatLawful.ratCast = ∀ {K : Type} [inst : Field K] [inst_1 : CharZero K]
    [inst_2 : ToRat K] [self : ToRatLawful K] (q : ℚ), ToRat.toRat? (q : K) = some q := rfl
example : type_of% @ToRatLawful.sound = ∀ {K : Type} [inst : Field K] [inst_1 : CharZero K]
    [inst_2 : ToRat K] [self : ToRatLawful K] (a : K) (q : ℚ),
    ToRat.toRat? a = some q → a = (q : K) := rfl

/-! ## D2, D3, D4: the definitions (signed-off bodies) -/

section FracSpan
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

def C_denP (F : List (Frac K)) : Poly K := F.foldr (fun f d => f.1.den * d) 1

/-- `a·D` as a polynomial (`0` if it is not one: outside the span; the frame is only claimed on
the span). -/
def C_clearP (F : List (Frac K)) (a : Frac K) : Poly K :=
  let b := a * Frac.ofP (C_denP F)
  if b.1.den = 1 then b.1.num else 0

/-- The degree bound. -/
def C_degB (F : List (Frac K)) : ℕ := (F.map fun f => (C_clearP F f).natDegree).foldr max 0

/-- The coefficient family one level down. -/
def C_lowFam (F : List (Frac K)) : List K :=
  (F.map fun f => (List.range (C_degB F + 1)).map fun j => (C_clearP F f).coeff j).flatten

def C_fracWidth (F : List (Frac K)) : ℕ := (C_degB F + 1) * ConstSpan.width (C_lowFam F)

def C_fracFrame (F : List (Frac K)) (a : Frac K) (i : Fin (C_fracWidth F)) : ℚ :=
  let w := ConstSpan.width (C_lowFam F)
  if h : 0 < w then ConstSpan.frame (C_lowFam F) ((C_clearP F a).coeff (i.val / w)) ⟨i.val % w, Nat.mod_lt _ h⟩
  else 0


end FracSpan

example : @C_denP = @denP := rfl
example : @C_clearP = @clearP := rfl
example : @C_degB = @degB := rfl
example : @C_lowFam = @lowFam := rfl
example : @C_fracWidth = @fracWidth := rfl
example : @C_fracFrame = @fracFrame := rfl

def C_QT (k : ℕ) : Type := LvlK ℚ k
example : C_QT = QT := rfl

def C_cvar : (k : ℕ) → Fin (k + 1) → QT k
  | 0, _ => LvlK.x 0
  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (C_cvar k j)) i

-- structural recursion: equal by induction (not by a top-level `rfl`)
example : ∀ k i, C_cvar k i = cvar k i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; simp only [C_cvar, cvar, ih]

def C_nfToRat {P : CompPoly.Extension.ExtensionParams ℚ} (a : Risch.NumField.NF P) : Option ℚ :=
  if h : 0 < P.d then
    if ∀ i : Fin P.d, i.val ≠ 0 → Risch.NumField.NF.coord a i = 0 then
      some (Risch.NumField.NF.coord a ⟨0, h⟩) else none
  else none

example : @C_nfToRat = @nfToRat := rfl

/-! ## D5–D6: the definitions (signed-off bodies; the lead, 2026-11-18: pinned in M1's merge)

Copies of the repository's bodies (each equal to Appendices A and C's text, whitespace normalized,
except `logStageK`, whose body is M1's: its signature is Appendix C's, and its body and helpers are
pinned as built), each equal to the repository's by `rfl` (structural recursions by induction).
The structures and inductives are pinned by their constructors' types, and the inductives' constructor
sets by an exhaustive `match`. -/

namespace D6
open Risch.S2 CompPoly

/-! ### `Risch/Const/LogK.lean` -/

open Risch Risch.Run
open scoped Differential
set_option linter.unusedSectionVars false
section RootC
variable {K₀ : Type*} [Field K₀] [DecidableEq K₀]
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def C_rootOkC (ι : K₀ →+* K) (rs : RootSumC K₀ K) : Bool :=
  decide (rs.R ≠ 0) && decide (1 ≤ rs.R.natDegree) && decide (rs.R.eval 0 ≠ 0) &&
  decide (rs.u * rs.R + rs.v * CompPoly.CPolynomial.derivative rs.R = 1) &&
  decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&
  decide (rs.g = 0 ∨ rs.g.natDegree < rs.R.natDegree) &&
  decide (rs.S * rs.A - CompPoly.CPolynomial.C rs.B =
    CompPoly.CPolynomial.mapRingHom ι rs.R * rs.Q) &&
  decide (CompPoly.CPolynomial.C (ι rs.e) * CompPoly.CPolynomial.X * dz rs.S * rs.A =
    rs.g + CompPoly.CPolynomial.mapRingHom ι rs.R * rs.H)

end RootC
section PS
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
def C_psNextK (e : ℕ → K₀) (n k : ℕ) (ps : List K₀) : K₀ :=
  if k = 0 then (n : K₀) else
    (-1) ^ (k + 1) * k * e k -
      ∑ i ∈ Finset.range (k + 1), if 0 < i ∧ i < k then (-1) ^ i * e i * ps.getD (k - i) 0 else 0

def C_psListK (e : ℕ → K₀) (n : ℕ) : ℕ → List K₀
  | 0 => []
  | k + 1 => C_psListK e n k ++ [psNextK e n k (C_psListK e n k)]

def C_esymmK (r : Poly K₀) (i : ℕ) : K₀ :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

def C_powerSumsK (r : Poly K₀) : List K₀ := psListK (esymmK r) r.natDegree r.natDegree

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def C_contribK (ι : K₀ →+* K) (rs : RootSumC K₀ K) : K :=
  (∑ j ∈ Finset.range rs.R.natDegree, ι ((powerSumsK rs.R).getD j 0) * rs.g.coeff j) /
    (ι rs.e * rs.B)

def C_RootSumC_map {K' : Type} [Field K'] [DecidableEq K'] (φ : K →+* K') (rs : RootSumC K₀ K) :
    RootSumC K₀ K' :=
  ⟨rs.R, CompPoly.CPolynomial.mapRingHom φ rs.S, rs.u, rs.v,
    CompPoly.CPolynomial.mapRingHom φ rs.A, φ rs.B, CompPoly.CPolynomial.mapRingHom φ rs.Q, rs.e,
    CompPoly.CPolynomial.mapRingHom φ rs.g, CompPoly.CPolynomial.mapRingHom φ rs.H⟩

end PS
section Cert
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_checkTowerIntegralK {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (c : TowerIntegralCertK T f) :
    Bool :=
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  c.logs.all (fun cu => decide (cu.1 ≠ 0) && decide (cu.2 ≠ 0)) &&
  c.roots.all (rootOkC (LvlK.cst n)) &&
  decide (f = T.D c.v + (c.logs.map fun cu => LvlK.cst n cu.1 * (T.D cu.2 / cu.2)).sum +
    (c.roots.map (contribK (LvlK.cst n))).sum)

def C_TowerIntegralCert_toK {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) :
    TowerIntegralCertK T f :=
  ⟨c.v, c.logs, c.roots.map RootSumC.ofQ⟩

end Cert

/-! ### `Risch/Const/Reader.lean` -/

open Risch Risch.Run
set_option linter.unusedSectionVars false
section Read
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
def C_fracToConst {K : Type} [Field K] [DecidableEq K] (r : K → Option K₀) (f : Frac K) :
    Option K₀ :=
  if f.1.num.natDegree = 0 ∧ f.1.den.natDegree = 0 then r (f.1.num.coeff 0 / f.1.den.coeff 0)
  else none

def C_lvlToConst [CharZero K₀] : (n : ℕ) → LvlK K₀ n → Option K₀
  | 0 => fracToConst (K := K₀) some
  | n + 1 => fracToConst (K := LvlK K₀ n) (C_lvlToConst n)

@[reducible] def C_lvlToConstInst [CharZero K₀] (n : ℕ) : ToConst K₀ (LvlK K₀ n) := ⟨lvlToConst n⟩

end Read
section Read2
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [ToConst K₀ K]
def C_readMonicK (R : Poly K) : Option (Poly K₀) :=
  let cs := (List.range (R.natDegree + 1)).map fun i =>
    (ToConst.toConst? (R.coeff i / R.leadingCoeff) : Option K₀)
  if cs.any Option.isNone then none else
    some (CompPoly.CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)

end Read2
def C_FactorProducer_ofQ (K : Type) [Field K] [DecidableEq K] [ToRat K] : FactorProducer ℚ K :=
  ⟨readMonic, sqfreeQ, Poly.fastRationalRoots, fun rest => [rest]⟩

def C_FactorProducer_dyn (K₀ : Type) [Field K₀] [DecidableEq K₀] (K : Type) [Field K]
    [DecidableEq K] [ToConst K₀ K] : FactorProducer K₀ K :=
  ⟨readMonicK, fun R => CompPoly.CPolynomial.divR R
      (CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R)),
    fun _ => [], fun rest => [rest]⟩

def C_selfConst (K₀ : Type) : ToConst K₀ K₀ := ⟨some⟩

section Self
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_FactorProducer_dyn0 (K₀ : Type) [Field K₀] [DecidableEq K₀] : FactorProducer K₀ K₀ :=
  @FactorProducer.dyn K₀ _ _ K₀ _ _ (selfConst K₀)

end Self

/-! ### `Risch/Const/RunK.lean` -/

open Risch Risch.Run
open scoped Differential
set_option linter.unusedSectionVars false
section Run
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_RunResG_toC {F : Type} [Field F] [DecidableEq F] : RunResG F → RunResC ℚ F
  | .int v logs roots => .int v logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .internalError => .internalError
  | .notYetImplemented => .notYetImplemented

def C_LogRes_toC {K : Type} [Field K] [DecidableEq K] : LogRes K → LogResC ℚ K
  | .ok v₀ logs roots _ => .ok v₀ logs (roots.map RootSumC.ofQ)
  | .no => .no
  | .err => .err

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def C_remK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Frac K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  f - v₀′ - (logs.map fun cu => Frac.C (ι cu.1) * (cu.2′ / cu.2)).sum -
    (roots.map (contribK (Frac.C.comp ι))).sum

def C_checkOkK (ι : K₀ →+* K) (η₀ : K) (f v₀ : Frac K) (logs : List (K₀ × Frac K))
    (roots : List (RootSumC K₀ (Frac K))) : Option (Poly K) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  if roots.all (rootOkC (Frac.C.comp ι)) then ippEntryX (remK ι η₀ f v₀ logs roots).1 else none

def C_stepRunK (ι : K₀ →+* K) (stage : LogResC K₀ K) (η₀ : K) (f : Frac K) (LI : K → LIAnswer K)
    (down : K → RunResC K₀ K) : RunResC K₀ (Frac K) :=
  match stage with
  | .no => .no
  | .err => .internalError
  | .ok v₀ logs roots =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => .internalError
    | some p =>
    match ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | .no => .no
    | .err => .internalError
    | .done a₀ acc =>
      match down a₀ with
      | .int v' logs' roots' =>
        .int (v₀ + acc + Frac.C v') (logs ++ logs'.map fun cu => (cu.1, Frac.C cu.2))
          (roots ++ roots'.map (RootSumC.map Frac.C))
      | .no => .no
      | .internalError => .internalError
      | .notYetImplemented => .notYetImplemented

variable [ToRat K] [FastResultant K]
end Run
section Tower
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_polyIntK (p : Poly K₀) : Poly K₀ :=
  CompPoly.CPolynomial.ofArray ((List.range (p.natDegree + 2)).map fun i =>
    if i = 0 then 0 else p.coeff (i - 1) / i).toArray

def C_baseRunK (stage0 : Frac K₀ → LogResC K₀ K₀) (f : Frac K₀) : RunResC K₀ (Frac K₀) :=
  letI : Differential K₀ := ⟨0⟩
  match stage0 f with
  | .ok v₀ logs roots =>
    match checkOkK (RingHom.id K₀) 1 f v₀ logs roots with
    | some p => .int (v₀ + Frac.mk (RatFn.ofPoly (polyIntK p))) logs roots
    | none => .internalError
  | .no => .internalError
  | .err => .internalError

def C_runXK (P : RunParamsK K₀) : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → RunResC K₀ (LvlK K₀ n)
  | 0, .base, f => baseRunK P.stage0 f
  | _, .snoc T (.log u _), f =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    stepRunK (LvlK.cst _) (P.stage T u f) (T.D u / u) f (fun lc => P.LI T lc (T.D u / u))
      (C_runXK P T)
  | _, .snoc _ (.exp _), _ => .notYetImplemented

def C_RunParamsK_ofQ : RunParamsK ℚ where
  stage0 f := letI : Differential ℚ := ⟨0⟩; (logStage (1 : ℚ) f).toC
  stage T u f := letI : Differential (Lvl _) := ⟨T.D⟩; (logStage (T.D u / u) f).toC
  LI T lc w := limitedIntegrateX T lc w

end Tower

/-! ### `Risch/Const/StageK.lean` -/

open Risch Risch.Run Polynomial CompPoly Risch.Rde
open scoped Differential
set_option linter.unusedSectionVars false
section Producer
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def C_unitTestK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) (c : Poly K) :
    UnitTestC K₀ K :=
  let RK := CPolynomial.mapRingHom ι R
  let x := xgcdUFuel (c.val.size + RK.val.size + 1) c RK 1 0 0 1
  if x.1 = 0 then .fail else
  if x.1.natDegree = 0 then
    let inv := eRed RK (CPolynomial.C (x.1.coeff 0)⁻¹ * x.2.1)
    if eRed RK (c * inv) = 1 then .unit inv else .fail
  else
    let gm := CPolynomial.C x.1.leadingCoeff⁻¹ * x.1
    match fp.read gm with
    | none => .fail
    | some G =>
      let H := CPolynomial.divR R G
      if G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R then
        .split G H
      else .fail

def C_dynRemK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ℕ → List (Poly K) → List (Poly K) → DynGcdC K₀ K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let p := tTrim p
    let q := tTrim q
    if p.length < q.length then .gcd p else
    match q.getLast? with
    | none => .fail
    | some lq =>
      match unitTestK ι fp R lq with
      | .unit li =>
        let c := eRed (CPolynomial.mapRingHom ι R) (p.getLastD 0 * li)
        C_dynRemK ι fp R fuel
          (tSubShift (CPolynomial.mapRingHom ι R) p q c (p.length - q.length)).dropLast q
      | .split G H => .split G H
      | .fail => .fail

def C_dynGcdK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ℕ → List (Poly K) → List (Poly K) → DynGcdC K₀ K
  | 0, _, _ => .fail
  | fuel + 1, p, q =>
    let q := tTrim q
    if q = [] then
      let p := tTrim p
      match p.getLast? with
      | none => .fail
      | some lp =>
        match unitTestK ι fp R lp with
        | .unit li => .gcd (p.map fun x => eRed (CPolynomial.mapRingHom ι R) (x * li))
        | .split G H => .split G H
        | .fail => .fail
    else
      match dynRemK ι fp R (p.length + 1) p q with
      | .gcd r => C_dynGcdK ι fp R fuel q r
      | .split G H => .split G H
      | .fail => .fail

def C_monicK (R : Poly K₀) : Poly K₀ := CPolynomial.C R.leadingCoeff⁻¹ * R

def C_factorWitnessOkK (rest : Poly K₀) (Rs : List (Poly K₀)) : Bool :=
  decide (Rs ≠ []) && Rs.all (fun Ri => decide (1 ≤ Ri.natDegree)) &&
    decide ((Rs.map monicK).prod = rest)

def C_factorsOfK (rest : Poly K₀) (Rs : List (Poly K₀)) : List (Poly K₀) :=
  if factorWitnessOkK rest Rs then Rs.map monicK else [rest]

def C_linK (rts : List K₀) : Poly K₀ :=
  rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1

def C_logOfRootK (ι : K₀ →+* K) (a B d : Poly K) (c : K₀) : K₀ × Frac K :=
  (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (ι c) * B))))

variable [Differential K]
def C_rootSumOfSK (ι : K₀ →+* K) (η₀ : K) (R : Poly K₀) (S : List (Poly K)) :
    Option (RootSumC K₀ (Frac K)) :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let SF := tToZ S R.natDegree
  let RF := CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) R
  let x := xgcdUFuel (SF.val.size + RF.val.size + 1) SF RF 1 0 0 1
  let y := xgcdUFuel (R.val.size + R.val.size + 1) R (CPolynomial.derivative R) 1 0 0 1
  if x.1 = 0 ∨ x.1.natDegree ≠ 0 ∨ y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
  let P := CPolynomial.X * dz SF * x.2.1
  some ⟨R, SF, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
    x.2.1, x.1.coeff 0, -x.2.2, 1, CPolynomial.modU P RF, CPolynomial.divR P RF⟩

def C_rootSumsBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) :
    ℕ → Poly K₀ → Option (List (RootSumC K₀ (Frac K)))
  | 0, _ => none
  | fuel + 1, R =>
    match dynGcdK ι fp R (d.natDegree + 2) (tConst d) (tRT (CPolynomial.mapRingHom ι R) a B) with
    | .gcd S => (rootSumOfSK ι η₀ R S).map fun rs => [rs]
    | .split G H =>
      match C_rootSumsBK ι fp η₀ a B d fuel G, C_rootSumsBK ι fp η₀ a B d fuel H with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
    | .fail => none

def C_logPartBodyBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) (Rm : Poly K₀) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumsBK ι fp η₀ a B d Ri.natDegree Ri).map
    fun rss => (logs, rss.flatten)

def C_logPartBK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyBK ι fp η₀ a B d)

def C_rootSumFK (ι : K₀ →+* K) (η₀ : K) (a B d R : Poly K) (Ri : Poly K₀) :
    Option (RootSumC K₀ (Frac K)) :=
  let RK := CPolynomial.mapRingHom ι Ri
  let m := multIn R RK
  let qT : List (Poly K) := (List.range (max a.natDegree B.natDegree + 1)).map fun i =>
    CPolynomial.C (a.coeff i) - CPolynomial.X * CPolynomial.C (B.coeff i)
  let prs := subresPRS (tConst d) qT
  match prs.find? (fun r => r.length == m + 1) with
  | none => none
  | some G =>
    let Gr := G.map (eRed RK)
    match eInv RK (tLc Gr) with
    | none => none
    | some li =>
      let y := xgcdUFuel (Ri.val.size + Ri.val.size + 1) Ri (CPolynomial.derivative Ri) 1 0 0 1
      if y.1 = 0 ∨ y.1.natDegree ≠ 0 then none else
      (fastEvid (CPolynomial.C η₀) RK (CPolynomial.mapRingHom ((Frac.C : K →+* Frac K).comp ι) Ri) Ri.natDegree d
          (Gr.map fun e => eRed RK (e * li))).map fun w =>
        ⟨Ri, w.S, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.1, CPolynomial.C (y.1.coeff 0)⁻¹ * y.2.2,
          w.A, w.B, w.Q, 1, w.g, w.H⟩

def C_logPartBodyFK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K)
    (Rm : Poly K₀) : Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  let Rq := fp.sqfree Rm
  let rts := fp.roots Rq
  let logs := rts.map (logOfRootK ι a B d)
  let rest := CPolynomial.divR Rq (linK rts)
  if rest.natDegree = 0 then some (logs, []) else
  ((factorsOfK rest (fp.factors rest)).mapM fun Ri => rootSumFK ι η₀ a B d R Ri).map
    fun rss => (logs, rss)

def C_logPartFK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d R : Poly K) :
    Option (List (K₀ × Frac K) × List (RootSumC K₀ (Frac K))) :=
  (fp.read R).bind (logPartBodyFK ι fp η₀ a B d R)

end Producer
section Stage
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
def C_logInputsK (η₀ : K) (ghr : RatFn K × RatFn K × RatFn K) : Poly K × Poly K × Poly K × Poly K :=
  let η : Poly K := CPolynomial.C η₀
  let qad := residueInputsX ghr.2.1
  let B := Poly.polyDM η qad.2.2
  (qad.2.1, B, qad.2.2, rtResultantM qad.2.1 B qad.2.2)

def C_logStageTailK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : LogResC K₀ K :=
  match logPartBK ι fp η₀ I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => .err
  | some (logs, roots) =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => .err
    | some _ => .ok v₀ logs roots

def C_logStageFastK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (I : Poly K × Poly K × Poly K × Poly K) (v₀ : Frac K) : Option (LogResC K₀ K) :=
  match logPartFK ι fp η₀ I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => none
  | some (logs, roots) =>
    match checkOkK ι η₀ f v₀ logs roots with
    | none => none
    | some _ => some (.ok v₀ logs roots)

def C_logStageK (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K) : LogResC K₀ K :=
  let ghr := RatFn.hermiteReduceM (CPolynomial.C η₀) f.1
  let I := logInputsK η₀ ghr
  let v₀ := Frac.mk ghr.1
  if 0 < I.2.2.1.natDegree ∧ monicConstB I.2.2.2 = false then .no else
  match logStageFastK ι fp η₀ f I v₀ with
  | some r => r
  | none => logStageTailK ι fp η₀ f I v₀

end Stage
section OfQ
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
variable [Differential K]
end OfQ
section StageOfQ
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
end StageOfQ
section Params
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_RunParamsK_ofFP (fp0 : FactorProducer K₀ K₀) (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n))
    (LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)) :
    RunParamsK K₀ where
  stage0 f := letI : Differential K₀ := ⟨0⟩; logStageK (RingHom.id K₀) fp0 1 f
  stage T u f := letI : Differential (LvlK K₀ _) := ⟨T.D⟩; logStageK (LvlK.cst _) (fp _) (T.D u / u) f
  LI := LI

end Params

/-! ### `Risch/Const/RealK.lean` -/

open Risch Risch.Run
open scoped Differential
set_option linter.unusedSectionVars false
section Real
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
def C_Realization_toK {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (R : Realization T C L) : RealizationK T C L where
  ρ := R.ρ
  κ := Rat.castHom C
  cst c := by
    rw [cst_eq_cast, map_ratCast, Rat.coe_castHom, map_ratCast]
  deriv := R.deriv
  const := R.const
  constants := R.constants
  gen := R.gen

def C_RischResultK_Holds {n : ℕ} {T : TowerK K₀ n} {f : LvlK K₀ n} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (ρ : RealizationK T C L) : RischResultK T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTowerK T
  | .unknown => True

def C_rischK₀ (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) : RischResultK T f :=
  match check T with
  | .relation w => .invalidTower w
  | .failed => .unknown
  | .regular =>
    match runXK P T f with
    | .int v logs roots =>
      if h : checkTowerIntegralK T f ⟨v, logs, roots⟩ = true then .integral ⟨v, logs, roots⟩ h
      else .unknown
    | .no => .notElementary
    | _ => .unknown

end Real
def C_TowerRelation_toK {n : ℕ} {T : Tower n} (w : TowerRelation T) :
    TowerRelationK T :=
  ⟨w.a, w.deriv_eq, fun c h => w.not_rat c (by rw [h, cst_eq_cast])⟩

def C_TowerCheck_toK {n : ℕ} {T : Tower n} : TowerCheck T → TowerCheckK T
  | .regular => .regular
  | .relation w => .relation w.toK
  | .failed => .failed

def C_checkQ {n : ℕ} (T : Tower n) : TowerCheckK T := (checkTower T).toK


end D6

section D6Eq
open D6
example : @C_rootOkC = @_root_.Risch.S2.rootOkC := rfl
example : @C_psNextK = @_root_.Risch.S2.psNextK := rfl
example : @C_esymmK = @_root_.Risch.S2.esymmK := rfl
example : @C_powerSumsK = @_root_.Risch.S2.powerSumsK := rfl
example : @C_contribK = @_root_.Risch.S2.contribK := rfl
example : @C_RootSumC_map = @_root_.Risch.S2.RootSumC.map := rfl
example : @C_checkTowerIntegralK = @_root_.Risch.S2.checkTowerIntegralK := rfl
example : @C_TowerIntegralCert_toK = @_root_.Risch.TowerIntegralCert.toK := rfl
example : @C_fracToConst = @_root_.Risch.S2.fracToConst := rfl
example : @C_lvlToConstInst = @_root_.Risch.S2.lvlToConstInst := rfl
example : @C_readMonicK = @_root_.Risch.S2.readMonicK := rfl
example : @C_FactorProducer_ofQ = @_root_.Risch.S2.FactorProducer.ofQ := rfl
example : @C_FactorProducer_dyn = @_root_.Risch.S2.FactorProducer.dyn := rfl
example : @C_selfConst = @_root_.Risch.S2.selfConst := rfl
example : @C_FactorProducer_dyn0 = @_root_.Risch.S2.FactorProducer.dyn0 := rfl
example : @C_RunResG_toC = @_root_.Risch.Run.RunResG.toC := rfl
example : @C_LogRes_toC = @_root_.Risch.Run.LogRes.toC := rfl
example : @C_remK = @_root_.Risch.S2.remK := rfl
example : @C_checkOkK = @_root_.Risch.S2.checkOkK := rfl
example : @C_stepRunK = @_root_.Risch.S2.stepRunK := rfl
example : @C_polyIntK = @_root_.Risch.S2.polyIntK := rfl
example : @C_baseRunK = @_root_.Risch.S2.baseRunK := rfl
example : @C_RunParamsK_ofQ = @_root_.Risch.S2.RunParamsK.ofQ := rfl
example : @C_unitTestK = @_root_.Risch.S2.unitTestK := rfl
example : @C_monicK = @_root_.Risch.S2.monicK := rfl
example : @C_factorWitnessOkK = @_root_.Risch.S2.factorWitnessOkK := rfl
example : @C_factorsOfK = @_root_.Risch.S2.factorsOfK := rfl
example : @C_linK = @_root_.Risch.S2.linK := rfl
example : @C_logOfRootK = @_root_.Risch.S2.logOfRootK := rfl
example : @C_rootSumOfSK = @_root_.Risch.S2.rootSumOfSK := rfl
example : @C_logPartBodyBK = @_root_.Risch.S2.logPartBodyBK := rfl
example : @C_logPartBK = @_root_.Risch.S2.logPartBK := rfl
example : @C_rootSumFK = @_root_.Risch.S2.rootSumFK := rfl
example : @C_logPartBodyFK = @_root_.Risch.S2.logPartBodyFK := rfl
example : @C_logPartFK = @_root_.Risch.S2.logPartFK := rfl
example : @C_logInputsK = @_root_.Risch.S2.logInputsK := rfl
example : @C_logStageTailK = @_root_.Risch.S2.logStageTailK := rfl
example : @C_logStageFastK = @_root_.Risch.S2.logStageFastK := rfl
example : @C_logStageK = @_root_.Risch.S2.logStageK := rfl
example : @C_RunParamsK_ofFP = @_root_.Risch.S2.RunParamsK.ofFP := rfl
example : @C_Realization_toK = @_root_.Risch.Realization.toK := rfl
example : @C_RischResultK_Holds = @_root_.Risch.S2.RischResultK.Holds := rfl
example : @C_rischK₀ = @_root_.Risch.S2.rischK₀ := rfl
example : @C_TowerRelation_toK = @_root_.Risch.TowerRelation.toK := rfl
example : @C_TowerCheck_toK = @_root_.Risch.TowerCheck.toK := rfl
example : @C_checkQ = @_root_.Risch.S2.checkQ := rfl
end D6Eq
-- structural recursions: equal by induction (not by a top-level `rfl`)
section D6Ind
open D6
variable {K₀ : Type} [Field K₀] [DecidableEq K₀]

example (e : ℕ → K₀) (n : ℕ) : ∀ k, C_psListK e n k = psListK e n k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [C_psListK, psListK, ih]

example [CharZero K₀] : ∀ n, C_lvlToConst (K₀ := K₀) n = lvlToConst n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [C_lvlToConst, lvlToConst, ih]
    rfl

example [CharZero K₀] (P : RunParamsK K₀) : ∀ {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n),
    C_runXK P T f = runXK P T f := by
  intro n T
  induction T with
  | base => intro f; rfl
  | snoc T s ih =>
    have e : C_runXK P T = runXK P T := funext ih
    cases s with
    | log u hu =>
      intro f
      let _ : Differential (LvlK K₀ _) := ⟨T.D⟩
      show stepRunK _ _ _ _ _ (C_runXK P T) = stepRunK _ _ _ _ _ (runXK P T)
      rw [e]
    | exp b => intro f; rfl

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

example (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ∀ fuel p q, C_dynRemK ι fp R fuel p q = dynRemK ι fp R fuel p q := by
  intro fuel
  induction fuel with
  | zero => intro p q; rfl
  | succ fuel ih =>
    intro p q
    simp only [C_dynRemK, dynRemK, ih]
    rfl

example (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (R : Poly K₀) :
    ∀ fuel p q, C_dynGcdK ι fp R fuel p q = dynGcdK ι fp R fuel p q := by
  intro fuel
  induction fuel with
  | zero => intro p q; rfl
  | succ fuel ih =>
    intro p q
    simp only [C_dynGcdK, dynGcdK, ih]
    rfl

example [Differential K] (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (a B d : Poly K) :
    ∀ fuel R, C_rootSumsBK ι fp η₀ a B d fuel R = rootSumsBK ι fp η₀ a B d fuel R := by
  intro fuel
  induction fuel with
  | zero => intro R; rfl
  | succ fuel ih =>
    intro R
    simp only [C_rootSumsBK, rootSumsBK, ih]
    rfl

end D6Ind

/-! ### D5–D6: structures and inductives, pinned by their constructors' types; the inductives'
constructor sets by an exhaustive `match` (an added constructor makes it fail) -/

section D6Types
universe v w
open scoped Differential

example : type_of% @RootSumC.mk.{v, w} = ({K₀ : Type v} → {K : Type w} → [Field K₀] → [Field K] →
    Poly K₀ → Poly K → Poly K₀ → Poly K₀ → Poly K → K → Poly K → K₀ → Poly K → Poly K →
      RootSumC K₀ K) := rfl
example : type_of% @TowerIntegralCertK.mk = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    [CharZero K₀] → {n : ℕ} → {T : TowerK K₀ n} → {f : LvlK K₀ n} →
      LvlK K₀ n → List (K₀ × LvlK K₀ n) → List (RootSumC K₀ (LvlK K₀ n)) →
        TowerIntegralCertK T f) := rfl
example : type_of% @ToConst.mk = ({K₀ K : Type} → (K → Option K₀) → ToConst K₀ K) := rfl
example : type_of% @ToConstLawful.mk = ∀ {K₀ K : Type} [Field K₀] [Field K] [ToConst K₀ K]
    {ι : K₀ →+* K}, (∀ (a : K) (c : K₀), ToConst.toConst? a = some c → a = ι c) →
      (∀ (c : K₀), ToConst.toConst? (ι c) = some c) → ToConstLawful K₀ K ι := rfl
example : type_of% @FactorProducer.mk = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    {K : Type} → [Field K] → [DecidableEq K] →
      (Poly K → Option (Poly K₀)) → (Poly K₀ → Poly K₀) → (Poly K₀ → List K₀) →
        (Poly K₀ → List (Poly K₀)) → FactorProducer K₀ K) := rfl
example : type_of% @RunResC.int = ({K₀ F : Type} → [Field K₀] → [Field F] →
    F → List (K₀ × F) → List (RootSumC K₀ F) → RunResC K₀ F) := rfl
example : type_of% @LogResC.ok = ({K₀ K : Type} → [Field K₀] → [Field K] → [DecidableEq K] →
    Frac K → List (K₀ × Frac K) → List (RootSumC K₀ (Frac K)) → LogResC K₀ K) := rfl
example : type_of% @RunParamsK.mk = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    [CharZero K₀] → (Frac K₀ → LogResC K₀ K₀) →
      ({n : ℕ} → TowerK K₀ n → LvlK K₀ n → LvlK K₀ (n + 1) → LogResC K₀ (LvlK K₀ n)) →
        ({n : ℕ} → TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n)) →
          RunParamsK K₀) := rfl
example : type_of% @RealizationK.mk.{v} = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    [CharZero K₀] → {n : ℕ} → {T : TowerK K₀ n} → {C L : Type v} → [Field C] → [Field L] →
      [Differential L] → [Algebra C L] → (ρ : LvlK K₀ n →+* L) → (κ : K₀ →+* C) →
        (∀ (c : K₀), ρ ((LvlK.cst n) c) = (algebraMap C L) (κ c)) →
          (∀ (a : LvlK K₀ n), ρ ((TowerK.D T) a) = (ρ a)′) →
            (∀ (c : C), ((algebraMap C L) c)′ = 0) →
              (∀ (y : L), y′ = 0 → y ∈ RingHom.range (algebraMap C L)) →
                IntermediateField.adjoin C (Set.range ρ) = ⊤ → RealizationK T C L) := rfl
example : type_of% @RischResultK.integral = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    [CharZero K₀] → {n : ℕ} → {T : TowerK K₀ n} → {f : LvlK K₀ n} →
      (c : TowerIntegralCertK T f) → checkTowerIntegralK T f c = true → RischResultK T f) := rfl
example : type_of% @RischResultK.invalidTower = ({K₀ : Type} → [Field K₀] → [DecidableEq K₀] →
    [CharZero K₀] → {n : ℕ} → {T : TowerK K₀ n} → {f : LvlK K₀ n} →
      TowerRelationK T → RischResultK T f) := rfl
example : type_of% @UnitTestC.unit = ({K₀ K : Type} → [Field K₀] → [Field K] → [DecidableEq K] →
    Poly K → UnitTestC K₀ K) := rfl
example : type_of% @UnitTestC.split = ({K₀ K : Type} → [Field K₀] → [Field K] → [DecidableEq K] →
    Poly K₀ → Poly K₀ → UnitTestC K₀ K) := rfl
example : type_of% @DynGcdC.gcd = ({K₀ K : Type} → [Field K₀] → [Field K] → [DecidableEq K] →
    List (Poly K) → DynGcdC K₀ K) := rfl
example : type_of% @DynGcdC.split = ({K₀ K : Type} → [Field K₀] → [Field K] → [DecidableEq K] →
    Poly K₀ → Poly K₀ → DynGcdC K₀ K) := rfl

/-- The constructor sets (nullary constructors are pinned here by name). -/
def kRunResC {K₀ F : Type} [Field K₀] [Field F] : RunResC K₀ F → ℕ
  | .int .. => 0 | .no => 1 | .internalError => 2 | .notYetImplemented => 3
def kLogResC {K₀ K : Type} [Field K₀] [Field K] [DecidableEq K] : LogResC K₀ K → ℕ
  | .ok .. => 0 | .no => 1 | .err => 2
def kRischResultK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → ℕ
  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3
def kUnitTestC {K₀ K : Type} [Field K₀] [Field K] [DecidableEq K] : UnitTestC K₀ K → ℕ
  | .unit _ => 0 | .split .. => 1 | .fail => 2
def kDynGcdC {K₀ K : Type} [Field K₀] [Field K] [DecidableEq K] : DynGcdC K₀ K → ℕ
  | .gcd _ => 0 | .split .. => 1 | .fail => 2

end D6Types

end Adr39Check
