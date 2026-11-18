import Risch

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
`integralK_holds`, and M2's `exists_realizationK` (built at M1). Later milestones add the rest of
Part 2 (S7, S9–S11) as they merge.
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

end Adr39Check
