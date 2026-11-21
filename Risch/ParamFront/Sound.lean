import Risch.ParamFront.Run
import Risch.Build.EndToEnd
import Risch.Const.UniqK
import Risch.Const.EvalQT
import Risch.Const.TotalK
import Risch.StructureK.CCBridgeK

/-!
# ADR 0044: the parametric front end, statements (signed off 2026-11-20, draft v2)

P-S0–P-S6 (the checker over `ConstSpan`, K9/K11/K14 with constant constants, E2E `integrateP_sound`),
P-S7 (non-vacuity for every `C` and `κ`: ADR 0008's `e2eModel` over `K`), P-S8 (`PD_total`,
`integrateP_ne_unknown`; review L-1) and P-S9 (`integrateP_sound_indep`, the meaning for
algebraically independent values; review L-2).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.PF

open Risch Risch.Run Risch.Exp Risch.P11b Risch.M2I Risch.S2
open Risch.Build (ExpLog)
open scoped Differential

/-! ## P-S7's proof (ADR 0008's `e2eModel` over `K`, for every `C` and `κ`) -/

section NonVac

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.Build (ExpLog ofFamilies ofFamilies_map zcomb_injective_of zprod_injective_of)
open scoped Differential

/-- **Evaluation commutes with a map of structures** (ADR 0008's `Expr.defined_eval_map` over `K`,
constants read by `σ`, then by `φ ∘ σ`). -/
theorem ExprK.defined_eval_mapS {M L : Type*} [Field M] [Differential M] [Field L] [Differential L]
    (φ : M →+* L) {S : ExpLog M} {S' : ExpLog L} (hφ : Risch.Build.ExpLog.MapsTo φ S S')
    (σ : K →+* M) (X : M) :
    ∀ e : ExprK K, e.Defined σ S X →
      e.Defined (φ.comp σ) S' (φ X) ∧ e.eval (φ.comp σ) S' (φ X) = φ (e.eval σ S X)
  | .x, _ => ⟨trivial, rfl⟩
  | .cst c, _ => ⟨trivial, rfl⟩
  | .add a b, ⟨ha, hb⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    obtain ⟨hb', eb⟩ := ExprK.defined_eval_mapS φ hφ σ X b hb
    exact ⟨⟨ha', hb'⟩, by simp [ExprK.eval, ea, eb]⟩
  | .mul a b, ⟨ha, hb⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    obtain ⟨hb', eb⟩ := ExprK.defined_eval_mapS φ hφ σ X b hb
    exact ⟨⟨ha', hb'⟩, by simp [ExprK.eval, ea, eb]⟩
  | .neg a, ha => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    exact ⟨ha', by simp [ExprK.eval, ea]⟩
  | .inv a, ⟨ha, h0⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    refine ⟨⟨ha', ?_⟩, by simp [ExprK.eval, ea]⟩
    rw [ea]; exact (map_ne_zero φ).mpr h0
  | .zpow a k, ⟨ha, h0⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    refine ⟨⟨ha', fun hk => ?_⟩, by simp [ExprK.eval, ea]⟩
    rw [ea]; exact (map_ne_zero φ).mpr (h0 hk)
  | .exp a, ⟨ha, hA⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    obtain ⟨hA', hE⟩ := hφ.1 _ hA
    refine ⟨⟨ha', ea ▸ hA'⟩, ?_⟩
    change S'.E (a.eval (φ.comp σ) S' (φ X)) = φ (S.E (a.eval σ S X))
    rw [ea, hE]
  | .log a, ⟨ha, hP⟩ => by
    obtain ⟨ha', ea⟩ := ExprK.defined_eval_mapS φ hφ σ X a ha
    obtain ⟨hP', hLg⟩ := hφ.2 _ hP
    refine ⟨⟨ha', ea ▸ hP'⟩, ?_⟩
    change S'.Lg (a.eval (φ.comp σ) S' (φ X)) = φ (S.Lg (a.eval σ S X))
    rw [ea, hLg]

theorem LvlK.gens_zeroS : (n : ℕ) → LvlK.gens (K := K) n 0 = LvlK.x n
  | 0 => rfl
  | n + 1 => by
    have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [this]
    simp only [LvlK.gens, Fin.lastCases_castSucc]
    rw [LvlK.gens_zeroS n]
    rfl

/-- The walk's invariant over `K`: every generator `tᵢ` is the value of a visited position. -/
def GenInvS (s : St K) : Prop :=
  ∀ i : Fin (s.n + 1), i ≠ 0 → ∃ p, (p, LvlK.gens s.n i) ∈ s.val

theorem GenInvS.visit {sub : List (ExprK K)} {s s' : St K} {p : ℕ} (hv : Visited sub s p s')
    (h : GenInvS s) : GenInvS s' := by
  have hset : ∀ (q : ℕ) (v : LvlK K s.n), GenInvS (s.set q v) := fun q v i hi => by
    obtain ⟨p', hp'⟩ := h i hi
    exact ⟨p', List.mem_append_left _ hp'⟩
  have hpush : ∀ (st : StepK K s.n) (q : ℕ), GenInvS (s.push st q) := by
    intro st q
    show ∀ i : Fin (s.n + 1 + 1), i ≠ 0 → ∃ p', (p', LvlK.gens (s.n + 1) i) ∈
      (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(q, LvlK.t s.n)]
    intro i hi
    induction i using Fin.lastCases with
    | last =>
      exact ⟨q, List.mem_append_right _ (by
        simp only [LvlK.gens, Fin.lastCases_last]; exact List.mem_singleton_self _)⟩
    | cast j =>
      have hj : j ≠ 0 := by rintro rfl; exact hi rfl
      obtain ⟨p', hp'⟩ := h j hj
      refine ⟨p', List.mem_append_left _ ?_⟩
      simp only [LvlK.gens, Fin.lastCases_castSucc]
      exact List.mem_map.mpr ⟨_, hp', rfl⟩
  cases hv with
  | expGen => exact hpush _ _
  | logGen => exact hpush _ _
  | _ => exact hset _ _

theorem GenInvS.init : GenInvS (St.init : St K) := fun i hi =>
  (hi (Fin.ext (by have := i.isLt; change i.val < 0 + 1 at this; change i.val = 0; omega))).elim

end NonVac

/-! ## Statements -/

section Statements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-S0.** `logTowerB` decides `IsLogTower`. -/
theorem logTowerB_iff : {n : ℕ} → (T : TowerK K n) → (logTowerB T = true ↔ T.IsLogTower)
  | 0, .base => by simp [logTowerB, TowerK.IsLogTower]
  | _, .snoc T (.log _ _) => by simp only [logTowerB, TowerK.IsLogTower]; exact logTowerB_iff T
  | _, .snoc _ (.exp _) => by simp [logTowerB, TowerK.IsLogTower]

/-- **P-S0.** `regularS` decides regularity (ADR 0039's `checkTowerS_regular_iff`). -/
theorem regularS_iff {n : ℕ} (T : TowerK K n) : regularS T = true ↔ IsRegularTowerK T := by
  rw [← checkTowerS_regular_iff]
  unfold regularS
  split <;> simp_all

set_option linter.unusedSimpArgs false in
/-- **P-S1.** What `repOfS` checked. -/
theorem repOfS_ok {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h : repOfS e c = .ok o) :
    ∃ s : St K, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  unfold repOfS at h
  cases hw : walk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    by_cases hl : s.val.length = e.subterms.length
    · by_cases hr : regularS s.T = true
      · simp only [hl, hr, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true,
          pure, Except.pure] at h
        cases hv : s.get (e.subterms.length - 1) with
        | none => simp [St.getE, hv, throw, throwThe, MonadExceptOf.throw] at h
        | some v =>
          simp only [St.getE, hv] at h
          cases h
          exact ⟨s, rfl, hl, (regularS_iff _).mp hr, v, hv, rfl⟩
      · simp [hl, hr, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

variable {L : Type u} [Field L] [Differential L]

/-- **P-S2 (K9 with constant constants).** The base: `X′ = 1` and any `σ : K →+* L` whose values
are constants give a differential embedding of `K(x)` with `x ↦ X` and `φ ∘ cst = σ`. (K9 derives
`hσ` from `K` algebraic over `ℚ`; here it is a hypothesis, since `ℚ(c)` is not algebraic.) -/
theorem exists_baseS [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  let _ : Differential K := ⟨0⟩
  let _ : Algebra K L := σ.toAlgebra
  have _ : DifferentialAlgebra K L := ⟨fun c => by
    change (σ c)′ = σ ((0 : Derivation ℤ K K) c)
    rw [hσ, Derivation.zero_apply, map_zero]⟩
  have htr : Transcendental K X := by
    intro halg
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core X halg.isIntegral (1 : K) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, hC, hXψ⟩ := Risch.Build.exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ, fun c => hC c⟩

/-- **P-S3 (`walk_repK` with constant constants).** The walk gives an embedding on every regular
end state. -/
theorem walk_repS [CharZero L] {σ : K →+* L} (hσ : ∀ c, (σ c)′ = 0) {e : ExprK K} {S : ExpLog L}
    {X : L} (hX : X′ = 1) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}
    (hw : walk e.subterms vs = .ok s) (hreg : IsRegularTowerK s.T) :
    ∃ φ, RepInvK σ e.subterms S X s φ := by
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  refine walk_induction' (sub := e.subterms)
    (fun s => IsRegularTowerK s.T → ∃ φ, RepInvK σ e.subterms S X s φ) ?_ ?_ hw hreg
  · intro _
    obtain ⟨φ, hD, hx, hc⟩ := exists_baseS σ hσ X hX
    refine ⟨φ, ?_⟩
    unfold RepInvK
    exact ⟨hD, hx, hc, (fun pv hpv => by cases hpv), fun j => Fin.elim0 j⟩
  · intro s p s' _ hv ih hreg'
    obtain ⟨φ, hφ⟩ := ih (hv.regular_ofK hreg')
    exact RepInvK.visit hloc hv hreg' hφ

/-- **P-S4 (K11 over `ConstSpan`).** A checked certificate gives a tower regular over `K` in
which every subterm has a value, and in every exp/log structure in which `e` is defined, for
every `σ` with constant values, a differential embedding of the tower with `IsRepK σ` sends the
top value to `e`'s. -/
theorem repOfS_sound [CharZero L] (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L), (∀ c, (σ c)′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOfS_ok h
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInvK e.subterms s :=
      walk_induction' (PosInvK e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ hn hv h => h.visit hn hv) hw
    exact hpos.covers hl
  · intro σ hσ S X hX hdef
    obtain ⟨φ, hD, hx, hc, hvals, -⟩ := walk_repS hσ hX hdef hw hreg
    refine ⟨φ, ⟨hD, hx, hc, hvals⟩, ?_⟩
    rw [hvals _ (St.mem_val_of_get hv), getD_of_getElem?K (ExprK.getElem?_subterms_last e)]

/-- **P-S6 (K14 over `ConstSpan`).** The tower model on the computed tower's own field, with the
constants read by `LvlK.cst`, makes `e` defined with the computed value. -/
theorem towerModelS (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOfS_ok h
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  exact ⟨towerExpLogK s.T hreg, hinv.eval hreg e _ v (St.mem_val_of_get hv)
    (ExprK.getElem?_subterms_last e)⟩

/-- Every visited value's image generates: `X` and the subterms' values lie in `φ`'s range. -/
theorem adjoin_range_of_isRepS {C : Type u} [Field C] [Algebra C L] (σ : K →+* L) (e : ExprK K)
    (o : RepOutK K) (hcov : ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) (S : ExpLog L) (X : L)
    (φ : LvlK K o.n →+* L) (hφ : IsRepK σ e.subterms o.T o.vals S X φ)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin.mono C _ _ ?_)
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · exact ⟨LvlK.x o.n, hφ.2.1⟩
  · obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hs
    obtain ⟨v, hv⟩ := hcov p hp
    refine ⟨v, ?_⟩
    rw [hφ.2.2.2 _ hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hps]

/-- **P-S5 (E2E, the front end's correctness).** For any producer, if `L`'s constants are an
algebraically closed `C`, `L` is generated over `C` by `X` and the values of `e`'s subterms, and
`κ : K →+* C` reads the parameters, then in every exp/log structure on `L` in which `e` is
defined at `X` (`X′ = 1`), `integrateP prod e`'s answer holds. -/
theorem integrateP_sound (prod : ExprK K → Option RepCertK) (e : ExprK K) {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :
    (integrateP prod e).Holds κ S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  unfold integrateP
  split
  · trivial
  · rename_i c _
    split
    · trivial
    · rename_i o h
      split
      · rename_i hL
        set σ : K →+* L := (algebraMap C L).comp κ
        have hσ : ∀ c, (σ c)′ = 0 := fun c => hconst (κ c)
        obtain ⟨-, hcov, hrep⟩ := repOfS_sound (L := L) e c o h
        obtain ⟨φ, hφ, htop⟩ := hrep σ hσ S X hX hdef
        let ρ : RealizationK o.T C L :=
          { ρ := φ
            κ := κ
            cst := hφ.2.2.1
            deriv := hφ.1
            const := hconst
            constants := hC
            gen := adjoin_range_of_isRepS σ e o hcov S X φ hφ hgen }
        have hs := rischK₀_sound PD checkTowerS RunParamsK.dyn_sound o.T
          ((logTowerB_iff o.T).mp hL) o.top ρ
        have hρ : ρ.ρ o.top = e.eval σ S X := htop
        unfold ParamResult.Holds
        generalize rischK₀ PD checkTowerS o.T o.top = r at hs
        cases r with
        | integral a b => simpa [RischResultK.Holds, hρ] using hs
        | notElementary => simpa [RischResultK.Holds, hρ] using hs
        | invalidTower w => simpa [RischResultK.Holds] using hs
        | unknown => trivial
      · trivial

/-- **P-S7 (non-vacuity of P-S5's hypotheses; v2, review L-3: for every `C` and `κ`).** For every
checked certificate, every algebraically closed `C` of characteristic 0 and every field hom
`κ : K →+* C`, there are `L`, `S` and `X` satisfying P-S5's hypotheses. So the meaning is non-vacuous
for each generic reading, a consumer's actual constants included. *Plan: `L` = ADR 0039's model
`MO C o.n` with `embK` (`exists_realizationK` at `C`, `κ`); the structure `towerExpLogK` carried along
`embK` (`ofFamilies` on the images of `θ` and `ρ`); `hgen` from `embK_gen` and every generator being
a visited value (an invariant of the walk: each `push` is a `.gen` visit).* -/
theorem integrateP_nonvacuous (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (κ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ ∧
      e.Defined ((algebraMap C L).comp κ) S X := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOfS_ok h
  let _ : Differential (LvlK K s.n) := ⟨s.T.D⟩
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  have hgi : GenInvS s :=
    walk_induction' GenInvS GenInvS.init (fun _ _ _ _ hv h => h.visit hv) hw
  obtain ⟨L, _, _, _, ρ, hρκ⟩ := exists_realizationK s.T hreg C κ
  have hD : ∀ a, ρ.ρ (s.T.D a) = (ρ.ρ a)′ := ρ.deriv
  obtain ⟨hρ', hDρ', hθi', hρi', hmap⟩ := Risch.Build.ofFamilies_map (K := LvlK K s.n) ρ.ρ hD
    s.T.theta s.T.rad (fun j => (rad_specK s.T j).1) (rad_hDK s.T)
    (Risch.Build.zcomb_injective_of (zcomb_thetaK_hw s.T hreg))
    (Risch.Build.zprod_injective_of (fun j => (rad_specK s.T j).1) (rad_hDK s.T)
      (zcomb_thetaK_hw s.T hreg))
  let S' : ExpLog L := Risch.Build.ofFamilies _ _ hρ' hDρ' hθi' hρi'
  have hσ : ρ.ρ.comp (LvlK.cst s.n) = (algebraMap C L).comp κ := by
    ext c
    simp [ρ.cst, hρκ]
  have hsub : ∀ (e' : ExprK K) (p : ℕ) (w : LvlK K s.n), (p, w) ∈ s.val →
      e.subterms[p]? = some e' →
      e'.Defined ((algebraMap C L).comp κ) S' (ρ.ρ (LvlK.x s.n)) ∧
        e'.eval ((algebraMap C L).comp κ) S' (ρ.ρ (LvlK.x s.n)) = ρ.ρ w := by
    intro e' p w hpw hp
    obtain ⟨hd, he⟩ := hinv.eval hreg e' p w hpw hp
    obtain ⟨hd', he'⟩ := ExprK.defined_eval_mapS ρ.ρ hmap (LvlK.cst s.n) _ e' hd
    rw [hσ] at hd' he'
    exact ⟨hd', he'.trans (congrArg ρ.ρ he)⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, S', ρ.ρ (LvlK.x s.n), ρ.const,
    ρ.constants, ?_, ?_, ?_⟩
  · rw [← hD, Risch.StructureK.D_x, map_one]
  · refine eq_top_iff.2 ((adjoin_range_comp_gensK ρ.ρ (fun c => ⟨ρ.κ c, (ρ.cst c).symm⟩)
      ρ.gen) ▸ IntermediateField.adjoin.mono C _ _ ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      show ρ.ρ (LvlK.gens s.n 0) ∈ _
      rw [LvlK.gens_zeroS]
      exact Set.mem_insert _ _
    · obtain ⟨p, hp⟩ := hgi i hi
      have hpos : PosInvK e.subterms s :=
        walk_induction' (PosInvK e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
          (fun _ _ _ hn hv h => h.visit hn hv) hw
      have hlt : p < e.subterms.length := hpos.2 p (List.mem_map.mpr ⟨_, hp, rfl⟩)
      refine Set.mem_insert_of_mem _ ⟨e.subterms[p], List.getElem_mem hlt, ?_⟩
      exact ((hsub _ p _ hp (List.getElem?_eq_getElem hlt)).2).symm
  · exact (hsub e _ v (St.mem_val_of_get hv) (ExprK.getElem?_subterms_last e)).1

/-- **P-S8 (v2, review L-1).** `dyn`'s parameters are total with `checkTowerS` (assembled from
ADR 0039's components: `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `limitedIntegrateXK_LI_ne_fail`,
`limitedIntegrateXK_LI_sol_ok`, `checkTowerS_ne_failed`). -/
theorem PD_total : (PD : RunParamsK K).Total checkTowerS :=
  ⟨fun T u hu f hT hreg => logStageK_dyn_ok (fun n => lvlToConst_lawful n) T u hu f hT hreg,
    fun f => logStageK0_dyn_ok f,
    fun T u hu lc hT hreg => limitedIntegrateXK_LI_ne_fail T u hu lc hT hreg,
    fun T u hu p b c hT hreg h => limitedIntegrateXK_LI_sol_ok T u hu p b c hT hreg h,
    fun T => checkTowerS_ne_failed T⟩

/-- **P-S8 (v2, review L-1).** The run never answers `unknown` on a log tower (ADR 0039's
`rischK₀_total_log` with `PD_total`). -/
theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (hT : T.IsLogTower) (f : LvlK K n) :
    rischK₀ PD checkTowerS T f ≠ .unknown :=
  rischK₀_total_log PD checkTowerS PD_total (fun T h => checkTowerS_regular T h) T hT f

end Statements

/-! ## P-S9: the meaning in terms of algebraically independent values (v2, review L-2) -/

section Indep

open scoped Differential

/-- **P-S9 (v2, review L-2).** For algebraically independent `γ`, the reading `cᵢ ↦ γᵢ` exists
(ADR 0039's S7, `evalQT_exists`), and the answer holds for it in every structure meeting P-S5's
hypotheses. With P-S5's `κ` (a field hom: its images are algebraically independent), this is the
meaning sentence "generic parameters"; specialization is its complement, not claimed. -/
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
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ hγ
  exact ⟨κ, hκ, fun hconst hC S X hX hgen hdef =>
    integrateP_sound prod e κ hconst hC S X hX hgen hdef⟩

end Indep

end Risch.PF
