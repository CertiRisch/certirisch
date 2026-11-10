import Risch.Build.Integrate
import Risch.Build.Rep
import Risch.Build.Reports
import Risch.Build.Totality

/-!
# ADR 0008, S6: `integrateExpr`'s body equations and the end-to-end theorems

The statements are the signed-off text (ADR 0008 v3, Appendix A; signed off 2026-11-09):
* the body equations of D8: `integrateExpr_ran` (`ran`'s answer is `risch` on the computed tower
  and value), `integrateExpr_ran_build` and `integrateExpr_report_build` (the certificate is the
  builder's);
* `ran_sound` (E2E for **any** checked certificate): Rep's embedding is a `Realization` of the
  computed tower, so `risch_sound` and `risch_unknown_sound` apply;
* `integrateExpr_sound` (E2E): `ran_sound` at the builder's certificate, `report_sound` and
  `report_undefined` for reports;
* `e2eModel` (E2E's existence half): the tower model `towerExpLog`, pushed along the model
  realization over `ℚ̄` (`exists_realization`); generation from the generators, each of which is
  a visited subterm's value (`GenInv`);
* `ran_no_flip` (certificate independence): `ran_sound` twice in `e2eModel`'s model.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

/-- `x′ = 1` on every tower. (Moved from `Test/BuildRep.lean`.) -/
theorem Tower.D_x : {n : ℕ} → (T : Tower n) → T.D (Lvl.x n) = 1
  | 0, .base => Tower.D_base_x
  | _, .snoc T s => by rw [Lvl.x_succ, Tower.D_up, Tower.D_x T, map_one]

/-! ## The body equations of D8 -/

/-- **Body equation of D8 (rule 9c).** The answer of `ran` is `risch` on the computed tower and
value: nothing is chosen. -/
theorem integrateExpr_ran (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : r = risch o.T o.top := by
  unfold integrateExpr at hr
  split at hr
  · split at hr
    · cases hr; rfl
    · cases hr
  · split at hr <;> cases hr
  · cases hr

/-- **Body equation of D8, `ran` (H-1).** The certificate is the builder's. -/
theorem integrateExpr_ran_build (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (r : RischResult o.T o.top) (hr : integrateExpr e = .ran c o h r) : build e = .rep c := by
  unfold integrateExpr at hr
  split at hr
  · rename_i c' hb
    split at hr
    · cases hr; exact hb
    · cases hr
  · split at hr <;> cases hr
  · cases hr

/-- **Body equation of D8, `report` (H-1).** The report certificate, and so the cited position,
is the builder's. -/
theorem integrateExpr_report_build (e : Expr) (w : ReportCert) (o : ReportOut)
    (h : checkReport e w = .ok o) (hr : integrateExpr e = .report w o h) : build e = .report w := by
  unfold integrateExpr at hr
  split at hr
  · split at hr <;> cases hr
  · rename_i w' hb
    split at hr
    · cases hr; exact hb
    · cases hr
  · cases hr

/-! ## E2E -/

section E2E

variable {L : Type u} [Field L] [Differential L]

/-- Every subterm's value is the image of a visited value: `X` and the subterms' values lie in the
range of Rep's embedding, so `hgen` gives the realization's generation condition. -/
theorem adjoin_range_of_isRep {C : Type u} [Field C] [Algebra C L] (e : Expr) (o : RepOut)
    (hcov : ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) (S : ExpLog L) (X : L)
    (φ : Lvl o.n →+* L) (hφ : IsRep e.subterms o.T o.vals S X φ)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin.mono C _ _ ?_)
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · exact ⟨Lvl.x o.n, hφ.2.1⟩
  · obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hs
    obtain ⟨v, hv⟩ := hcov p hp
    refine ⟨v, ?_⟩
    rw [hφ.2.2 _ hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hps]

/-- **E2E for any checked certificate** (review M-3 (a); rule 9c): `risch` on the tower and value
that **any** checked certificate computes gives an answer that holds, under E2E's hypotheses.
`integrateExpr_sound` is this at the builder's certificate. -/
theorem ran_sound (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) {C : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (ExprResult.ran c o h (risch o.T o.top)).Holds S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨-, hcov, hrep⟩ := repOf_sound (L := L) e c o h
  obtain ⟨φ, hφ, htop⟩ := hrep S X hX hdef
  let ρ : Realization o.T C L :=
    { ρ := φ
      deriv := hφ.1
      const := hconst
      constants := hC
      gen := adjoin_range_of_isRep e o hcov S X φ hφ hgen }
  have hs := risch_sound o.T o.top ρ
  have hρ : ρ.ρ o.top = e.eval S X := htop
  unfold ExprResult.Holds
  generalize hr : risch o.T o.top = r at hs
  cases r with
  | integral a b => simpa [RischResult.Holds, hρ] using hs
  | notElementary => simpa [RischResult.Holds, hρ] using hs
  | invalidTower w => simpa [RischResult.Holds] using hs
  | unknown reason =>
    cases reason with
    | parametricLogDeriv qs hne =>
      intro hno
      rw [← hρ]
      exact risch_unknown_sound o.T o.top qs hne hr hno ρ
    | _ => trivial

/-- **E2E (end to end).** If `L`'s constants are an algebraically closed `C` and `L` is
generated over `C` by `X` and the values of `e`'s subterms (as a realization is generated), then
in every exp/log structure on `L` in which `e` is defined, `integrateExpr e`'s answer holds. The
real model needs constants `ℂ`, so it enters through S7 (complexification), not here. -/
theorem integrateExpr_sound (e : Expr) {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (integrateExpr e).Holds S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  unfold integrateExpr
  split
  · split
    · rename_i c _ o h
      exact ran_sound e c o h hconst hC S X hX hgen hdef
    · trivial
  · split
    · rename_i w _ o h
      show (if o.kind = .undefined then ¬ e.Defined S X else o.Holds e w.rep S X)
      split_ifs with hk
      · exact report_undefined e w o h hk S X hX
      · exact (report_sound e w o h).2 S X hX hdef
    · trivial
  · trivial

end E2E

/-! ## E2E's existence half -/

section Transport

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L]

/-- `φ` carries the structure `S` on `K` into `S'` on `L`: `A` into `A'`, `P` into `P'`, with
`E` and `Lg` commuting. -/
def ExpLog.MapsTo (φ : K →+* L) (S : ExpLog K) (S' : ExpLog L) : Prop :=
  (∀ a ∈ S.A, φ a ∈ S'.A ∧ S'.E (φ a) = φ (S.E a)) ∧
    ∀ p ∈ S.P, φ p ∈ S'.P ∧ S'.Lg (φ p) = φ (S.Lg p)

/-- **Evaluation commutes with a map of structures**: where `e` is defined in `S`, it is defined
in `S'` at the image point, with the image value. -/
theorem Expr.defined_eval_map (φ : K →+* L) {S : ExpLog K} {S' : ExpLog L}
    (hφ : ExpLog.MapsTo φ S S') (X : K) :
    ∀ e : Expr, e.Defined S X → e.Defined S' (φ X) ∧ e.eval S' (φ X) = φ (e.eval S X)
  | .x, _ => ⟨trivial, rfl⟩
  | .rat q, _ => ⟨trivial, by simp [Expr.eval]⟩
  | .add a b, ⟨ha, hb⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    obtain ⟨hb', eb⟩ := Expr.defined_eval_map φ hφ X b hb
    exact ⟨⟨ha', hb'⟩, by simp [Expr.eval, ea, eb]⟩
  | .mul a b, ⟨ha, hb⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    obtain ⟨hb', eb⟩ := Expr.defined_eval_map φ hφ X b hb
    exact ⟨⟨ha', hb'⟩, by simp [Expr.eval, ea, eb]⟩
  | .neg a, ha => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    exact ⟨ha', by simp [Expr.eval, ea]⟩
  | .inv a, ⟨ha, h0⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    refine ⟨⟨ha', ?_⟩, by simp [Expr.eval, ea]⟩
    rw [ea]; exact (map_ne_zero φ).mpr h0
  | .zpow a k, ⟨ha, h0⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    refine ⟨⟨ha', fun hk => ?_⟩, by simp [Expr.eval, ea]⟩
    rw [ea]; exact (map_ne_zero φ).mpr (h0 hk)
  | .exp a, ⟨ha, hA⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    obtain ⟨hA', hE⟩ := hφ.1 _ hA
    refine ⟨⟨ha', ea ▸ hA'⟩, ?_⟩
    change S'.E (a.eval S' (φ X)) = φ (S.E (a.eval S X))
    rw [ea, hE]
  | .log a, ⟨ha, hP⟩ => by
    obtain ⟨ha', ea⟩ := Expr.defined_eval_map φ hφ X a ha
    obtain ⟨hP', hLg⟩ := hφ.2 _ hP
    refine ⟨⟨ha', ea ▸ hP'⟩, ?_⟩
    change S'.Lg (a.eval S' (φ X)) = φ (S.Lg (a.eval S X))
    rw [ea, hLg]

end Transport

section Families

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L] {m : ℕ}

omit [Differential K] [Differential L] in
theorem zcomb_map (φ : K →+* L) (k : Fin m → ℤ) (θ : Fin m → K) :
    zcomb k (fun j => φ (θ j)) = φ (zcomb k θ) := by
  simp [zcomb, map_sum]

omit [Differential K] [Differential L] in
theorem zprod_map (φ : K →+* L) (k : Fin m → ℤ) (ρ : Fin m → K) :
    zprod k (fun j => φ (ρ j)) = φ (zprod k ρ) := by
  simp [zprod, map_prod, map_zpow₀]

/-- **`ofFamilies` pushed along a differential embedding.** The image families satisfy
`ofFamilies`' hypotheses, and `φ` maps the structure into the image structure. -/
theorem ofFamilies_map (φ : K →+* L) (hD : ∀ a, φ a′ = (φ a)′) (θ ρ : Fin m → K)
    (hρ : ∀ j, ρ j ≠ 0) (hDρ : ∀ j, (ρ j)′ = (θ j)′ * ρ j)
    (hθi : Function.Injective (zcomb · θ)) (hρi : Function.Injective (zprod · ρ)) :
    ∃ (hρ' : ∀ j, φ (ρ j) ≠ 0) (hDρ' : ∀ j, (φ (ρ j))′ = (φ (θ j))′ * φ (ρ j))
      (hθi' : Function.Injective (zcomb · (fun j => φ (θ j))))
      (hρi' : Function.Injective (zprod · (fun j => φ (ρ j)))),
      ExpLog.MapsTo φ (ofFamilies θ ρ hρ hDρ hθi hρi)
        (ofFamilies (fun j => φ (θ j)) (fun j => φ (ρ j)) hρ' hDρ' hθi' hρi') := by
  have hρ' : ∀ j, φ (ρ j) ≠ 0 := fun j => (map_ne_zero φ).mpr (hρ j)
  have hDρ' : ∀ j, (φ (ρ j))′ = (φ (θ j))′ * φ (ρ j) := fun j => by
    rw [← hD, ← hD, hDρ, map_mul]
  have hθi' : Function.Injective (zcomb · (fun j => φ (θ j))) := fun k k' hk => by
    simp only [zcomb_map] at hk
    exact hθi (φ.injective hk)
  have hρi' : Function.Injective (zprod · (fun j => φ (ρ j))) := fun k k' hk => by
    simp only [zprod_map] at hk
    exact hρi (φ.injective hk)
  refine ⟨hρ', hDρ', hθi', hρi', ?_, ?_⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := mem_range_zcombHom.mp ha
    refine ⟨by rw [← zcomb_map]; exact ofFamilies_mem_A k, ?_⟩
    rw [← zcomb_map, ofFamilies_E, ofFamilies_E, zprod_map]
  · rintro p ⟨k, rfl⟩
    refine ⟨by rw [← zprod_map]; exact ofFamilies_mem_P k, ?_⟩
    change (ofFamilies _ _ hρ' hDρ' hθi' hρi').Lg (φ (zprod k ρ)) =
      φ ((ofFamilies θ ρ hρ hDρ hθi hρi).Lg (zprod k ρ))
    rw [← zprod_map, ofFamilies_Lg, ofFamilies_Lg, zcomb_map]

end Families

/-! ### The generators are visited values -/

theorem Lvl.gens_zero : (n : ℕ) → Lvl.gens n 0 = Lvl.x n
  | 0 => rfl
  | n + 1 => by
    have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [this, Lvl.gens_castSucc, Lvl.gens_zero n, Lvl.x_succ]

/-- The walk's invariant: every generator `tᵢ` is the value of a visited position. -/
def GenInv (s : St) : Prop := ∀ i : Fin (s.n + 1), i ≠ 0 → ∃ p, (p, Lvl.gens s.n i) ∈ s.val

theorem GenInv.visit {sub : List Expr} {s s' : St} {p : ℕ} (hv : Visited sub s p s')
    (h : GenInv s) : GenInv s' := by
  have hset : ∀ (q : ℕ) (v : Lvl s.n), GenInv (s.set q v) := fun q v i hi => by
    obtain ⟨p', hp'⟩ := h i hi
    exact ⟨p', List.mem_append_left _ hp'⟩
  have hpush : ∀ (st : Step s.n) (q : ℕ), GenInv (s.push st q) := by
    intro st q
    show ∀ i : Fin (s.n + 1 + 1), i ≠ 0 → ∃ p', (p', Lvl.gens (s.n + 1) i) ∈
      (s.val.map fun pv => (pv.1, Lvl.up pv.2)) ++ [(q, Lvl.t s.n)]
    intro i hi
    induction i using Fin.lastCases with
    | last =>
      exact ⟨q, List.mem_append_right _ (by rw [Lvl.gens_last]; exact List.mem_singleton_self _)⟩
    | cast j =>
      have hj : j ≠ 0 := by rintro rfl; exact hi rfl
      obtain ⟨p', hp'⟩ := h j hj
      refine ⟨p', List.mem_append_left _ ?_⟩
      rw [Lvl.gens_castSucc]
      exact List.mem_map.mpr ⟨_, hp', rfl⟩
  cases hv with
  | expGen => exact hpush _ _
  | logGen => exact hpush _ _
  | _ => exact hset _ _

theorem GenInv.init : GenInv St.init := fun i hi =>
  (hi (Fin.ext (by have := i.isLt; change i.val < 0 + 1 at this; change i.val = 0; omega))).elim

/-- **E2E's existence half** (review M-3 (b)), as `exists_realization` pairs with
`risch_correct`: for every checked certificate, E2E's hypotheses are satisfiable, with `e`
defined. (The tower model `towerModel`, base-changed to `ℚ̄`: `ℚ` is algebraically closed in
`Lvl n`, whose constants are `ℚ`.) -/
theorem e2eModel (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    ∃ (L C : Type) (_ : Field L) (_ : Differential L) (_ : Field C) (_ : IsAlgClosed C)
      (_ : CharZero C) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧
      e.Defined S X := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOf_ok h
  let _ : Differential (Lvl s.n) := ⟨s.T.D⟩
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  have hgi : GenInv s := walk_induction' GenInv GenInv.init (fun _ _ _ _ hv h => h.visit hv) hw
  let C := AlgebraicClosure ℚ
  obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization s.T hreg C
  have hD : ∀ a, ρ.ρ a′ = (ρ.ρ a)′ := ρ.deriv
  obtain ⟨hρ', hDρ', hθi', hρi', hmap⟩ := ofFamilies_map ρ.ρ hD s.T.theta s.T.rad
    (fun j => (Tower.rad_spec s.T j).1) (rad_hD s.T)
    (zcomb_injective_of (zcomb_theta_hw s.T hreg))
    (zprod_injective_of (fun j => (Tower.rad_spec s.T j).1) (rad_hD s.T) (zcomb_theta_hw s.T hreg))
  let S' : ExpLog L := ofFamilies _ _ hρ' hDρ' hθi' hρi'
  -- every visited subterm: defined in `S'` at `ρ x`, with value `ρ v`
  have hsub : ∀ (e' : Expr) (p : ℕ) (w : Lvl s.n), (p, w) ∈ s.val → e.subterms[p]? = some e' →
      e'.Defined S' (ρ.ρ (Lvl.x s.n)) ∧ e'.eval S' (ρ.ρ (Lvl.x s.n)) = ρ.ρ w := by
    intro e' p w hpw hp
    obtain ⟨hd, he⟩ := hinv.eval hreg e' p w hpw hp
    obtain ⟨hd', he'⟩ := Expr.defined_eval_map ρ.ρ hmap _ e' hd
    exact ⟨hd', he'.trans (congrArg ρ.ρ he)⟩
  refine ⟨L, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S', ρ.ρ (Lvl.x s.n), ρ.const, ρ.constants, ?_, ?_, ?_⟩
  · rw [← hD]; show ρ.ρ (s.T.D (Lvl.x s.n)) = 1; rw [Tower.D_x, map_one]
  · refine eq_top_iff.2 ((adjoin_range_comp_gens ρ.ρ ρ.gen) ▸
      IntermediateField.adjoin.mono C _ _ ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi; show ρ.ρ (Lvl.gens s.n 0) ∈ _; rw [Lvl.gens_zero]; exact Set.mem_insert _ _
    · obtain ⟨p, hp⟩ := hgi i hi
      have hpos : PosInv e.subterms s :=
        walk_induction' (PosInv e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
          (fun _ _ _ hn hv h => h.visit hn hv) hw
      have hlt : p < e.subterms.length := hpos.2 p (List.mem_map.mpr ⟨_, hp, rfl⟩)
      refine Set.mem_insert_of_mem _ ⟨e.subterms[p], List.getElem_mem hlt, ?_⟩
      exact ((hsub _ p _ hp (List.getElem?_eq_getElem hlt)).2).symm
  · exact (hsub e _ v (St.mem_val_of_get hv) (Expr.getElem?_subterms_last e)).1

/-- **Certificate independence** (review M-3; question 5): two checked certificates for the same
`e` never give `integral` on one and `notElementary` on the other. (From `ran_sound` on both in
`e2eModel`'s model for `c₁`, and `HasElementaryIntegral.anyConstants`; `unknown` or a report
against an answer is incompleteness, not a contradiction.) -/
theorem ran_no_flip (e : Expr) (c₁ c₂ : RepCert) (o₁ o₂ : RepOut) (h₁ : repOf e c₁ = .ok o₁)
    (h₂ : repOf e c₂ = .ok o₂) (hi : ∃ a b, risch o₁.T o₁.top = .integral a b)
    (hn : risch o₂.T o₂.top = .notElementary) : False := by
  obtain ⟨L, C, _, _, _, _, _, _, S, X, hconst, hC, hX, hgen, hdef⟩ := e2eModel e c₁ o₁ h₁
  have s₁ := ran_sound e c₁ o₁ h₁ hconst hC S X hX hgen hdef
  have s₂ := ran_sound e c₂ o₂ h₂ hconst hC S X hX hgen hdef
  obtain ⟨a, b, hab⟩ := hi
  unfold ExprResult.Holds at s₁ s₂
  rw [hab] at s₁
  rw [hn] at s₂
  exact s₂ (HasElementaryIntegral.anyConstants s₁)

end Risch.Build
