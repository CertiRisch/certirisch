import Risch.Route.Run3
import Risch.Trig.Sound
import Risch.Trig.Descent
import Risch.ChangeGen

/-!
# ADR 0024, Q8–Q9 and W9–W10: the trig route on `routeExpr3`

Signed off as ADR 0024 draft v2 (lead, 2026-11-14). ADR 0022's T6–T7 and S1, S3–S6 with
`routeExpr3` in place of `routeExpr2`.
-/

universe u

/-! ## Q8–Q9: the trig route on `routeExpr3` -/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

/-- **Q8.** ADR 0022's T6 with `routeExpr3`: no problem, or `routeExpr3`'s answer on `e_t`. -/
inductive TrigRouted3 (e : ExprK QI) where
  | noRoute
  | routed (p : TrigProblem) (hp : toTrig e = some p) (r : Routed3 p.et)

/-- **Q8. The run.** -/
def routeTrig3 (pr : Producers) (pr2 : Producers2) (e : ExprK QI) : TrigRouted3 e :=
  match h : toTrig e with
  | none => .noRoute
  | some p => .routed p h (routeExpr3 pr pr2 p.et)

/-- **Q8.** The verdict: `routeExpr3`'s on `e_t`. -/
def TrigRouted3.verdict {e : ExprK QI} : TrigRouted3 e → Option Bool
  | .noRoute => none
  | .routed _ _ r => r.verdict

variable {L : Type u} [Field L] [Differential L]

/-- **Q9.** The `true` reading of `routeExpr3`'s answer on `e_t` in `L'` at `t'`: ADR 0022's
`trueReads` on `base`, `Routed3.Holds` on the normalized routes (whose readings already use
subfields). -/
def trueReads3 {et : Expr} {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L'] (S' : ExpLog L') (t' : L') : Routed3 et → Prop
  | .base r₂ => trueReads C S' t' r₂
  | r₃ => Routed3.Holds C S' t' r₃

/-- **Q9.** ADR 0022's T7 with `routeExpr3`: `true` through `trueReads3` in `Scaled L w` at `t`;
`false` the `L`-level claim. -/
def TrigRouted3.Holds {e : ExprK QI} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (σ : QI →+* L) (S : ExpLog L) (X : L) : TrigRouted3 e → Prop
  | .noRoute => True
  | .routed p _ r₃ =>
      (r₃.verdict = some true →
        trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₃) ∧
      (r₃.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-! ## Statements W9–W10: the trig route on `routeExpr3` -/

/-- **W9 (`routeExpr3` in a model without `hgen`).** As ADR 0022's S3 (`routeExpr2_trueReads`):
in any `M` with an `ExpLog` structure where `e_t` is defined at `t′ = 1`, a `true` verdict of
`routeExpr3` holds in the reading `trueReads3`, and `e_t`'s value has an elementary integral over
`M`. *Plan: the values field is a model (`valField_model`); W8a there; W6/W6′'s realization
carried to `M` (`Risch/Trig/Lift.lean`), as S3.* -/
theorem routeExpr3_trueReads {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr : Producers) (pr2 : Producers2) (et : Expr)
    {M : Type u} [Field M] [Differential M] [Algebra C M]
    (hconst : ∀ c : C, (algebraMap C M c)′ = 0)
    (hC : ∀ y : M, y′ = 0 → y ∈ (algebraMap C M).range) (S' : ExpLog M) (t' : M)
    (ht : t'′ = 1) (hdef : et.Defined S' t') (h : (routeExpr3 pr pr2 et).verdict = some true) :
    trueReads3 C S' t' (routeExpr3 pr pr2 et) ∧ HasElementaryIntegral M (et.eval S' t') := by
  sorry

/-- **W10a (provenance).** `routeTrig3`'s verdict is `routeExpr3`'s on the computed `e_t`. -/
theorem routeTrig3_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) :
    (routeTrig3 pr pr2 e).verdict = (routeExpr3 pr pr2 p.et).verdict := by
  unfold routeTrig3
  split
  · simp_all
  · simp_all [TrigRouted3.verdict]
    subst_vars
    rfl

/-- **W10b (no answer lost).** A definite verdict of ADR 0022's `routeTrig` is `routeTrig3`'s. -/
theorem routeTrig3_verdict_of (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (b : Bool)
    (h : (routeTrig pr pr2 e).verdict = some b) : (routeTrig3 pr pr2 e).verdict = some b := by
  cases hp : toTrig e with
  | none =>
    unfold routeTrig at h
    split at h <;> simp_all [TrigRouted.verdict]
  | some p =>
    rw [routeTrig3_eq pr pr2 e p hp]
    rw [routeTrig_eq pr pr2 e p hp] at h
    exact routeExpr3_verdict_of pr pr2 p.et b h

section TrigSound

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W10c (`notElementary` transfers).** As ADR 0022's S4, with `routeExpr3`. Proved from W8a,
W8c and W10a: S4's model construction, then the shared change-of-generator library's
`Risch.ChangeGen.not_changeGen_tower` with S4's tower `towerOverValField` (instead of a copy of S4's
tail). -/
theorem routeTrig3_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  obtain ⟨p, hp⟩ : ∃ p, toTrig e = some p := by
    cases hp : toTrig e with
    | none => unfold routeTrig3 at h; split at h <;> simp_all [TrigRouted3.verdict]
    | some p => exact ⟨p, rfl⟩
  have hv : (routeExpr3 pr pr2 p.et).verdict = some false := by
    rw [← routeTrig3_eq pr pr2 e p hp]; exact h
  obtain ⟨hw, ht1, hdefM, hevM, hq, hA, huF⟩ := scaled_setup hC σ hσ S X hX e hdef p hp
  have hconstM := scaled_const hconst (wOf σ S X p.q)
  have hF := valField_stable hconstM (S.scale (wOf σ S X p.q)) _ ht1 p.et hdefM
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, hevF⟩ :=
    valField_model hconstM (scaled_constants hC hw) (S.scale (wOf σ S X p.q)) _ ht1 p.et hdefM
  let _ := restrictDifferential _ hF
  have hnot := verdict3_false_holds _ hv
    (routeExpr3_sound (C := C) pr pr2 p.et hcF hCF _ _ hXF hgenF hdefF)
  -- the tail: the shared change-of-generator library (`Risch/ChangeGen.lean`), with S4's tower
  obtain ⟨T⟩ := towerOverValField hC σ hσ S X hX e hgen hdef p.q hq hA hw _
    (huF _ (mem_valField_X (S.scale (wOf σ S X p.q)) _ p.et))
  exact Risch.ChangeGen.not_changeGen_tower hw _ hF T _ (by rw [← hevM, ← hevF]) hnot

/-- **W10d (`integral` transfers).** As ADR 0022's S5, with `routeExpr3` and `trueReads3`. -/
theorem routeTrig3_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr3 pr pr2 p.et).verdict = some true) :
    trueReads3 C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr3 pr pr2 p.et) := by
  sorry

/-- **W10e (the corollary).** As ADR 0022's S5′. -/
theorem routeTrig3_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  sorry

/-- **W10f (soundness).** As ADR 0022's S3: every answer holds (Q9). -/
theorem routeTrig3_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig3 pr pr2 e).Holds C σ S X := by
  unfold routeTrig3
  split
  · trivial
  · rename_i p hp
    refine ⟨fun hv => routeTrig3_integral pr pr2 e hconst hC σ hσ S X hX hgen hdef p hp hv,
      fun hv => routeTrig3_notElementary pr pr2 e hconst hC σ hσ S X hX hgen hdef ?_⟩
    rw [routeTrig3_eq pr pr2 e p hp]; exact hv

end TrigSound

/-- **W10g (no flip).** As ADR 0022's S6. -/
theorem routeTrig3_no_flip {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig3 pr pr2 e).verdict = some true ∧ (routeTrig3 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, σ, S, X, hconst, hC, hσ, hX, hgen, hdef⟩ := hmod
  exact routeTrig3_notElementary pr' pr2' e hconst hC σ hσ S X hX hgen hdef h₂
    (routeTrig3_hasElementaryIntegral pr pr2 e hconst hC σ hσ S X hX hgen hdef h₁)

end Risch.Trig
