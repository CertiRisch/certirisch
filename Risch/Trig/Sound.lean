import Risch.Trig.Reads

/-!
# Trig descent: S3–S6 (ADR 0022, stage S3)

The statements S4 `routeTrig_notElementary`, S5 `routeTrig_integral`, S5′
`routeTrig_hasElementaryIntegral`, S3 `routeTrig_sound` and S6 `routeTrig_no_flip` (signed off
2026-11-12, verbatim from Appendix A, draft v5).

*Route.* `M = Scaled L w`, `w = (t′)⁻¹`, is a model of `e_t` at `t` except for `hgen`; the values
field `F = C(t, values of e_t's subterms) ⊆ M` with the restricted derivation and structure is a
full model (`valField_model`), so ADR 0017's N5 holds there. `notElementary`: none over `F`, so
none over `M` (`M` is an elementary tower over `F`, `towerOverValField`, and
`anyConstants_of_tower`), so none over `L` (G2). `integral`: see `Risch/Trig/Reads.lean`.
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

variable {L : Type u} [Field L] [Differential L]

/-- A verdict of the trig route is `routeExpr2`'s on the computed `e_t`. -/
lemma routeTrig_verdict_some {pr : Producers} {pr2 : Producers2} {e : ExprK QI} {b : Bool}
    (h : (routeTrig pr pr2 e).verdict = some b) :
    ∃ p, toTrig e = some p ∧ (routeExpr2 pr pr2 p.et).verdict = some b := by
  cases hp : toTrig e with
  | none =>
    unfold routeTrig at h
    split at h
    · simp [TrigRouted.verdict] at h
    · simp_all
  | some p => exact ⟨p, rfl, by rw [← routeTrig_eq pr pr2 e p hp]; exact h⟩

section Setup
variable {C : Type u} [Field C] [Algebra C L]

/-- **The scaled model of `e_t`** (S2 read in `M = Scaled L w`): `w ≠ 0`, `t′ = 1` under `w·D`,
`e_t` defined at `t` with value `w·e`, and every intermediate field holding `t` holds `u`. -/
theorem scaled_setup (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    let w := wOf σ S X p.q
    let t := tOf σ (uOf σ S X p.q)
    w ≠ 0 ∧ (Scaled.of t : Scaled L w)′ = 1 ∧ p.et.Defined (S.scale w) (Scaled.of t) ∧
      p.et.eval (S.scale w) (Scaled.of t) = Scaled.of (w * e.eval σ S X) ∧
      p.q ≠ 0 ∧ σ (ι * (p.q : QI)) * X ∈ S.A ∧
      ∀ F : IntermediateField C (Scaled L w), Scaled.of t ∈ F →
        (Scaled.of (uOf σ S X p.q) : Scaled L w) ∈ F := by
  intro w t
  obtain ⟨hA, -, -, ht', ht'0, hdefT, heval⟩ := toTrig_sound σ hσ S X hX e hdef p hp
  have hw : w ≠ 0 := inv_ne_zero ht'0
  have hq : p.q ≠ 0 := by
    intro h0; apply ht'0; rw [ht', h0]; simp
  obtain ⟨-, -, -, -, -, -, hmob⟩ := uOf_tOf σ hσ S X hX hq hA
  obtain ⟨hevM, hdefM⟩ := expr_eval_scale S w t p.et
  refine ⟨hw, Scaled.val_injective w ?_, hdefM.mpr hdefT, ?_, hq, hA, fun F htF => ?_⟩
  · rw [Scaled.val_deriv]; exact inv_mul_cancel₀ ht'0
  · rw [hevM, heval]
    congr 1
    change p.et.eval S t = (t′)⁻¹ * (t′ * p.et.eval S t)
    rw [← mul_assoc, inv_mul_cancel₀ ht'0, one_mul]
  · have hiF := scaled_const_mem hC w F (hσ ι)
    have : (Scaled.of (uOf σ S X p.q) : Scaled L w) =
        (1 + Scaled.of (σ ι) * Scaled.of t) / (1 - Scaled.of (σ ι) * Scaled.of t) := by
      rw [hmob]
      simp only [scaled_of_eq, map_div₀, map_add, map_sub, map_mul, map_one]
      rfl
    rw [this]
    exact F.div_mem (F.add_mem F.one_mem (F.mul_mem hiF htF))
      (F.sub_mem F.one_mem (F.mul_mem hiF htF))

end Setup

-- the signed-off statements' variables, exactly as in ADR 0022's Appendix A (instance order)
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **S4 (`notElementary` transfers).** If `routeExpr2` answers `notElementary` on `e_t`, `e` has
no elementary integral over `L`. *Plan (review L-3):* the `x`-free part
`F = C(t, values of e_t's subterms)` (it contains `Lg A`) is `D`-stable; with a restricted
`ExpLog` (a local `letI`) and the scaled derivation it is a model of `e_t`; `L` is elementary over
`F` through `iq·X` (a logarithm: `(iqX)′ = u′/u`) and radicals; G2 and `ElementaryTower`
transitivity (new library work) give the `L`-level claim. The `false` half of S3. -/
theorem routeTrig_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  obtain ⟨p, hp, hv⟩ := routeTrig_verdict_some h
  obtain ⟨hw, ht1, hdefM, hevM, hq, hA, huF⟩ := scaled_setup hC σ hσ S X hX e hdef p hp
  set w := wOf σ S X p.q
  set t := tOf σ (uOf σ S X p.q)
  have hconstM := scaled_const hconst w
  have hCM := scaled_constants hC hw
  -- the model on the values field of `e_t`
  set F := valField C (S.scale w) (Scaled.of t) p.et
  have hF := valField_stable hconstM (S.scale w) _ ht1 p.et hdefM
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, hevF⟩ :=
    valField_model hconstM hCM (S.scale w) _ ht1 p.et hdefM
  let _ : Differential F := restrictDifferential F hF
  have HF := routeExpr2_sound (C := C) pr pr2 p.et hcF hCF _ _ hXF hgenF hdefF
  have hnot := verdict2_false_holds _ hv HF
  -- `M` is an elementary tower over `F`
  obtain ⟨TL⟩ := towerOverValField hC σ hσ S X hX e hgen hdef p.q hq hA hw F
    (huF F (mem_valField_X _ _ _))
  have _ : DifferentialAlgebra F (Scaled L w) := differentialAlgebra_restrict_top F hF
  intro hE
  apply hnot
  apply anyConstants_of_tower TL
  have h2 := (hasElementaryIntegral_scale_iff hw (e.eval σ S X)).2.mp hE
  convert h2 using 1
  rw [← hevM, ← hevF]
  rfl

-- `hgen` is not needed: `routeExpr2_trueReads` works in any model (the values field supplies it).
set_option linter.unusedVariables false in
/-- **S5 (`integral` transfers).** If `routeExpr2` answers `integral` on `e_t`, its own meaning
(`trueReads`: the entry point's certificate-reading meaning per realization in a `D`-stable
subfield, or ADR 0008's for `direct`) holds in the scaled structure `Scaled L w` at `t`. *Plan: the ∃ part from the `x`-free
model (S4's construction), the ∀ part by the entry points' per-realization soundness, as ADR
0017's N5 (risk R1).* The `true` half of S3. -/
theorem routeTrig_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr2 pr pr2 p.et).verdict = some true) :
    trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr2 pr pr2 p.et) := by
  obtain ⟨hw, ht1, hdefM, -⟩ := scaled_setup hC σ hσ S X hX e hdef p hp
  exact (routeExpr2_trueReads pr pr2 p.et (scaled_const hconst _) (scaled_constants hC hw)
    (S.scale (wOf σ S X p.q)) _ ht1 hdefM h).1

-- `hgen` is not needed: `routeExpr2_trueReads` works in any model (the values field supplies it).
set_option linter.unusedVariables false in
/-- **S5′.** The corollary: an elementary integral over `L`, any constants. *Plan (as ADR 0017's
N5′; re-check N-1):* the entry point's F3 identity in the realization's subfield `K` is a
Liouville identity; it holds in `Scaled L w` (`K` a differential subfield); H8
(`hasElementaryIntegral_of_liouville`) there; then G2 back to `L`. -/
theorem routeTrig_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  obtain ⟨p, hp, hv⟩ := routeTrig_verdict_some h
  obtain ⟨hw, ht1, hdefM, hevM, -⟩ := scaled_setup hC σ hσ S X hX e hdef p hp
  have hI := (routeExpr2_trueReads pr pr2 p.et (scaled_const hconst _) (scaled_constants hC hw)
    (S.scale (wOf σ S X p.q)) _ ht1 hdefM hv).2
  rw [hevM] at hI
  exact (hasElementaryIntegral_scale_iff hw (e.eval σ S X)).2.mpr hI.anyConstants

/-- **S3 (soundness).** Every answer of the trig route holds, under ADR 0008's hypotheses for
`e` over `ℚ(i)` (`L` generated by `x` and the values of `e`'s subterms). -/
theorem routeTrig_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig pr pr2 e).Holds C σ S X := by
  unfold routeTrig
  split
  · trivial
  · rename_i p hp
    refine ⟨fun hv => routeTrig_integral pr pr2 e hconst hC σ hσ S X hX hgen hdef p hp hv,
      fun hv => routeTrig_notElementary pr pr2 e hconst hC σ hσ S X hX hgen hdef ?_⟩
    rw [routeTrig_eq pr pr2 e p hp]; exact hv

/-- **S6 (no flip).** Two runs with possibly different producers never answer `true` and `false`
on the same `e`, when a structure satisfying S3's hypotheses exists. -/
theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig pr pr2 e).verdict = some true ∧ (routeTrig pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, σ, S, X, hconst, hC, hσ, hX, hgen, hdef⟩ := hmod
  exact routeTrig_notElementary pr' pr2' e hconst hC σ hσ S X hX hgen hdef h₂
    (routeTrig_hasElementaryIntegral pr pr2 e hconst hC σ hσ S X hX hgen hdef h₁)

end Risch.Trig
