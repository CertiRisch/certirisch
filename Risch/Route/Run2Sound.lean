import Risch.Route.Run2
import Risch.Route.Sound

/-!
# ADR 0017, T1: conservativity, and the `base` and `hypB` routes

N4 (`routeExpr2_base`) and the `base` case: every `.base` answer of `routeExpr2` is ADR 0014's own
answer (`routeExpr2_base_eq`), so ADR 0014's K5 gives its meaning.
-/

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open scoped Differential

/-- **N4 (conservativity).** Wherever ADR 0014's run does not give ADR 0008's report back, the
extended run is ADR 0014's, unchanged. (A non-routable `.direct` answer is also returned
unchanged, by E6's definition; not stated: review N-1.) -/
theorem routeExpr2_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr pr e ≠ .direct r) :
    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by
  unfold routeExpr2
  split
  · rename_i r hr; exact absurd hr (h r)
  · rfl

/-- Every `.base` answer of the extended run is ADR 0014's answer. -/
theorem routeExpr2_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed e)
    (h : routeExpr2 pr pr2 e = .base r) : r = routeExpr pr e := by
  unfold routeExpr2 at h
  split at h
  next r₀ hr₀ =>
    rw [hr₀]
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | (injection h with h'; exact h'.symm)
      | split at h)
  next r₀ hr₀ =>
    injection h with h'
    exact h' ▸ rfl

/-- **N6 (provenance, HypB).** -/
theorem routeExpr2_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypB p hp hk hn s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB p = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl := by
  unfold routeExpr2 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      refine ⟨⟨r₀, hr₀, by assumption⟩, ⟨_, _, by assumption, rfl⟩, ?_⟩
      intro w wl hw
      rename_i hne
      exact hne w wl hw
  next r₀ hr₀ => cases h

/-! ## N5 on the `base` and `hypB` routes -/

section N5

universe u
variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N5 (the `base` route).** A `.base` answer is ADR 0014's, so K5 gives its meaning. -/
theorem routeExpr2_holds_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (r : Routed e) (h : routeExpr2 pr pr2 e = .base r) :
    (Routed2.base r).Holds C S X := by
  rw [routeExpr2_base_eq pr pr2 e r h]
  exact routeExpr_sound pr e hconst hC S X hX hgen hdef

/-- **N5 (the `hypB` route).** Through K4 (`hyp_bridge`, unchanged) and ADR 0013's G3
(`rischHypB_sound`, every realization). -/
theorem routeExpr2_holds_hypB (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (r : HypBResult (p.toHyp s))
    (h : routeExpr2 pr pr2 e = .hypB p hp hk hn s r) :
    (Routed2.hypB p hp hk hn s r).Holds C S X := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 e p hp hk hn s r h
  have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∀ R : HypRealization (p.toHyp s) C K, r.Holds R := by
    intro K hK
    let _ : Differential K := restrictDifferential K hK
    intro R
    have := rischHypB_sound (fun _ => ca) (fun _ => some cl) (p.toHyp s) R
    rwa [← hrc] at this
  rcases r with (⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why) | ⟨c', hh⟩ | ⟨c', c₂, hh, hl⟩ | ⟨w, wl⟩
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := hh
    obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge hp hk hn s hsrc hconst hC S X hX hgen hdef
    exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := hh
    obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge hp hk hn s hsrc hconst hC S X hX hgen hdef
    intro hE
    exact (hsound K hK R).2 (htr hE)
  · trivial
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨-, hsrc⟩, -⟩ := hh
    obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge hp hk hn s hsrc hconst hC S X hX hgen hdef
    exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨-, hsrc⟩, -⟩ := hh
    obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge hp hk hn s hsrc hconst hC S X hX hgen hdef
    intro hE
    exact (hsound K hK R).2.2.2.2 (htr hE)
  · trivial

/-- A `stage2a` answer of `rischHypB` is stage 2a's own answer. -/
theorem rischHypB_eq_stage2a (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (r : HypResult inp)
    (h : rischHypB prodA prodL inp = .stage2a r) : rischHyp prodA inp = r := by
  unfold rischHypB at h
  split at h
  · repeat' (first | (cases h) | split at h)
  · rename_i r' _; injection h

/-- **N5′ (the `hypB` route).** A routed HypB `integral` (stage 2a's or `integralLog`) gives an
elementary integral of `e`'s value, over `L` with any constants. -/
theorem routeExpr2_integral_hypB (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (r : HypBResult (p.toHyp s))
    (h : routeExpr2 pr pr2 e = .hypB p hp hk hn s r)
    (hv : (Routed2.hypB p hp hk hn s r).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr2_holds_hypB pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s r h
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 e p hp hk hn s r h
  rcases r with (⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why) | ⟨c', hh⟩ | ⟨c', c₂, hh, hl⟩ | ⟨w, wl⟩
  · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
    let _ : Differential K := restrictDifferential K hK
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
    have hK' := rischHyp_hasElementaryIntegral (fun _ => ca) (p.toHyp s) R
      (rischHypB_eq_stage2a _ _ _ _ hrc.symm)
    have hlf := lf_val K hK (liouville hK')
    rw [← hval]
    exact (hasElementaryIntegral_of_liouville hlf).anyConstants
  · simp [Routed2.verdict] at hv
  · simp [Routed2.verdict] at hv
  · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
    let _ : Differential K := restrictDifferential K hK
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
    have hK' := rischHypB_integralLog_elementary (fun _ => ca) (fun _ => some cl) (p.toHyp s) R
      hrc.symm
    have hlf := lf_val K hK (liouville hK')
    rw [← hval]
    exact (hasElementaryIntegral_of_liouville hlf).anyConstants
  · simp [Routed2.verdict] at hv
  · simp [Routed2.verdict] at hv

end N5

end Risch.Route
