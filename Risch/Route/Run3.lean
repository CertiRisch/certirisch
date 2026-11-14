import Risch.Route.Norm

/-!
# ADR 0024, Q4–Q7 and W6–W8: the run `routeExpr3`

Signed off as ADR 0024 draft v2 (lead, 2026-11-14). `routeExpr3` calls ADR 0017's `routeExpr2`
first and acts only where it gives ADR 0008's report back on a routable report: then Hyp, HypB,
HypK on the normalized problem `normXY p`.
-/

universe u

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open CompPoly CPolynomial
open scoped Differential

/-! ## Q4–Q5: the routed answer and the run -/

/-- **Q4.** The answer of the extended run: ADR 0017's (`base`), or a Hyp-family entry point's
answer on the normalized problem `nq.q` of `toXY e`'s problem (`hp`, `hq`). -/
inductive Routed3 (e : Expr) where
  | base (r : Routed2 e)
  | hyp (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (r : HypResult (nq.q.toHyp s))
  | hypB (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (r : HypBResult (nq.q.toHyp s))
  | hypK (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
      (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))

/-- **Q5. The run.** `routeExpr2` first. Only where it gives ADR 0008's report back on a routable
report (`.base (.direct r)`, `routable r`), with `toXY e = some p` and `normXY p = some nq`: Hyp
(ADR 0014's producer `pr.hyp`), then HypB (`pr2.hypB`), then HypK (`pr2.hypK`, with empty
stage-2a and `ℚ` producers, as ADR 0017's E6), **each on `nq.q`**. A refusal falls through; the
last gives the report back. The producers are ADR 0014/0017's (untrusted), asked about `nq.q`. -/
def routeExpr3 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed3 e :=
  match routeExpr2 pr pr2 e with
  | .base (.direct r) =>
    if routable r then
      match hp : toXY e with
      | some p =>
        match hq : normXY p with
        | some nq =>
          let viaHypK : Routed3 e :=
            match pr2.hypK nq.q with
            | some (s, o) =>
              match rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) with
              | .refused .. => .base (.base (.direct r))
              | h => .hypK p hp nq hq s o h
            | none => .base (.base (.direct r))
          let viaHypB : Routed3 e :=
            match pr2.hypB nq.q with
            | some (s, ca, cl) =>
              match rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s) with
              | .refused _ _ => viaHypK
              | h => .hypB p hp nq hq s h
            | none => viaHypK
          match pr.hyp nq.q with
          | some (s, c) =>
            match rischHyp (fun _ => some c) (nq.q.toHyp s) with
            | .refused _ => viaHypB
            | h => .hyp p hp nq hq s h
          | none => viaHypB
        | none => .base (.base (.direct r))
      | none => .base (.base (.direct r))
    else .base (.base (.direct r))
  | r => .base r

/-! ## Q6–Q7: meaning and verdict -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **Q6.** What an answer means in `S` at `X`, about `e.eval S X`: `routeExpr2`'s meaning on
`base`; on the normalized routes, ADR 0017's E8 readings with the normalized input `nq.q.toHyp s`
(`hypReads`, `hypBReads`, `hypKReads`: realizations of `Y² = P` in `D`-stable subfields whose
source value is `e`'s), and for `notElementary`-kind answers the `L`-level claim (ADR 0017's
decision 7). HypK's `.base` is `False` (unreachable, as in E8). -/
def Routed3.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed3 e → Prop
  | .base r => r.Holds C S X
  | .hyp _ _ nq _ s r =>
    match r with
    | .integral .. => hypReads C (nq.q.toHyp s) r (e.eval S X)
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True
  | .hypB _ _ nq _ s r =>
    match r with
    | .stage2a (.integral ..) | .integralLog .. => hypBReads C (nq.q.toHyp s) r (e.eval S X)
    | .stage2a (.notElementary ..) | .notElementaryLog .. =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hypK _ _ nq _ s o r =>
    match r with
    | .integralLogK .. => hypKReads C o (nq.q.toHyp s) r (e.eval S X)
    | .base _ => False
    | .refused .. => True

end Meaning

/-- **Q7.** The verdict. -/
def Routed3.verdict {e : Expr} : Routed3 e → Option Bool
  | .base r => r.verdict
  | .hyp _ _ _ _ _ (.integral ..) => some true
  | .hyp _ _ _ _ _ (.notElementary ..) => some false
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) | .hypB _ _ _ _ _ (.integralLog ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) | .hypB _ _ _ _ _ (.notElementaryLog ..) =>
      some false
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => some true
  | _ => none


/-! ## Statements W6–W8 (signed off; `sorry` until proved in stage N2) -/

section Bridges

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W6 (K4 on the normalized problem).** With Hyp's source check on the normalized input,
E2E's hypotheses give a `D`-stable `K = C(X, y) = C(X, Y) ⊆ L`, a realization of `Y² = P` in `K`
whose source value is `e`'s, and the transport of non-elementarity from `L` to `K`. *Plan: K4
(`hyp_bridge`) on `p` with the stored part `⟨s.A, s.B/g⟩` (W2′), then W4 in `K`.* -/
theorem hyp_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  obtain ⟨hk, hn, -⟩ := normXY_spec hq
  have hsrc' : checkSrcH (p.toHyp ⟨s.A, s.B / nq.g⟩) = true := by
    rw [← checkSrcH_norm hq s]; exact hsrc
  obtain ⟨K, hK, R, hval, htr⟩ :=
    hyp_bridge hp hk hn ⟨s.A, s.B / nq.g⟩ hsrc' hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  obtain ⟨R', -, -, hR'⟩ := hypRealization_norm hq s.A (s.B / nq.g) s.A s.B R
  refine ⟨K, hK, R', ?_, ?_⟩
  · exact (congrArg (fun z : K => (z : L)) hR').trans hval
  · intro hE
    have := htr hE
    convert this using 2
    exact hR'

/-- **W6′ (N2′ on the normalized problem).** As W6, over `ℚ(√d)` (`evK` as N2′). -/
theorem hypK_bridge_norm {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X := by
  obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  refine ⟨K, hK, { R with
    evK := R.psi.comp (ρS C σ)
    agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ_univ C σ g, R.ev_eq] }, hval⟩

end Bridges

/-! ### W7: provenance and conservativity -/

/-- **W7a.** Every `.base` answer of the extended run is `routeExpr2`'s. -/
theorem routeExpr3_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed2 e)
    (h : routeExpr3 pr pr2 e = .base r) : r = routeExpr2 pr pr2 e := by
  unfold routeExpr3 at h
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

/-- **W7b (conservativity).** Where `routeExpr2` does not give a routable report back, the
extended run is `routeExpr2`'s answer. -/
theorem routeExpr3_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false) :
    routeExpr3 pr pr2 e = .base (routeExpr2 pr pr2 e) := by
  unfold routeExpr3
  split
  · rename_i r hr
    rw [hr]
    simp [h r hr]
  · rfl

/-- **W7c (no answer lost).** A definite verdict of `routeExpr2` is `routeExpr3`'s. -/
theorem routeExpr3_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr2 pr pr2 e).verdict = some b) : (routeExpr3 pr pr2 e).verdict = some b := by
  by_cases hb : ∀ r : ExprResult e, routeExpr2 pr pr2 e = .base (.direct r) → routable r = false
  · rw [routeExpr3_base pr pr2 e hb]; exact h
  · obtain ⟨r, hr, hrt⟩ : ∃ r, routeExpr2 pr pr2 e = .base (.direct r) ∧ routable r = true := by
      by_contra hc
      exact hb fun r hr => by
        by_contra h'
        exact hc ⟨r, hr, by simpa using h'⟩
    rw [hr] at h
    rcases r with ⟨c, o, ho, rr⟩ | _ | _ <;> simp_all [Routed2.verdict, Routed.verdict, routable]

/-- **W7d (provenance, Hyp).** A normalized Hyp answer is `rischHyp` on the normalized problem of
`toXY e`'s problem with ADR 0014's Hyp producer's offer for it, after `routeExpr2` gave the
routable report back; never a refusal. -/
theorem routeExpr3_hyp (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hyp p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ c, pr.hyp nq.q = some (s, c) ∧ r = rischHyp (fun _ => some c) (nq.q.toHyp s)) ∧
      ∀ w, r ≠ .refused w := by
  unfold routeExpr3 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, ⟨_, by assumption, rfl⟩, hne⟩
  next r₀ hr₀ => cases h

/-- **W7d (provenance, HypB).** -/
theorem routeExpr3_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (h : routeExpr3 pr pr2 e = .hypB p hp nq hq s r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB nq.q = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl := by
  unfold routeExpr3 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, ⟨_, _, by assumption, rfl⟩, hne⟩
  next r₀ hr₀ => cases h

/-- **W7d (provenance, HypK).** -/
theorem routeExpr3_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (h : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r) :
    (∃ r₀, routeExpr2 pr pr2 e = .base (.direct r₀) ∧ routable r₀ = true) ∧
      pr2.hypK nq.q = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk := by
  unfold routeExpr3 at h
  split at h
  next r₀ hr₀ =>
    simp only at h
    repeat' (first
      | (cases h; done)
      | (simp at h; done)
      | split at h)
    all_goals
      cases h
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, by assumption, rfl, hne⟩
  next r₀ hr₀ => cases h

/-! ### W8: soundness and no flip -/

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **W8a (soundness).** Under E2E's hypotheses every answer of the extended run holds (Q6).
*Plan: N5 on `base` (`routeExpr2_sound` via W7a); on the normalized routes W6/W6′ (the
realization exists, and non-elementarity transports) and the entry points' per-realization
soundness (`rischHyp_sound`, `rischHypB_sound`, `rischHypK_sound`) on `nq.q.toHyp s`.* -/
theorem routeExpr3_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr3 pr pr2 e).Holds C S X := by
  generalize hr : routeExpr3 pr pr2 e = r
  cases r with
  | base r =>
    rw [routeExpr3_base_eq pr pr2 e r hr]
    exact routeExpr2_sound pr pr2 e hconst hC S X hX hgen hdef
  | hyp p hp nq hq s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 e p hp nq hq s r hr
    have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealization (nq.q.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHyp_sound (fun _ => some c) (nq.q.toHyp s) R; rwa [← hrc] at this
    rcases r with ⟨c', h, hb⟩ | ⟨c', h, hl⟩ | why
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := h
      obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := h
      obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      intro hE
      exact (hsound K hK R).2 (htr hE)
    · trivial
  | hypB p hp nq hq s r =>
    obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 e p hp nq hq s r hr
    have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealization (nq.q.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHypB_sound (fun _ => ca) (fun _ => some cl) (nq.q.toHyp s) R
      rwa [← hrc] at this
    rcases r with (⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why) | ⟨c', hh⟩ | ⟨c', c₂, hh, hl⟩ | ⟨w, wl⟩
    · simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := hh
      obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
    · simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨⟨⟨-, hsrc⟩, -⟩, -⟩, -⟩ := hh
      obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      intro hE
      exact (hsound K hK R).2 (htr hE)
    · trivial
    · simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨-, hsrc⟩, -⟩ := hh
      obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
    · simp only [Bool.and_eq_true] at hh
      obtain ⟨⟨-, hsrc⟩, -⟩ := hh
      obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge_norm hp hq s hsrc hconst hC S X hX hgen hdef
      intro hE
      exact (hsound K hK R).2.2.2.2 (htr hE)
    · trivial
  | hypK p hp nq hq s o r =>
    obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 e p hp nq hq s o r hr
    have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHypK_sound (fun _ => none) (fun _ => none) (fun _ => some o.c) (nq.q.toHyp s) R
      rwa [← hrc] at this
    rcases r with rb | ⟨c, hh⟩ | ⟨w, wl, wk⟩
    · exact rischHypK_empty_ne_base _ _ rb hrc.symm
    · have hh' := hh
      simp only [Bool.and_eq_true] at hh'
      obtain ⟨⟨-, hsrc⟩, -⟩ := hh'
      obtain ⟨K, hK, R, hval⟩ := hypK_bridge_norm hp hq s o hsrc hconst hC S X hX hgen hdef
      exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
    · trivial

/-- **W8b.** A `true` verdict gives an elementary integral over `L` (as N5′). -/
theorem routeExpr3_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr3 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr3_sound pr pr2 e hconst hC S X hX hgen hdef
  generalize hr : routeExpr3 pr pr2 e = r at h hH
  cases r with
  | base r =>
    rw [routeExpr3_base_eq pr pr2 e r hr] at h
    exact routeExpr2_integral pr pr2 e hconst hC S X hX hgen hdef h
  | hyp p hp nq hq s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 e p hp nq hq s r hr
    rcases r with ⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
      let _ : Differential K := restrictDifferential K hK
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
      have hK' := rischHyp_hasElementaryIntegral (fun _ => some c) (nq.q.toHyp s) R hrc.symm
      have hlf := lf_val K hK (liouville hK')
      rw [← hval]
      exact (hasElementaryIntegral_of_liouville hlf).anyConstants
    · simp [Routed3.verdict] at h
    · simp [Routed3.verdict] at h
  | hypB p hp nq hq s r =>
    obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 e p hp nq hq s r hr
    rcases r with (⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why) | ⟨c', hh⟩ | ⟨c', c₂, hh, hl⟩ | ⟨w, wl⟩
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
      let _ : Differential K := restrictDifferential K hK
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
      have hK' := rischHyp_hasElementaryIntegral (fun _ => ca) (nq.q.toHyp s) R
        (rischHypB_eq_stage2a _ _ _ _ hrc.symm)
      have hlf := lf_val K hK (liouville hK')
      rw [← hval]
      exact (hasElementaryIntegral_of_liouville hlf).anyConstants
    · simp [Routed3.verdict] at h
    · simp [Routed3.verdict] at h
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
      let _ : Differential K := restrictDifferential K hK
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
      have hK' := rischHypB_integralLog_elementary (fun _ => ca) (fun _ => some cl)
        (nq.q.toHyp s) R hrc.symm
      have hlf := lf_val K hK (liouville hK')
      rw [← hval]
      exact (hasElementaryIntegral_of_liouville hlf).anyConstants
    · simp [Routed3.verdict] at h
    · simp [Routed3.verdict] at h
  | hypK p hp nq hq s o r =>
    rcases r with rb | ⟨c, hh⟩ | ⟨w, wl, wk⟩
    · exact hH.elim
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
      let _ : Differential K := restrictDifferential K hK
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
      have hK' := checkLogK_sound hh R
      have hlf := lf_val K hK (liouville hK')
      rw [← hval]
      exact (hasElementaryIntegral_of_liouville hlf).anyConstants
    · simp [Routed3.verdict] at h

/-- **W8c.** A `false` verdict's meaning is the `L`-level claim. -/
theorem verdict3_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed3 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict2_false_holds r h hH
  | hyp p hp nq hq s r =>
    rcases r with _ | _ | _
    all_goals first | exact hH | (simp [Routed3.verdict] at h)
  | hypB p hp nq hq s r =>
    rcases r with (_ | _ | _) | _ | _ | _
    all_goals first | exact hH | (simp [Routed3.verdict] at h)
  | hypK p hp nq hq s o r => rcases r with _ | _ | _ <;> simp [Routed3.verdict] at h

end Sound

/-- **W8d (no flip).** No `true`/`false` pair from two runs (any producers) on one `e` with a
model of E2E's hypotheses. With W7c, this covers pairs of a `routeExpr2` and a `routeExpr3` run. -/
theorem routed3_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr3 pr pr2 e).verdict = some true ∧ (routeExpr3 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict3_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr3_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr3_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

end Risch.Route
