import Risch.Route.Run

/-!
# ADR 0014, R2: the body equations (K6), K4a, and the link to F3 (Appendix D)
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

/-- **K6 (body equations; rule 9c).** A routed answer comes from a routable report of
`integrateExpr e`, on the problem `toXY` computed from `e`, with the producer's stored part and
certificate passed unchanged to the signed-off run, and (v2, L-1) never `invalidTower`. (One
statement per route.) -/
theorem routeExpr_g0 (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (r : G0Result (p.toG0 s))
    (h : routeExpr pr e = .g0 p hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.g0 p = some (s, c) ∧ r = rischG0With (fun _ => some c) (p.toG0 s)) ∧
      g0Invalid r = false := by
  unfold routeExpr at h
  dsimp only at h
  repeat' (first | (cases h; done) | split at h)
  rename_i hr p' hp' hk' o s' c hc r' hnr hni
  simp only [Routed.g0.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [heq_iff_eq] at h
  subst h
  refine ⟨hr, ⟨c, hc, rfl⟩, ?_⟩
  unfold g0Invalid
  split
  · rename_i c' hc' hs' w hw
    exact absurd hw (hni c' hc' hs' w)
  · rfl

theorem routeExpr_sub (pr : Producers) (e : Expr) (p : XYProblem) (k : SubKind)
    (hp : toXY e = some p) (hk : p.kind = .sub k) (s : G0Stored) (r : SubResult (p.toSub k s))
    (h : routeExpr pr e = .sub p k hp hk s r) :
    routable (integrateExpr e) = true ∧
      (∃ c, pr.sub p = some (s, c) ∧ r = rischSubWith (fun _ => some c) (p.toSub k s)) ∧
      subInvalid r = false := by
  unfold routeExpr at h
  dsimp only at h
  repeat' (first | (cases h; done) | split at h)
  rename_i hni
  simp only [Routed.sub.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  rw [heq_iff_eq] at h
  subst h
  refine ⟨by assumption, ⟨_, by assumption, rfl⟩, ?_⟩
  unfold subInvalid
  split
  · rename_i c' hc' hs' w hw
    exact absurd hw (hni c' hc' hs' w)
  · rfl

theorem routeExpr_hyp (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (r : HypResult (p.toHyp s))
    (h : routeExpr pr e = .hyp p hp hk hn s r) :
    routable (integrateExpr e) = true ∧
      ∃ c, pr.hyp p = some (s, c) ∧ r = rischHyp (fun _ => some c) (p.toHyp s) := by
  unfold routeExpr at h
  dsimp only at h
  repeat' (first | (cases h; done) | split at h)
  all_goals
    simp only [Routed.hyp.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [heq_iff_eq] at h
    subst h
    exact ⟨by assumption, _, by assumption, rfl⟩

/-- **K6b.** Otherwise the answer is ADR 0008's, unchanged. -/
theorem routeExpr_direct (pr : Producers) (e : Expr) (r : ExprResult e)
    (h : routeExpr pr e = .direct r) : r = integrateExpr e := by
  unfold routeExpr at h
  dsimp only at h
  repeat' (first | (cases h; done) | (cases h; rfl) | split at h)

section F3

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **K4a (Hyp's integral answer names its antiderivative).** For an `integral` answer with
`c.lin = .sol b`, in **every** realization the source integrand is `A + ((h + b)·y)′`. With F3
merged this is F3's E7 read through H8 (`rischHyp_sound`). -/
theorem rischHyp_integral_deriv (prod : HypInput → Option HypCert) (inp : HypInput)
    {c : HypCert} {h} {hb} (hr : rischHyp prod inp = .integral c h hb) {b : Lvl 0}
    (hcb : c.lin = .sol b) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev b) * R.y)′ := by
  have := rischHyp_soundOdd prod inp R
  rw [hr] at this
  obtain ⟨-, h'⟩ := this
  simpa [LinWit.solVal, hcb] using h'

/-! The next two lemmas are the ADR 0014 re-review's (`~/scratch/review-adr14v2/d/Link.lean`,
`notes/reviews/2026-11-10-adr14-v2.md`, answer 1), adopted as ADR 0014's Appendix D says. With
F3 merged, F6 quantifies over F3's predicate itself, so each is F3's G3/J3s (`rischG0_sound`,
`rischSub_sound`); the re-review's third lemma, `certRHS_eq_certVal`, has no counterpart, since
`certRHS` is not defined. -/

/-- Route `g0`: the "for every realization" conjunct of a routed `integral` (re-review). -/
theorem g0_forall_of_F3 (prod : G0Input → Option ParamCert) (inp : G0Input) (v : L) :
    ∀ R : OrigRealization inp C L, R.srcVal inp.src.f = v → (rischG0With prod inp).Holds R :=
  fun R _ => rischG0_sound prod inp R

/-- Route `sub`: likewise (re-review). -/
theorem sub_forall_of_F3 (prod : SubInput → Option ParamCert) (inp : SubInput) (v : L) :
    ∀ R : SubRealization inp C L, R.srcVal inp.src.f = v → (rischSubWith prod inp).Holds R :=
  fun R _ => rischSub_sound prod inp R

end F3

end Risch.Route
