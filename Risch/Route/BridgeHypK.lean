import Risch.Route.BridgeG0K
import Risch.HypK.Exists

/-!
# ADR 0017, T3′: the HypK route

* **N2′** `hypK_bridge`: with Hyp's source check on the routed input, E2E's hypotheses give a
  `D`-stable `K = C(x, y) ⊆ L` and a realization over `ℚ(√d)` in `K` whose source is `e`'s value.
  K4 (`hyp_bridge`) gives the `HypRealization`; `evK := R.psi ∘ ρS C σ` with
  `σ : ℚ(√d) →+* C` from `IsAlgClosed.lift` (ADR 0015's M7 construction), `agree` by
  `rhoS_ofQ_univ` and `R.ev_eq`.
* **N6** `routeExpr2_hypK` (provenance), and N5 / N5′ on the `hypK` route
  (`routeExpr2_holds_hypK`, `routeExpr2_integral_hypK`). With empty stage-2a and `ℚ`-log
  producers `rischHypB` refuses (`rischHypB_empty_refused`), so a routed HypK answer is never
  `.base` (E8's `False` case).

N7 for HypK is deferred (lead, ADR 0017 answer 3).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open scoped Differential

/-! ## N2′ -/

section N2

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N2′ (the HypK bridge; K4 with `evK`).** With Hyp's source check on the routed input,
E2E's hypotheses give a `D`-stable `K = C(x, y) ⊆ L` and a realization over `ℚ(√d)` in `K` whose
source is `e`'s value. -/
theorem hypK_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X := by
  obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge hp hk hn s hsrc hconst hC S X hX hgen hdef
  let _ : Differential K := restrictDifferential K hK
  let σ : QF o.d →+* C := (IsAlgClosed.lift : QF o.d →ₐ[ℚ] C).toRingHom
  refine ⟨K, hK, { R with
    evK := R.psi.comp (ρS C σ)
    agree := fun g => by rw [RingHom.comp_apply, rhoS_ofQ_univ C σ g, R.ev_eq] }, hval⟩

end N2

/-! ## N6 (provenance, HypK) -/

/-- **N6 (provenance, HypK).** A HypK answer is `rischHypK` on `toXY e`'s problem with the HypK
producer's offer (and empty stage-2a and `ℚ` producers), after ADR 0014's run gave the report
back; it is not a refusal. (That G0K and HypB refused or had no producer first is E6's body, not
stated here: review N-1.) -/
theorem routeExpr2_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.hypK p = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk := by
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
      rename_i hne
      exact ⟨⟨r₀, hr₀, by assumption⟩, by assumption, rfl, hne⟩
  next r₀ hr₀ => cases h

/-! ## N5 and N5′ on the `hypK` route -/

/-- With empty stage-2a and `ℚ`-log producers, `rischHypB` refuses (no certificate). -/
theorem rischHypB_empty_refused (inp : HypInput) :
    rischHypB (fun _ => none) (fun _ => none) inp = .refused .noCertificate .noCertificate := by
  simp [rischHypB, rischHyp]

/-- With empty stage-2a and `ℚ`-log producers, `rischHypK` never answers `.base` (E8's `False`
case is unreachable). -/
theorem rischHypK_empty_ne_base {F : Type} [Field F] [DecidableEq F] [CharZero F]
    (prodK : HypInput → Option (HypLogCertK F)) (inp : HypInput) (r : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) prodK inp ≠ .base r := by
  unfold rischHypK
  rw [rischHypB_empty_refused]
  dsimp only
  split
  · simp
  · split_ifs <;> simp

section N5

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N5 (the `hypK` route).** Through N2′ (`hypK_bridge`, the realization exists) and ADR 0015's
M4 (`rischHypK_sound`, every realization); `.base` is unreachable (`rischHypK_empty_ne_base`). -/
theorem routeExpr2_holds_hypK (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (p.toHyp s))
    (h : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r) :
    (Routed2.hypK p hp hk hn s o r).Holds C S X := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 e p hp hk hn s o r h
  have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∀ R : HypRealizationK (QF o.d) (p.toHyp s) C K, r.Holds R := by
    intro K hK
    let _ : Differential K := restrictDifferential K hK
    intro R
    have := rischHypK_sound (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) R
    rwa [← hrc] at this
  rcases r with rb | ⟨c, hh⟩ | ⟨w, wl, wk⟩
  · exact rischHypK_empty_ne_base _ _ rb hrc.symm
  · have hh' := hh
    simp only [Bool.and_eq_true] at hh'
    obtain ⟨⟨-, hsrc⟩, -⟩ := hh'
    obtain ⟨K, hK, R, hval⟩ := hypK_bridge hp hk hn s o hsrc hconst hC S X hX hgen hdef
    exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
  · trivial

/-- **N5′ (the `hypK` route).** A routed HypK `integralLogK` gives an elementary integral of
`e`'s value, over `L` with any constants (ADR 0015's M3 `checkLogK_sound` in `K`, then `lf_val` to
`L`). -/
theorem routeExpr2_integral_hypK (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (p.toHyp s))
    (h : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r)
    (hv : (Routed2.hypK p hp hk hn s o r).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr2_holds_hypK pr pr2 e hconst hC S X hX hgen hdef p hp hk hn s o r h
  rcases r with rb | ⟨c, hh⟩ | ⟨w, wl, wk⟩
  · exact hH.elim
  · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
    let _ : Differential K := restrictDifferential K hK
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
    have hK' := checkLogK_sound hh R
    have hlf := lf_val K hK (liouville hK')
    rw [← hval]
    exact (hasElementaryIntegral_of_liouville hlf).anyConstants
  · simp [Routed2.verdict] at hv

end N5

end Risch.Route
