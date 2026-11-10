import Risch.Route.BridgeHyp
import Risch.Route.Equations

/-!
# ADR 0014, R2: the routed end-to-end statement (K5) and its corollary (K5′)
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

/-- A `risch` answer other than `invalidTower` is on a regular tower (ADR 0006's H2 for `rischW`). -/
theorem isRegularTower_of_ne_invalid {n : ℕ} {T : Tower n} {f : Lvl n}
    (h : ∀ w, risch T f ≠ .invalidTower w) : IsRegularTower T := by
  by_contra hr
  obtain ⟨w, hw⟩ := (B1.rischW_invalidTower_iff T f).mpr hr
  exact h w hw

section K5

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **K5 (the routed end-to-end statement).** Under `integrateExpr_sound`'s hypotheses, for
**every** producer, the routed answer holds. -/
theorem routeExpr_sound (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr pr e).Holds C S X := by
  generalize hr : routeExpr pr e = r
  cases r with
  | direct r =>
    rw [routeExpr_direct pr e r hr]
    exact integrateExpr_sound e hconst hC S X hX hgen hdef
  | g0 p hp hk s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, hinv⟩ := routeExpr_g0 pr e p hp hk s r hr
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · have hrr := (rischG0Core_answer _ _ _ c' hc' hs' rr hrc.symm).2
      have hreg : IsRegularTower s.T := isRegularTower_of_ne_invalid (f := gOf (p.toG0 s) c')
        (fun w hw => by
          have : rr = .invalidTower w := hrr.trans hw
          subst this; simp [g0Invalid] at hinv)
      obtain ⟨R0, hR0⟩ := g0_bridge hp hk s hc' hs' hreg hconst hC S X hX hgen hdef
      have hsound : ∀ R : OrigRealization (p.toG0 s) C L,
          (G0Result.answer c' hc' hs' rr).Holds R := fun R => by
        have := rischG0_sound (fun _ => some c) (p.toG0 s) R; rwa [← hrc] at this
      cases rr with
      | integral ic hic => exact ⟨⟨R0, hR0⟩, fun R _ => hsound R⟩
      | notElementary =>
        have := hsound R0; simp only [G0Result.Holds] at this
        rw [hR0] at this; exact this
      | invalidTower w => simp [g0Invalid] at hinv
      | unknown reason =>
        cases reason with
        | parametricLogDeriv qs hne =>
          intro hno
          have := rischG0_unknown_sound (fun _ => some c) (p.toG0 s) c' hc' hs' qs hne hrc.symm hno R0
          rwa [hR0] at this
        | _ => trivial
    · trivial
  | sub p k hp hk s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, hinv⟩ := routeExpr_sub pr e p k hp hk s r hr
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · have hrr := (rischSubCore_answer _ _ _ c' hc' hs' rr hrc.symm).2
      have hreg : IsRegularTower s.T := isRegularTower_of_ne_invalid (f := gOfS (p.toSub k s) c')
        (fun w hw => by
          have : rr = .invalidTower w := hrr.trans hw
          subst this; simp [subInvalid] at hinv)
      obtain ⟨R0, hR0⟩ := sub_bridge hp hk s hc' hs' hreg hconst hC S X hX hgen hdef
      have hsound : ∀ R : SubRealization (p.toSub k s) C L,
          (SubResult.answer c' hc' hs' rr).Holds R := fun R => by
        have := rischSub_sound (fun _ => some c) (p.toSub k s) R; rwa [← hrc] at this
      cases rr with
      | integral ic hic => exact ⟨⟨R0, hR0⟩, fun R _ => hsound R⟩
      | notElementary =>
        have := hsound R0; simp only [SubResult.Holds] at this
        rw [hR0] at this; exact this
      | invalidTower w => simp [subInvalid] at hinv
      | unknown reason =>
        cases reason with
        | parametricLogDeriv qs hne =>
          intro hno
          have := rischSub_unknown_sound (fun _ => some c) (p.toSub k s) c' hc' hs' qs hne
            hrc.symm hno R0
          rwa [hR0] at this
        | _ => trivial
    · trivial
  | hyp p hp hk hn s r =>
    obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr e p hp hk hn s r hr
    have hsound : ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealization (p.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHyp_sound (fun _ => some c) (p.toHyp s) R; rwa [← hrc] at this
    rcases r with ⟨c', h, hb⟩ | ⟨c', h, hl⟩ | why
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, -⟩ := h
      obtain ⟨K, hK, R, hval, -⟩ := hyp_bridge hp hk hn s hcur hsrc hconst hC S X hX hgen hdef
      exact ⟨⟨K, hK, R, hval⟩, fun K hK R _ => hsound K hK R⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, -⟩ := h
      obtain ⟨K, hK, R, hval, htr⟩ := hyp_bridge hp hk hn s hcur hsrc hconst hC S X hX hgen hdef
      intro hE
      exact (hsound K hK R).2 (htr hE)
    · trivial

omit [IsAlgClosed C] [CharZero C] in
/-- A Liouville form in a `D`-stable intermediate field is one in `L`. -/
theorem lf_val (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K) {f : K}
    (h : letI : Differential K := restrictDifferential K hK
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → K) (_ : ∀ i, (c i)′ = 0) (u : ι → K) (v : K),
        f = ∑ i, c i * Differential.logDeriv (u i) + v′) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (_ : ∀ i, (c i)′ = 0) (u : ι → L) (v : L),
      (f : L) = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  let _ : Differential K := restrictDifferential K hK
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := h
  refine ⟨ι, inferInstance, fun i => (c i : L), fun i => congrArg Subtype.val (hc i), fun i => (u i : L),
    (v : L), ?_⟩
  rw [hf]
  simp only [IntermediateField.coe_add, IntermediateField.coe_sum, IntermediateField.coe_mul,
    Differential.logDeriv, IntermediateField.coe_div]
  rfl

/-- **K5′ (v2, the corollary).** Under K5's hypotheses, a routed `integral` (any route, or ADR
0008's own) gives an elementary integral of `e`'s value: v1's meaning. -/
theorem routeExpr_integral (pr : Producers) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr pr e).verdict = some true) :
    HasElementaryIntegral L (e.eval S X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hH := routeExpr_sound pr e hconst hC S X hX hgen hdef
  generalize hr : routeExpr pr e = r at h hH
  cases r with
  | direct r =>
    rcases r with ⟨c, o, ho, rr⟩ | _ | _
    · cases rr <;> simp [Routed.verdict] at h
      exact hH
    all_goals simp [Routed.verdict] at h
  | g0 p hp hk s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr_g0 pr e p hp hk s r hr
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · cases rr with
      | integral ic hic =>
        obtain ⟨⟨R0, hR0⟩, -⟩ := hH
        rw [← hR0]
        exact rischG0_hasElementaryIntegral (fun _ => some c) (p.toG0 s) R0 hrc.symm
      | _ => simp [Routed.verdict] at h
    · simp [Routed.verdict] at h
  | sub p k hp hk s r =>
    obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr_sub pr e p k hp hk s r hr
    rcases r with ⟨c', hc', hs', rr⟩ | why
    · cases rr with
      | integral ic hic =>
        obtain ⟨⟨R0, hR0⟩, -⟩ := hH
        rw [← hR0]
        exact rischSub_hasElementaryIntegral (fun _ => some c) (p.toSub k s) R0 hrc.symm
      | _ => simp [Routed.verdict] at h
    · simp [Routed.verdict] at h
  | hyp p hp hk hn s r =>
    obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr e p hp hk hn s r hr
    rcases r with ⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := hH
      let _ : Differential K := restrictDifferential K hK
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
      have hK' := rischHyp_hasElementaryIntegral (fun _ => some c) (p.toHyp s) R hrc.symm
      have hlf := lf_val K hK (liouville hK')
      rw [← hval]
      exact hasElementaryIntegral_of_liouville hlf
    · simp [Routed.verdict] at h
    · simp [Routed.verdict] at h

end K5

end Risch.Route
