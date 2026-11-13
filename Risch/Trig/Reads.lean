import Risch.Trig.Lift
import Risch.Trig.Descent

/-!
# Trig descent: the routed `integral` meaning in any model without `hgen` (ADR 0022, stage S3)

`routeExpr2_trueReads`: in any differential field `M` with an `ExpLog` structure where `e_t` is
defined at `t′ = 1` (constants `C`; **no `hgen`**), an `integral` answer of `routeExpr2` on `e_t`
holds in the reading `trueReads` (T7), and `e_t`'s value has an elementary integral over `M`.
- **The ∃ part:** the values field `F ⊆ M` is a full model (`valField_model`), so ADR 0017's N5
  gives a realization there: in `F` itself for ADR 0014's base `g0`/`sub` (whose N5 reads
  realizations of the whole field), and in a `D`-stable `K ⊆ F`, carried to `K.map F.val ⊆ M`
  (`Risch/Trig/Lift.lean`), for the others.
- **The ∀ part:** the entry points' own per-realization soundness (G3, J3s, F3, K1, G-HypB, M4,
  Q4), as in ADR 0017's N5; no `hgen` is used.
- **The elementary integral:** the entry point's K-level corollary in the realization's subfield,
  Liouville's form (H4), `lf_val` to `M`, H8 (as ADR 0017's N5′).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
  Risch.Route
open scoped Differential

universe u

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

omit [IsAlgClosed C] in
/-- An elementary integral in a `D`-stable `K ⊆ M` (same constants) is one in `M`, through
Liouville's form. -/
theorem hasElementaryIntegral_up {M : Type u} [Field M] [Differential M] [Algebra C M]
    (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K) (f : K)
    (hf : letI := restrictDifferential K hK; HasElementaryIntegral K f) :
    HasElementaryIntegral M (f : M) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap C M).injective
  let _ := restrictDifferential K hK
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  exact hasElementaryIntegral_of_liouville (lf_val K hK (liouville hf))

/-- **The routed `integral` meaning in a model without `hgen`.** -/
theorem routeExpr2_trueReads (pr : Producers) (pr2 : Producers2) (et : Expr)
    {M : Type u} [Field M] [Differential M] [Algebra C M]
    (hconst : ∀ c : C, (algebraMap C M c)′ = 0)
    (hC : ∀ y : M, y′ = 0 → y ∈ (algebraMap C M).range) (S' : ExpLog M) (t' : M)
    (ht : t'′ = 1) (hdef : et.Defined S' t') (h : (routeExpr2 pr pr2 et).verdict = some true) :
    trueReads C S' t' (routeExpr2 pr pr2 et) ∧ HasElementaryIntegral M (et.eval S' t') := by
  set F := valField C S' t' et
  have hF := valField_stable hconst S' t' ht et hdef
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_model hconst hC S' t' ht et hdef
  let _ : Differential F := restrictDifferential F hF
  have HF := routeExpr2_sound (C := C) pr pr2 et hcF hCF _ _ hXF hgenF hdefF
  generalize hr : routeExpr2 pr pr2 et = r at h HF ⊢
  cases r with
  | base r =>
    have hr0 := routeExpr2_base_eq pr pr2 et r hr
    cases r with
    | direct r₀ =>
      rcases r₀ with ⟨c, o, ho, rr⟩ | _ | _
      · cases rr with
        | integral ic hic =>
          have hM : HasElementaryIntegral M (et.eval S' t') := by
            rw [← hevF]; exact hasElementaryIntegral_up F hF _ HF
          exact ⟨hM, hM⟩
        | _ => simp [Routed2.verdict, Routed.verdict] at h
      all_goals simp [Routed2.verdict, Routed.verdict] at h
    | g0 p hp hk s r₀ =>
      obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr_g0 pr et p hp hk s r₀ hr0.symm
      have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
          letI : Differential K := restrictDifferential K hK
          ∀ R : OrigRealization (p.toG0 s) C K, r₀.Holds R := by
        intro K hK
        let _ : Differential K := restrictDifferential K hK
        intro R
        have := rischG0_sound (fun _ => some c) (p.toG0 s) R; rwa [← hrc] at this
      rcases r₀ with ⟨c', hc', hs', rr⟩ | why
      · cases rr with
        | integral ic hic =>
          obtain ⟨⟨R0, hR0⟩, -⟩ := HF
          refine ⟨⟨⟨F, hF, R0, by rw [hR0]; exact hevF⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
          rw [← hevF, ← hR0]
          exact hasElementaryIntegral_up F hF _
            (rischG0_hasElementaryIntegral (fun _ => some c) (p.toG0 s) R0 hrc.symm)
        | _ => simp [Routed2.verdict, Routed.verdict] at h
      · simp [Routed2.verdict, Routed.verdict] at h
    | sub p k hp hk s r₀ =>
      obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr_sub pr et p k hp hk s r₀ hr0.symm
      have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
          letI : Differential K := restrictDifferential K hK
          ∀ R : SubRealization (p.toSub k s) C K, r₀.Holds R := by
        intro K hK
        let _ : Differential K := restrictDifferential K hK
        intro R
        have := rischSub_sound (fun _ => some c) (p.toSub k s) R; rwa [← hrc] at this
      rcases r₀ with ⟨c', hc', hs', rr⟩ | why
      · cases rr with
        | integral ic hic =>
          obtain ⟨⟨R0, hR0⟩, -⟩ := HF
          refine ⟨⟨⟨F, hF, R0, by rw [hR0]; exact hevF⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
          rw [← hevF, ← hR0]
          exact hasElementaryIntegral_up F hF _
            (rischSub_hasElementaryIntegral (fun _ => some c) (p.toSub k s) R0 hrc.symm)
        | _ => simp [Routed2.verdict, Routed.verdict] at h
      · simp [Routed2.verdict, Routed.verdict] at h
    | hyp p hp hk hn s r₀ =>
      obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr et p hp hk hn s r₀ hr0.symm
      have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
          letI : Differential K := restrictDifferential K hK
          ∀ R : HypRealization (p.toHyp s) C K, r₀.Holds R := by
        intro K hK
        let _ : Differential K := restrictDifferential K hK
        intro R
        have := rischHyp_sound (fun _ => some c) (p.toHyp s) R; rwa [← hrc] at this
      rcases r₀ with ⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why
      · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
        let _ : Differential K := restrictDifferential K hK
        have hK' := liftField_stable F hF K hK
        let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
        let R' := hypTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
        have hval' : ((R'.srcVal : K.map F.val) : M) = et.eval S' t' := by
          rw [hypTransport_srcVal]
          change ((R.srcVal : F) : M) = _
          rw [hval]; exact hevF
        refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
        rw [← hval']
        exact hasElementaryIntegral_up _ hK' _
          (rischHyp_hasElementaryIntegral (fun _ => some c) (p.toHyp s) R' hrc.symm)
      · simp [Routed2.verdict, Routed.verdict] at h
      · simp [Routed2.verdict, Routed.verdict] at h
  | g0k p hp hk o r =>
    obtain ⟨-, -, hrc, -⟩ := routeExpr2_g0k pr pr2 et p hp hk o r hr
    have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : OrigRealizationK (p.toG0K o.s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischG0K_sound (fun _ => some o.w) (p.toG0K o.s) R
      rwa [← hrc] at this
    rcases r with ⟨w, hc, hs, ic, hi⟩ | why
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
      let _ : Differential K := restrictDifferential K hK
      have hK' := liftField_stable F hF K hK
      let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
      let R' := g0kTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
      have hval' : ((R'.srcVal (p.toG0K o.s).src.f : K.map F.val) : M) = et.eval S' t' := by
        rw [g0kTransport_srcVal]
        change ((R.srcVal _ : F) : M) = _
        rw [hval]; exact hevF
      refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
      rw [← hval']
      have : CharZero (K.map F.val) :=
        charZero_of_injective_algebraMap (algebraMap C (K.map F.val)).injective
      exact hasElementaryIntegral_up _ hK' _
        (rischG0K_hasElementaryIntegral (fun _ => some o.w) (p.toG0K o.s) R' hrc.symm)
    · simp [Routed2.verdict] at h
  | hypB p hp hk hn s r =>
    obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 et p hp hk hn s r hr
    have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealization (p.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHypB_sound (fun _ => ca) (fun _ => some cl) (p.toHyp s) R
      rwa [← hrc] at this
    rcases r with (⟨c', hh, hb⟩ | ⟨c', hh, hl⟩ | why) | ⟨c', hh⟩ | ⟨c', c₂, hh, hl⟩ | ⟨w, wl⟩
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
      let _ : Differential K := restrictDifferential K hK
      have hK' := liftField_stable F hF K hK
      let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
      let R' := hypTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
      have hval' : ((R'.srcVal : K.map F.val) : M) = et.eval S' t' := by
        rw [hypTransport_srcVal]
        change ((R.srcVal : F) : M) = _
        rw [hval]; exact hevF
      refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
      rw [← hval']
      exact hasElementaryIntegral_up _ hK' _
        (rischHyp_hasElementaryIntegral (fun _ => ca) (p.toHyp s) R'
          (rischHypB_eq_stage2a _ _ _ _ hrc.symm))
    · simp [Routed2.verdict] at h
    · simp [Routed2.verdict] at h
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
      let _ : Differential K := restrictDifferential K hK
      have hK' := liftField_stable F hF K hK
      let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
      let R' := hypTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
      have hval' : ((R'.srcVal : K.map F.val) : M) = et.eval S' t' := by
        rw [hypTransport_srcVal]
        change ((R.srcVal : F) : M) = _
        rw [hval]; exact hevF
      refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
      rw [← hval']
      exact hasElementaryIntegral_up _ hK' _
        (rischHypB_integralLog_elementary (fun _ => ca) (fun _ => some cl) (p.toHyp s) R'
          hrc.symm)
    · simp [Routed2.verdict] at h
    · simp [Routed2.verdict] at h
  | hypK p hp hk hn s o r =>
    obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 et p hp hk hn s o r hr
    have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : HypRealizationK (QF o.d) (p.toHyp s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischHypK_sound (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) R
      rwa [← hrc] at this
    rcases r with rb | ⟨c, hh⟩ | ⟨w, wl, wk⟩
    · simp [Routed2.verdict] at h
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
      let _ : Differential K := restrictDifferential K hK
      have hK' := liftField_stable F hF K hK
      let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
      let R' := hypKTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
      have hval' : ((R'.srcVal : K.map F.val) : M) = et.eval S' t' := by
        rw [hypKTransport_srcVal]
        change ((R.srcVal : F) : M) = _
        rw [hval]; exact hevF
      refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
      rw [← hval']
      exact hasElementaryIntegral_up _ hK' _ (checkLogK_sound hh R')
    · simp [Routed2.verdict] at h
  | sq p hp s r =>
    obtain ⟨-, -, ⟨c, -, hrc⟩, -⟩ := routeExpr2_sq pr pr2 et p hp s r hr
    have hsound : ∀ (K : IntermediateField C M) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∀ R : SqRealization (p.toSq s) C K, r.Holds R := by
      intro K hK
      let _ : Differential K := restrictDifferential K hK
      intro R
      have := rischSq_sound (fun _ => some c) (p.toSq s) R
      rwa [← hrc] at this
    rcases r with ⟨c', hc⟩ | ⟨c', r', hc⟩ | why
    · obtain ⟨⟨K, hK, R, hval⟩, -⟩ := HF
      let _ : Differential K := restrictDifferential K hK
      have hK' := liftField_stable F hF K hK
      let _ : Differential (K.map F.val) := restrictDifferential (K.map F.val) hK'
      let R' := sqTransport (IntermediateField.equivMap K F.val) (liftEquiv_deriv F hF K hK) R
      have hval' : ((R'.srcVal : K.map F.val) : M) = et.eval S' t' := by
        rw [sqTransport_srcVal]
        change ((R.srcVal : F) : M) = _
        rw [hval]; exact hevF
      refine ⟨⟨⟨K.map F.val, hK', R', hval'⟩, fun K hK R _ => hsound K hK R⟩, ?_⟩
      rw [← hval']
      exact hasElementaryIntegral_up _ hK' _
        (rischSq_hasElementaryIntegral (fun _ => some c) (p.toSq s) R' hrc.symm)
    · simp [Routed2.verdict] at h
    · simp [Routed2.verdict] at h

end Risch.Trig
