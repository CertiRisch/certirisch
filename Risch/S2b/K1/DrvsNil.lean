import Risch.S2b.K1.Drv

/-!
# E1b-T2: the drivers over `K₀` cite nothing when the oracle decides below (`drvsK_nil_gen`)

If the oracle never answers `undecided` on a `K₀`-log-form question `(T', T'.D b, α)` at a regular
`T'` of level `< j`, the drivers on a regular tower of level `≤ j` cite no question: the parametric
RDE on a `K₀`-log-form coefficient, LimitedIntegrate, and P9b on a `K₀`-log-form `α`. The proof is
`drvsK_k0log_gen`'s with the predicate `False`: each question is created at an exp level by an
`undecided` answer on a `K₀`-log-form `α` (`sdStageK_questions`, `bdStageK_questions`,
`logDeriv3K_exp_questions` with `alphaSDK_k0log`, `alphaDBK_k0log`, `ldAlpha0K_k0log`), which the
hypothesis excludes; the generic cores (`viaWeak_qsK`, `coreG_qsK`, `paramPrimX0_qsK`) pass `False`
up from the level below.
-/

set_option linter.unusedSectionVars false

namespace Risch.S2b.K1
open Polynomial Risch.Exp Risch.Run Risch.P11b Risch.QLog Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

/-- `orc` decides every `K₀`-log-form question at the regular towers of level `< j` (the body of
`E1b.DecidesBelowK`). -/
def DecBelow (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=
  ∀ i < j, ∀ (T' : TowerK K₀ i), IsRegularTowerK T' → ∀ b α : LvlK K₀ i,
    (letI : Differential (LvlK K₀ i) := ⟨T'.D⟩; IsK₀LogForm (LvlK.cst i) α) →
    orc T' (T'.D b) α ≠ .undecided

theorem nil_of_forall_false {α : Type*} {l : List α} (h : ∀ q ∈ l, False) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun q hq => h q hq

section Drivers
variable {n : ℕ} (orc : ElemOracleFamK K₀)

set_option maxHeartbeats 2000000 in
/-- **`paramExpX0K` with a `K₀`-log coefficient cites nothing** when the oracle decides at `T'`'s
level and the level below's `param` cites nothing on `K₀`-log coefficients. -/
theorem paramExpX0K_nil {j : ℕ} (hdec : DecBelow orc j) (hn : n < j) (T' : TowerK K₀ n)
    (b0 : LvlK K₀ n) (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : ∀ b' M rhs a qs, (letI : Differential (LvlK K₀ n) := ⟨T'.D⟩;
      IsK₀LogForm (LvlK.cst n) b') → below b' M rhs = some (a, qs) → ∀ q ∈ qs, False)
    (f : LvlK K₀ (n + 1))
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f)
    {M : ℕ} (g : Fin M → LvlK K₀ (n + 1)) (a : ParamRdeAns (Frac (LvlK K₀ n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0K orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, False := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hreg' := hreg.of_snoc
  unfold paramExpX0K at h
  split at h
  · cases h
  rename_i F hF
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  intro q hq
  simp only [List.mem_append, List.mem_map] at hq
  rcases hq with (hq | hq) | ⟨q₀, hq₀, rfl⟩
  · obtain ⟨α, hα, hu, -⟩ := sdStageK_questions orc T' b0 F hsd q hq
    exact hdec n hn T' hreg' b0 α (alphaSDK_k0log T' b0 hreg f g F hF hf α hα) hu
  · obtain ⟨α, hα, hu, -⟩ := bdStageK_questions orc T' b0 _ hbd q hq
    exact hdec n hn T' hreg' b0 α (alphaDBK_k0log T' b0 hreg f g F hF hf nS α hα) hu
  · refine coreG_qsK (fun _ : PLDQ T' => False) (LvlK.cst n) Kind.exp (T'.D b0) below
      (IsK₀LogForm (LvlK.cst n)) hb _ _ _ r.1 r.2 hr ?_
      (fun c hc j => k0log_const_exp T' b0 hreg c hc j) q₀ hq₀
    obtain ⟨-, hQ⟩ := expBDK_ratio_k0log T' b0 f g F hF hf nS
    apply k0log_of_toRF_X
    let _ : Differential (RatFunc (LvlK K₀ n)) :=
      ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C (T'.D b0) * X))⟩
    show IsK₀LogForm (ιR n) (Frac.toRFHom (ofP (expBDK T' b0 F nS).B / ofP (expBDK T' b0 F nS).A))
    rw [map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, ← pm_id_eqK,
      ← pm_id_eqK]
    exact hQ

end Drivers

section Gen
variable (ops0 : Risch.S2b.ExpOps K₀ K₀) (ops : ∀ n, Risch.S2b.ExpOps K₀ (LvlK K₀ n))
  (isLog : ∀ {n : ℕ}, TowerK K₀ n → Bool)
  (liLog : ∀ {n : ℕ}, TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
  (orc : ElemOracleFamK K₀)

/-- What `drvsK` cites at `T` is nothing (on `K₀`-log-form coefficients for the parametric RDE and
P9b). -/
def DrvNilG {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsK ops0 ops isLog liLog orc T).param f M g = some (a, qs) → ∀ q ∈ qs, False) ∧
  (∀ f w r qs, (drvsK ops0 ops isLog liLog orc T).li f w = some (r, qs) → ∀ q ∈ qs, False) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, False)

set_option maxHeartbeats 4000000 in
/-- **The drivers on a regular tower of level `≤ j` cite nothing** when the oracle decides every
`K₀`-log-form question below `j` (by induction on the tower; `drvsK_k0log_gen` with `False`). -/
theorem drvsK_nil_gen {j : ℕ} (hdec : DecBelow orc j) : ∀ {n : ℕ} (T : TowerK K₀ n), n ≤ j →
    IsRegularTowerK T → DrvNilG ops0 ops isLog liLog orc T
  | 0, .base, _, _ => by
    refine ⟨fun f M g a qs _ h => ?_, fun f w r qs h => ?_, fun α r qs _ h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3K] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu), hn, hreg => by
    obtain ⟨ih1, ih2, ih3⟩ := drvsK_nil_gen hdec T' (by omega) hreg.of_snoc
    let _ : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hη : IsK₀LogForm (LvlK.cst _) (T'.D u / u) := by
      have h1 := IsK₀LogForm.logDeriv (ι := LvlK.cst _) (1 : K₀) hu
      rw [map_one, one_mul] at h1
      exact h1
    have hparam : ∀ f M g a qs,
        (letI : Differential (LvlK K₀ (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩;
          IsK₀LogForm (LvlK.cst (_ + 1)) f) →
        (drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param f M g = some (a, qs) →
          ∀ q ∈ qs, False := by
      intro f M g a qs hf h
      have h' : (paramPrimXK (ops _) (T'.D u / u) (drvsK ops0 ops isLog liLog orc T').li
          (logDeriv3K orc T') (drvsK ops0 ops isLog liLog orc T').param (ofLK f)
          (fun i => ofLK (g i))).map (fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu)))) =
            some (a, qs) := h
      obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
      have hqs : qs = rq.map (PLDQ.liftK (.log u hu)) := (congrArg Prod.snd hfr).symm
      subst hqs
      unfold paramPrimXK at hr
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      refine viaWeak_qsK (fun _ : PLDQ T' => False) (LvlK.cst _) _ _ _
        (fun f' m g' a' qs' hf' h'' => ?_) (ofLK f) hf _ ra rq hr q₀ hq₀
      exact paramPrimX0_qsK (fun _ : PLDQ T' => False) (LvlK.cst _) (hιK T') (T'.D u / u) hη
        (fun a ha => hreg a ha) (fun c hc => k0log_log_descent T' u hu hreg c hc)
        _ (fun α β r qs h q hq => ih2 α β r qs h q hq)
        _ (fun α r qs hα h q hq => ih3 α r qs hα h q hq)
        _ (fun b' M rhs a qs hb' h q hq => ih1 b' M rhs a qs hb' h q hq) f' hf' g' a' qs' h''
    refine ⟨hparam, fun f w r qs h => ?_, fun α r qs hα h => ?_⟩
    · by_cases hL : isLog T' = true
      · have h' : (if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
            else liFromParamK ToRat.toRat?
              ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
              some (r, qs) := h
        simp only [hL, ↓reduceIte] at h'
        cases h'; simp
      · have h' : liFromParamK ToRat.toRat?
            ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
              some (r, qs) := by
          have h'' : (if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
              else liFromParamK ToRat.toRat?
                ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
                some (r, qs) := h
          have hL' : isLog T' = false := Bool.eq_false_iff.mpr hL
          simpa only [hL', Bool.false_eq_true, ↓reduceIte] using h''
        rcases liFromParamK_qs _ _ r qs h' with rfl | ⟨a, ha⟩
        · simp
        · refine hparam 0 2 _ a qs ?_ ha
          let _ : Differential (LvlK K₀ (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩
          simpa using IsK₀LogForm.deriv (ι := LvlK.cst (_ + 1)) (0 : LvlK K₀ (_ + 1))
    · simp only [logDeriv3K] at h
      split at h
      · rename_i z₁ rp hs
        split_ifs at h with hd
        · cases h; simp
        · split at h
          · split_ifs at h; cases h; simp
          · rename_i qs' hb
            cases h
            intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            refine ih3 _ _ _ ?_ hb q₀ hq₀
            have hq := k0log_strip_rem T' u hu α hα hs
            have hrC : rp = CompPoly.CPolynomial.C (rp.coeff 0) := by
              apply CompPoly.CPolynomial.toPoly_injective
              have h0 : (CompPoly.CPolynomial.toPoly rp).natDegree = 0 := by
                rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact not_not.mp hd
              rw [CompPoly.CPolynomial.C_toPoly, Polynomial.eq_C_of_natDegree_eq_zero h0,
                CompPoly.CPolynomial.coeff_toPoly]
            rw [hrC, OracleSpec.ofP_C'] at hq
            exact k0log_log_descent T' u hu hreg _ hq
          · cases h
      · cases h; simp
      · cases h
  | _, .snoc T' (.exp b0), hn, hreg => by
    rename_i n
    have hlt : n < j := by omega
    have hreg' := hreg.of_snoc
    have ih1 := (drvsK_nil_gen hdec T' (by omega) hreg').1
    let _ : Differential (LvlK K₀ _) := ⟨T'.D⟩
    refine ⟨fun f M g a qs hf h => ?_, fun f w r qs h => ?_, fun α r qs hα h => ?_⟩
    · have h' : paramExpXK orc (ops _) T' b0 (drvsK ops0 ops isLog liLog orc T').param f g =
          some (a, qs) := h
      unfold paramExpXK at h'
      intro q hq
      refine viaWeak_qsK (fun _ => False) (LvlK.cst _) _ _ _
        (fun f' m g' a' qs' hf' h'' => ?_) _ hf _ a qs h' q hq
      exact paramExpX0K_nil orc hdec hlt T' b0 hreg _ ih1 _ hf' _ a' qs' h''
    · have h' := h
      simp only [drvsK] at h'
      rcases liFromParamK_qs _ _ r qs h' with rfl | ⟨a, ha⟩
      · simp
      · intro q hq
        rcases hx : paramExpLI (T'.D b0) (drvsK ops0 ops isLog liLog orc T').param (m := 2)
            ![ofLK f, -ofLK w] with _ | ⟨a', qs'⟩
        · rw [hx] at ha; cases ha
        · rw [hx] at ha
          have hqs : qs = qs'.map (PLDQ.liftK (.exp b0)) :=
            (congrArg Prod.snd (Option.some.inj ha)).symm
          subst hqs
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact coreG_qsK (fun _ : PLDQ T' => False) (LvlK.cst _) Kind.exp (T'.D b0) _
            (IsK₀LogForm (LvlK.cst _)) ih1 _ _ _ a' qs' hx (liReduceExp_ratioK T' b0 _)
            (fun c hc j => k0log_const_exp T' b0 hreg c hc j) q₀ hq₀
    · intro q hq
      obtain ⟨α₀, hα₀, hu, -⟩ := logDeriv3K_exp_questions orc T' b0 α r qs h q hq
      exact hdec n hlt T' hreg' b0 α₀ (ldAlpha0K_k0log T' b0 hreg α hα α₀ hα₀) hu

end Gen

end Risch.S2b.K1
