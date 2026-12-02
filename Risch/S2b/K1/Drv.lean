import Risch.S2b.K1.Levels
import Risch.S2b.B1K
import Risch.QLog.Drv

/-!
# E1b-K-S1: the drivers over `K₀` ask only `K₀`-log-form questions (`drvsK_k0log`)

The port of K1's `drvs_qlog` (ADR 0007) to `drvsK`, for any oracle, through the generic cores of
`Risch.QLog.Drv` (`viaWeak_qsK`, `coreG_qsK`, `paramPrimX0_qsK`) and the `K₀` level lemmas of
`Risch.S2b.K1`. `DrvQK` and `drvsK_k0log` are the signed texts (E1b-K-D2, E1b-K-S1; 2026-12-02).
-/

set_option linter.unusedSectionVars false

namespace Risch.S2b.K1
open Polynomial Risch.Exp Risch.Run Risch.P11b Risch.QLog Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

section Drivers
variable {n : ℕ} (orc : ElemOracleFamK K₀)

set_option maxHeartbeats 2000000 in
/-- **`paramExpX0K` with a `K₀`-log coefficient**: its questions (K1-L4, L5 over `K₀`) and the
core's (the rounds' `b₀ + j·η₀`) are in `K₀`-log form, given the level below's `param`'s are. -/
theorem paramExpX0K_k0log (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc (.exp b0))) (below : BelowP T')
    (hb : ∀ b' M rhs a qs, (letI : Differential (LvlK K₀ n) := ⟨T'.D⟩;
      IsK₀LogForm (LvlK.cst n) b') → below b' M rhs = some (a, qs) → ∀ q ∈ qs, q.K0Log)
    (f : LvlK K₀ (n + 1))
    (hf : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) f)
    {M : ℕ} (g : Fin M → LvlK K₀ (n + 1)) (a : ParamRdeAns (Frac (LvlK K₀ n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0K orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, q.K0Log := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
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
  · obtain ⟨α, hα, -, rfl⟩ := sdStageK_questions orc T' b0 F hsd q hq
    exact (k0log_askAtK T' b0 α _ _ _).mpr (alphaSDK_k0log T' b0 hreg f g F hF hf α hα)
  · obtain ⟨α, hα, -, rfl⟩ := bdStageK_questions orc T' b0 _ hbd q hq
    exact (k0log_askAtK T' b0 α _ _ _).mpr (alphaDBK_k0log T' b0 hreg f g F hF hf nS α hα)
  · refine (k0log_liftK _ q₀).mpr ?_
    refine coreG_qsK (fun q : PLDQ T' => q.K0Log) (LvlK.cst n) Kind.exp (T'.D b0) below
      (IsK₀LogForm (LvlK.cst n)) hb _ _ _ r.1 r.2 hr ?_
      (fun c hc j => k0log_const_exp T' b0 hreg c hc j) q₀ hq₀
    obtain ⟨-, hQ⟩ := expBDK_ratio_k0log T' b0 f g F hF hf nS
    apply k0log_of_toRF_X
    letI : Differential (RatFunc (LvlK K₀ n)) :=
      ⟨monomialDerivation (algebraMap (LvlK K₀ n)[X] (RatFunc (LvlK K₀ n)) (C (T'.D b0) * X))⟩
    show IsK₀LogForm (ιR n) (Frac.toRFHom (ofP (expBDK T' b0 F nS).B / ofP (expBDK T' b0 F nS).A))
    rw [map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, ← pm_id_eqK,
      ← pm_id_eqK]
    exact hQ

end Drivers

/-- At a log level, P9b's remainder after `stripLK` is in `K₀`-log form in `K(t)`. -/
theorem k0log_strip_rem {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (α : LvlK K₀ (n + 1))
    (hα : letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩
      IsK₀LogForm (LvlK.cst (n + 1)) α)
    {z₁ : Frac (LvlK K₀ n)} {rp : Poly (LvlK K₀ n)}
    (hs : stripLK T' (CompPoly.CPolynomial.C (T'.D u / u)) α = some (some (z₁, rp))) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    @IsK₀LogForm K₀ _ (Frac (LvlK K₀ n)) _
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩ (LvlK.cst (n + 1)) (ofP rp) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  unfold stripLK at hs
  obtain ⟨hz, hrz⟩ := OracleSpec.stripG_some (CompPoly.CPolynomial.C (T'.D u / u))
    (α := ofLK α) hs
  letI dF : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩
  let ιF : K₀ →+* Frac (LvlK K₀ n) := LvlK.cst (n + 1)
  have hα' : IsK₀LogForm ιF (ofLK α) := hα
  show IsK₀LogForm ιF _
  rw [← hrz]; exact hα'.sub_logDeriv hz

section Gen
variable (ops0 : Risch.S2b.ExpOps K₀ K₀) (ops : ∀ n, Risch.S2b.ExpOps K₀ (LvlK K₀ n))
  (isLog : ∀ {n : ℕ}, TowerK K₀ n → Bool)
  (liLog : ∀ {n : ℕ} (T : TowerK K₀ n), LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
  (orc : ElemOracleFamK K₀)

/-- What `drvsK` cites is in `K₀`-log form (any readers, any oracle). -/
def DrvQKG {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsK ops0 ops isLog liLog orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ f w r qs, (drvsK ops0 ops isLog liLog orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)

set_option maxHeartbeats 4000000 in
/-- **The drivers on a regular tower over `K₀` cite only `K₀`-log questions** (by induction on the
tower; the port of `drvs_qlog`). -/
theorem drvsK_k0log_gen : ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T →
    DrvQKG ops0 ops isLog liLog orc T
  | 0, .base, _ => by
    refine ⟨fun f M g a qs _ h => ?_, fun f w r qs h => ?_, fun α r qs _ h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3K] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu), hreg => by
    obtain ⟨ih1, ih2, ih3⟩ := drvsK_k0log_gen T' hreg.of_snoc
    letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hη : IsK₀LogForm (LvlK.cst _) (T'.D u / u) := by
      have h1 := IsK₀LogForm.logDeriv (ι := LvlK.cst _) (1 : K₀) hu
      rw [map_one, one_mul] at h1
      exact h1
    have hparam : ∀ f M g a qs,
        (letI : Differential (LvlK K₀ (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩;
          IsK₀LogForm (LvlK.cst (_ + 1)) f) →
        (drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param f M g = some (a, qs) →
          ∀ q ∈ qs, q.K0Log := by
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
      refine (k0log_liftK _ q₀).mpr ?_
      refine viaWeak_qsK (fun q : PLDQ T' => q.K0Log) (LvlK.cst _) _ _ _
        (fun f' m g' a' qs' hf' h'' => ?_) (ofLK f) hf _ ra rq hr q₀ hq₀
      exact paramPrimX0_qsK (fun q : PLDQ T' => q.K0Log) (LvlK.cst _) (hιK T') (T'.D u / u) hη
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
        rw [if_pos hL] at h'
        cases h'; simp
      · have h' : liFromParamK ToRat.toRat?
            ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
              some (r, qs) := by
          have h'' : (if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
              else liFromParamK ToRat.toRat?
                ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
                some (r, qs) := h
          rwa [if_neg hL] at h''
        rcases liFromParamK_qs _ _ r qs h' with rfl | ⟨a, ha⟩
        · simp
        · refine hparam 0 2 _ a qs ?_ ha
          letI : Differential (LvlK K₀ (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩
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
            refine (k0log_liftK _ q₀).mpr (ih3 _ _ _ ?_ hb q₀ hq₀)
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
  | _, .snoc T' (.exp b0), hreg => by
    have ih1 := (drvsK_k0log_gen T' hreg.of_snoc).1
    letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
    refine ⟨fun f M g a qs hf h => ?_, fun f w r qs h => ?_, fun α r qs hα h => ?_⟩
    · have h' : paramExpXK orc (ops _) T' b0 (drvsK ops0 ops isLog liLog orc T').param f g =
          some (a, qs) := h
      unfold paramExpXK at h'
      intro q hq
      refine viaWeak_qsK (fun q => PLDQ.K0Log q) (LvlK.cst _) _ _ _
        (fun f' m g' a' qs' hf' h'' => ?_) _ hf _ a qs h' q hq
      exact paramExpX0K_k0log orc T' b0 hreg _ ih1 _ hf' _ a' qs' h''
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
          refine (k0log_liftK _ q₀).mpr ?_
          exact coreG_qsK (fun q : PLDQ T' => q.K0Log) (LvlK.cst _) Kind.exp (T'.D b0) _
            (IsK₀LogForm (LvlK.cst _)) ih1 _ _ _ a' qs' hx (liReduceExp_ratioK T' b0 _)
            (fun c hc j => k0log_const_exp T' b0 hreg c hc j) q₀ hq₀
    · intro q hq
      obtain ⟨α₀, hα₀, -, rfl⟩ := logDeriv3K_exp_questions orc T' b0 α r qs h q hq
      exact (k0log_askAtK T' b0 α₀ _ _ _).mpr (ldAlpha0K_k0log T' b0 hreg α hα α₀ hα₀)

end Gen

end Risch.S2b.K1

namespace Risch.S2b.E1b
open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b Risch.QLog
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section K1K
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **E1b-K-D2.** The drivers at `T` ask only `K₀`-log-form questions (for any oracle): the
parametric RDE when `f` is in the form, LimitedIntegrate, and P9b when `α` is in the form. -/
def DrvQK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsOrcK orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ f w r qs, (drvsOrcK orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)

/-- **E1b-K-S1** (K1-S over `K₀`; the port of `drvs_qlog`). -/
theorem drvsK_k0log (orc : ElemOracleFamK K₀) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → DrvQK orc T :=
  fun T hreg => Risch.S2b.K1.drvsK_k0log_gen _ _ _ _ orc T hreg

end K1K

end Risch.S2b.E1b
