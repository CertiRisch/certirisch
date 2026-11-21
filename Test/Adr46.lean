import Risch.Analytic.Algebraic

/-! # ADR 0046 (stage A7): tests

The tests of ADR 0046's draft (signed off as v1), with the review's Lows folded in at A7-b:
the widened D-NZ (`nzB`, `nzK`; `checkLog_czero_term`, L-1), the `nzK` twin (L-2), the
distinct-conjugate controls (`pair2_silent_at_two`, `pair2_met_at_one`, L-3). -/

noncomputable section

namespace Risch.Analytic.TestsA7

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I Risch.Analytic.Alg
open scoped Differential
open Filter Topology

local notation "xx" => Lvl.x 0

/-! ## Item 2: degenerate settings -/

/-- **D-NZ** keeps exactly the contributing terms (`c ≠ 0`, `a ≠ 0`, `b ≠ 0`; review L-1). -/
example : (nzB [⟨1, 0, 0⟩, ⟨2, xx, 1⟩, ⟨3, 0, 1⟩, ⟨4, 1, 0⟩, ⟨0, xx - 1, 1⟩]).length = 1 := by
  decide

/-- **D-NZ over `k`** (the `nzK` twin, review L-2), at `k = ℚ`. -/
example : (nzK (k := ℚ) [⟨1, 0, 0⟩, ⟨2, LvlK.x 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 1, 0⟩,
    ⟨0, LvlK.x 0 - 1, 1⟩]).length = 1 := by
  decide

/-- A zero term contributes `logOdd = 0` … -/
theorem logOdd_zero (P : Lvl 0) (c : ℚ) : logOdd P ⟨c, 0, 0⟩ = 0 := by simp [logOdd]

/-- … so **a certificate with an extra zero term passes `checkLog` whenever the honest one does**
(the degenerate witness that D-NZ handles: without it, `PairBranches` would ask for `log 0`). -/
theorem checkLog_zero_term (inp : HypInput) (c : HypLogCert) (q : ℚ) :
    checkLog inp { c with logs := c.logs ++ [⟨q, 0, 0⟩] } = checkLog inp c := by
  simp [checkLog, logOdd_zero]

/-- **A zero-coefficient term passes `checkLog`** for any `a`, `b` (review L-1's probe, a permanent
test, rule 9b): D-NZ drops it. -/
theorem checkLog_czero_term (inp : HypInput) (c : HypLogCert) (a b : Lvl 0) :
    checkLog inp { c with logs := c.logs ++ [⟨0, a, b⟩] } = checkLog inp c := by
  simp [checkLog]

-- `∫A` for `A = 0`: the empty certificate.
#guard (baseInt 0).logs.isEmpty && (baseInt 0).roots.isEmpty && decide ((baseInt 0).v = 0)
-- `∫A` for `A = x` (amendment A's `e1`): `v = x²/2`, no log, no root sum.
#guard decide ((baseInt xx).v = xx ^ 2 / 2) && (baseInt xx).logs.isEmpty &&
  (baseInt xx).roots.isEmpty
-- `∫A` for `A = 1/x`: one log term, so the even part's branch layer is not always empty.
#guard (baseInt xx⁻¹).logs.length == 1 && (baseInt xx⁻¹).roots.isEmpty

/-- An empty pair layer is met by every choice (`logs = []`, e.g. stage 2a's answer through HypB). -/
example (z₀ : ℂ) (u v lp lm : Unit → M z₀) : PairBranches z₀ ([] : List Unit) u v lp lm := by
  simp [PairBranches]

/-- `h + b = 0`: the Hyp antiderivative is the even part's. -/
example (z₀ : ℂ) (inp : HypInput) (φ : Lvl 0 →+* M z₀) (Y : M z₀)
    (base : TowerIntegralCert Tower.base inp.A) (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) :
    antiHyp z₀ φ Y (⟨base, 0⟩ : HypFull inp) ℓ ρ = antiGerm z₀ φ base ℓ ρ := by
  simp [antiHyp]

/-- Only zero log terms: the HypB antiderivative is `∫A + w·Y`. -/
example (z₀ : ℂ) (inp : HypInput) (φ : Lvl 0 →+* M z₀) (Y : M z₀)
    (base : TowerIntegralCert Tower.base inp.A) (w : Lvl 0) (ℓ : Lvl 0 → M z₀)
    (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀) :
    antiHypB z₀ φ Y (⟨base, w, [⟨5, 0, 0⟩]⟩ : HypBFull inp) ℓ ρ lp lm =
      antiGerm z₀ φ base ℓ ρ + φ w * Y := by
  simp [antiHypB, nzB]

/-! ## Items 3 and 12: the pair layer is silent at a zero of an argument and met nearby -/

/-- `X` has no local logarithm at `0` (A5a's control, repeated). -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

/-- **Control (silent).** A pair whose argument is `z` (a zero at `0`) has no branches at `0`. -/
theorem pair_silent_at_zero (lp lm : Unit → M 0) :
    ¬ PairBranches 0 [()] (fun _ => X 0) (fun _ => X 0) lp lm := fun h => by
  obtain ⟨hA, hE, -, -⟩ := h () (List.mem_singleton_self _)
  exact no_log_X_at_zero ⟨_, hA, hE⟩

/-- **Control (met).** The same pair at `1`: the principal logarithm is a branch of both. -/
theorem pair_met_at_one : ∃ lp lm : Unit → M ((1 : ℝ) : ℂ),
    PairBranches ((1 : ℝ) : ℂ) [()] (fun _ => X ((1 : ℝ) : ℂ)) (fun _ => X ((1 : ℝ) : ℂ)) lp lm := by
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) := analyticAt_clog (by simp)
  have hE : expAn ((1 : ℝ) : ℂ) (mk _ Complex.log hlog.meromorphicAt) = X ((1 : ℝ) : ℂ) := by
    rw [expAn_mk hlog, X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simp)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Complex.exp_log hz]
  exact ⟨fun _ => _, fun _ => _, fun _ _ => ⟨⟨_, hlog, rfl⟩, hE, ⟨_, hlog, rfl⟩, hE⟩⟩

/-- **`pairSum_deriv` on the met pair:** with `u⁺ = u⁻ = X` at `1`, the contribution
`1·(λ⁺ − λ⁻)` has derivative `logDeriv X − logDeriv X = 0`. -/
example : ∃ lp lm : Unit → M ((1 : ℝ) : ℂ),
    PairBranches ((1 : ℝ) : ℂ) [()] (fun _ => X ((1 : ℝ) : ℂ)) (fun _ => X ((1 : ℝ) : ℂ)) lp lm ∧
    (([()].map fun l => (1 : M ((1 : ℝ) : ℂ)) * (lp l - lm l)).sum)′ = 0 := by
  obtain ⟨lp, lm, h⟩ := pair_met_at_one
  refine ⟨lp, lm, h, ?_⟩
  rw [pairSum_deriv _ [()] (fun _ => 1) _ _ lp lm (fun _ _ => by
    rw [← map_one (algebraMap ℂ (M ((1 : ℝ) : ℂ)))]; exact const_deriv _ _) h]
  simp

/-! ## Item 10: the reads' existence halves (a realization exists wherever `KHyps` holds) -/

/-- **G0.** -/
theorem g0Reads_realization {e : Expr} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : G0GermReads e inp ic z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (OrigRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

/-- **Hyp.** -/
theorem hypReads_realization {z₀ : ℂ} {e : Expr} {inp : HypInput} {f : HypFull inp}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : HypGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

/-- **HypB.** -/
theorem hypBReads_realization {z₀ : ℂ} {e : Expr} {inp : HypInput} {f : HypBFull inp}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : HypBGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

/-- **HypK.** -/
theorem hypKReads_realization {z₀ : ℂ} {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : Expr} {inp : HypInput} {f : HypKFull k inp} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : HypKGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealizationK k inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

end Risch.Analytic.TestsA7

namespace Risch.Analytic.TestsA7L3
open Risch Risch.Analytic Risch.Analytic.Alg
open scoped Differential
open Filter Topology

/-- `2 − z` as a germ. -/
theorem two_sub_X (z₀ : ℂ) : algebraMap ℂ (M z₀) 2 - X z₀ =
    mk z₀ (fun z => 2 - z) ((MeromorphicAt.const 2 z₀).sub (MeromorphicAt.id z₀)) := rfl

/-- **Control (silent, distinct conjugates; review L-3).** With `u = X`, `v = 2 − X`, the pair is
silent at `2`: `v` vanishes there (`u` does not). -/
theorem pair2_silent_at_two (lp lm : Unit → M (2 : ℂ)) :
    ¬ PairBranches 2 [()] (fun _ => X 2) (fun _ => algebraMap ℂ (M (2 : ℂ)) 2 - X 2) lp lm :=
  fun h => by
  obtain ⟨-, -, hA, hE⟩ := h () (List.mem_singleton_self _)
  have := (branch_exists_iff 2 _).1 ⟨_, hA, hE⟩
  obtain ⟨g, hg, h0, hv⟩ := this
  apply h0
  rw [two_sub_X] at hv
  have hgv : g =ᶠ[𝓝[≠] 2] (fun z => 2 - z) := ((mk_eq_mk 2 hg.meromorphicAt _).1 hv.symm)
  have := eq_of_punctured 2 hg.continuousAt (continuousAt_const.sub continuousAt_id) hgv
  simpa using this

/-- **Control (met, distinct conjugates).** At `1` the principal logarithms of `z` and `2 − z` are
branches, and the pair's derivative `logDeriv X − logDeriv (2 − X) = 2/(z(2 − z))` is not `0`
(so `lp` and `lm`, `u` and `v` are told apart). -/
theorem pair2_met_at_one : ∃ lp lm : Unit → M (1 : ℂ),
    PairBranches 1 [()] (fun _ => X 1) (fun _ => algebraMap ℂ (M (1 : ℂ)) 2 - X 1) lp lm ∧
    (([()].map fun l => (1 : M (1 : ℂ)) * (lp l - lm l)).sum)′ ≠ 0 := by
  have hlog : AnalyticAt ℂ Complex.log (1 : ℂ) := analyticAt_clog (by simp)
  have hlog2 : AnalyticAt ℂ (fun z => Complex.log (2 - z)) (1 : ℂ) :=
    (analyticAt_clog (by norm_num)).comp (analyticAt_const.sub analyticAt_id)
  have hE : expAn (1 : ℂ) (mk _ Complex.log hlog.meromorphicAt) = X (1 : ℂ) := by
    rw [expAn_mk hlog, X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simp)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Complex.exp_log hz]
  have hE2 : expAn (1 : ℂ) (mk _ _ hlog2.meromorphicAt) = algebraMap ℂ (M (1 : ℂ)) 2 - X 1 := by
    rw [expAn_mk hlog2, two_sub_X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 (1 : ℂ), 2 - z ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Function.comp, Complex.exp_log hz]
  have hp : PairBranches 1 [()] (fun _ => X 1) (fun _ => algebraMap ℂ (M (1 : ℂ)) 2 - X 1)
      (fun _ => mk _ Complex.log hlog.meromorphicAt) (fun _ => mk _ _ hlog2.meromorphicAt) :=
    fun _ _ => ⟨⟨_, hlog, rfl⟩, hE, ⟨_, hlog2, rfl⟩, hE2⟩
  refine ⟨_, _, hp, ?_⟩
  rw [pairSum_deriv _ [()] (fun _ => 1) _ _ _ _ (fun _ _ => by
    rw [← map_one (algebraMap ℂ (M (1 : ℂ)))]; exact const_deriv _ _) hp]
  have hX : X (1 : ℂ) ≠ 0 := fun h => by
    have := X_deriv (1 : ℂ); rw [h, map_zero] at this; exact zero_ne_one this
  have hv' : (algebraMap ℂ (M (1 : ℂ)) 2 - X 1)′ = -1 := by
    rw [map_sub, const_deriv, X_deriv, zero_sub]
  have hv : algebraMap ℂ (M (1 : ℂ)) 2 - X 1 ≠ 0 := fun h => by
    have := hv'; rw [h, map_zero] at this
    exact one_ne_zero (neg_eq_zero.mp this.symm)
  have h2 : (2 : M (1 : ℂ)) = algebraMap ℂ (M (1 : ℂ)) 2 := (map_ofNat _ 2).symm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    Differential.logDeriv, X_deriv, hv']
  rw [div_sub_div _ _ hX hv]
  refine div_ne_zero ?_ (mul_ne_zero hX hv)
  rw [one_mul, mul_neg_one, sub_neg_eq_add, sub_add_cancel, ← h2]
  exact two_ne_zero

end Risch.Analytic.TestsA7L3
