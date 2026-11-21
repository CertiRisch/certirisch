
/-! # ADR 0046 (A7) draft: tests (compiled appended to `DraftA7.lean`) -/

namespace Risch.Analytic.TestsA7

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I Risch.Analytic.DraftA7G0 Risch.Analytic.DraftA7Hyp
open scoped Differential
open Filter Topology

local notation "xx" => Lvl.x 0

/-! ## Item 2: degenerate settings -/

/-- **D-NZ** drops exactly the terms with `a = b = 0`. -/
example : (nzB [⟨1, 0, 0⟩, ⟨2, xx, 1⟩, ⟨3, 0, 1⟩, ⟨4, 1, 0⟩]).length = 3 := by decide

/-- A zero term contributes `logOdd = 0` … -/
theorem logOdd_zero (P : Lvl 0) (c : ℚ) : logOdd P ⟨c, 0, 0⟩ = 0 := by simp [logOdd]

/-- … so **a certificate with an extra zero term passes `checkLog` whenever the honest one does**
(the degenerate witness that D-NZ handles: without it, `PairBranches` would ask for `log 0`). -/
theorem checkLog_zero_term (inp : HypInput) (c : HypLogCert) (q : ℚ) :
    checkLog inp { c with logs := c.logs ++ [⟨q, 0, 0⟩] } = checkLog inp c := by
  simp [checkLog, logOdd_zero]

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
    ∃ (K : IntermediateField ℂ (M z₀)) (hK : ∀ z ∈ K, z′ ∈ K),
      let _ := restrictDifferential K hK
      Nonempty (OrigRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, hK, R, -⟩, -⟩ := h
  exact ⟨K, hK, ⟨R⟩⟩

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
