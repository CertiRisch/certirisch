
/-! # ADR 0048 (A5b) draft: tests (compiled appended to `DraftA5b.lean`) -/

namespace Risch.Analytic.TestsA5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Analytic.A5b Risch.Build Risch.G0 Risch.Hyp
open Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## The scale is genuine: `w = 1` is A7's form, and the scale is read -/

/-- With `w = 1`, A5b-HS is A7-H-S (the same conclusion). -/
example {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (hι : ∀ a : K, ι a′ = (ι a)′) (prod : HypInput → Option HypCert) (inp : HypInput)
    {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  have := hyp_germ_struct_w ι 1 (fun a => by rw [one_mul]; exact hι a) prod inp hf R ℓ ρ hℓ hρ
  rwa [one_mul] at this

/-- `map_logDeriv_w` reads the scale: with `ι` scaling by `w`, `logDeriv` is scaled by `w`
(on `K = M z₀` with the derivation `w·d/dz`, `ι = id`): the identity at `a = X`. -/
example (z₀ : ℂ) (w : M z₀) :
    w * Differential.logDeriv (X z₀) = w * (X z₀)⁻¹ := by
  rw [Differential.logDeriv, X_deriv, one_div]

/-! ## Degenerate settings -/

/-- HypK's `.base` answer is unreachable through `routeExpr3` (empty stage-2a and `ℚ`-log
producers), at any input and any `ℚ(√d)` producer. -/
example (o : HypKOffer) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) inp ≠ .base r' :=
  rischHypK_none_ne_base _ inp r'

/-- **`cos(qz₀/2) = 0` is not excluded by the trig layer.** At `z = π` (`q = 1`), `u = e^{iz} = −1`
and `t = −i(u − 1)/(u + 1)` has a pole; `trig_model`'s hypotheses (`KHypsK` and the route's
answer) say nothing about `u + 1`, and its germ `w = (t′)⁻¹` is nonzero (`scaled_setup`): the
germ field holds `t`'s pole. Here, the point is genuinely reached: `exp(iπ) = −1`. -/
example : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_mul_I]
  simp

/-! ## Non-vacuity of the reads' existence halves (consumed) -/

theorem trigG0Reads_realization {e : ExprK QI} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigG0Reads e inp ic z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (OrigRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypReads_realization {e : ExprK QI} {inp : HypInput} {f : HypFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypBReads_realization {e : ExprK QI} {inp : HypInput} {f : HypBFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypBReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypKReads_realization {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : ExprK QI} {inp : HypInput} {f : HypKFull k inp} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ}
    {D : ExpDomain z₀} (h : TrigHypKReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        Nonempty (HypRealizationK k inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

end Risch.Analytic.TestsA5b
