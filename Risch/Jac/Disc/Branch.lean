import Mathlib.RingTheory.AdicCompletion.Completeness
import Risch.Jac.Disc.KernelMulti

/-!
# Tiny Abel, part 12 (J1, small items): the branch series and the `Wo` inverses

* `exists_branch`: for `p` odd, `F ∈ ℤ_p⟦t⟧` with `F(0) = y₀²`, `y₀` a unit, there is `Y` with
  `Y² = F`, `Y(0) = y₀`. This uses **Mathlib's Henselian instance for `R⟦X⟧` at `(X)`**: the root
  `y₀` of `T² - F` mod `X` is simple since `2y₀` is a unit. `branch_unique`: `Y` is unique.
  `branch F y₀`: the chosen branch.
* `exists_inv_of_constantCoeff`: a series with unit constant coefficient has an inverse
  (`PowerSeries.invOfUnit`).
* `kernel_multi'`: `kernel_multi` with the branches and the `Wo` inverses constructed, not assumed.
  The remaining hypotheses: the base points' `y₀ᵢ` (`y₀ᵢ² = f(xᵢ)`, `ȳ₀ᵢ ≠ 0`) and the divisor
  facts, stated for `branch`.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/J1Small.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma isUnit_of_red_ne_zero {a : ℤ_[p]} (h : red a ≠ 0) : IsUnit a := by
  by_contra hnu
  exact h ((toZMod_eq_zero_iff _).2 (by
    show _ ∈ Ideal.span {(p : ℤ_[p])}
    rw [← PadicInt.maximalIdeal_eq_span_p]; exact (IsLocalRing.mem_maximalIdeal _).2 hnu))

lemma isUnit_two (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) :=
  isUnit_of_red_ne_zero (by rw [map_ofNat]; exact two_ne_zero_zmod hp2)

/-- **The branch series** (Hensel in `ℤ_p⟦t⟧` at `(t)`). -/
theorem exists_branch (hp2 : p ≠ 2) (F : PowerSeries ℤ_[p]) {y₀ : ℤ_[p]} (hy : IsUnit y₀)
    (hF : PowerSeries.constantCoeff F = y₀ ^ 2) :
    ∃ Y : PowerSeries ℤ_[p], Y ^ 2 = F ∧ PowerSeries.constantCoeff Y = y₀ := by
  set P : (PowerSeries ℤ_[p])[X] := X ^ 2 - C F
  have hP : P.Monic := monic_X_pow_sub_C F (by norm_num)
  have hX : ∀ G : PowerSeries ℤ_[p], PowerSeries.constantCoeff G = 0 →
      G ∈ Ideal.span {PowerSeries.X} := by
    intro G hG
    rw [Ideal.mem_span_singleton]
    exact PowerSeries.X_dvd_iff.2 hG
  obtain ⟨Y, hroot, hY⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) P hP
    (PowerSeries.C y₀)
    (by
      apply hX
      simp [P, hF])
    (by
      have hu : IsUnit (Polynomial.eval (PowerSeries.C y₀) (derivative P)) := by
        simp only [P, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
          eval_C, eval_pow, eval_X, Nat.cast_ofNat]
        rw [PowerSeries.isUnit_iff_constantCoeff]
        simp only [map_mul, map_ofNat, PowerSeries.constantCoeff_C,
          show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        exact (isUnit_two hp2).mul hy
      exact hu.map _)
  refine ⟨Y, ?_, ?_⟩
  · have := hroot.eq_zero
    simp only [P, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.1 this
  · have h1 := Ideal.mem_span_singleton.1 hY
    have h2 := PowerSeries.X_dvd_iff.1 h1
    rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h2
    exact h2

/-- The branch is unique (`p` odd). -/
theorem branch_unique (hp2 : p ≠ 2) {F Y₁ Y₂ : PowerSeries ℤ_[p]} {y₀ : ℤ_[p]} (hy : IsUnit y₀)
    (h₁ : Y₁ ^ 2 = F) (h₂ : Y₂ ^ 2 = F) (c₁ : PowerSeries.constantCoeff Y₁ = y₀)
    (c₂ : PowerSeries.constantCoeff Y₂ = y₀) : Y₁ = Y₂ := by
  have hs : IsUnit (Y₁ + Y₂) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, c₁, c₂, ← two_mul]
    exact (isUnit_two hp2).mul hy
  have h : (Y₁ - Y₂) * (Y₁ + Y₂) = 0 := by linear_combination h₁ - h₂
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hs.ne_zero)

/-- The chosen branch: `Y² = F`, `Y(0) = y₀` (under the hypotheses of `exists_branch`). -/
noncomputable def branch (F : PowerSeries ℤ_[p]) (y₀ : ℤ_[p]) : PowerSeries ℤ_[p] :=
  Classical.epsilon fun Y => Y ^ 2 = F ∧ PowerSeries.constantCoeff Y = y₀

lemma branch_spec (hp2 : p ≠ 2) (F : PowerSeries ℤ_[p]) {y₀ : ℤ_[p]} (hy : IsUnit y₀)
    (hF : PowerSeries.constantCoeff F = y₀ ^ 2) :
    branch F y₀ ^ 2 = F ∧ PowerSeries.constantCoeff (branch F y₀) = y₀ :=
  Classical.epsilon_spec (exists_branch hp2 F hy hF)

/-- A series with unit constant coefficient is invertible. -/
lemma exists_inv_of_constantCoeff {G : PowerSeries ℤ_[p]} (h : IsUnit (PowerSeries.constantCoeff G)) :
    ∃ H, G * H = 1 := by
  obtain ⟨u, hu⟩ := h
  exact ⟨G.invOfUnit u, PowerSeries.mul_invOfUnit G u hu.symm⟩

lemma constantCoeff_coe_comp (P : ℤ_[p][X]) (a : ℤ_[p]) :
    PowerSeries.constantCoeff ((P.comp (X + C a) : ℤ_[p][X]) : PowerSeries ℤ_[p]) = P.eval a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

/-- The other discs' pole polynomial is a unit series in disc `i`. -/
lemma isUnit_Wo {d M : ℕ} (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => red (x i))
    (i : Fin d) : IsUnit (PowerSeries.constantCoeff ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p])) := by
  rw [Wo, constantCoeff_coe_comp, eval_prod, PadicInt.isUnit_iff, norm_prod]
  refine Finset.prod_eq_one (fun k hk => ?_)
  have hki : k ≠ i := (Finset.mem_erase.1 hk).1
  rw [Dx, eval_comp, D0, eval_pow, eval_sub, eval_X, eval_C, sub_zero, eval_sub, eval_X, eval_C,
    norm_pow, norm_sub_eq_one (fun h => hki (hx h).symm), one_pow]

/-- **The several-disc kernel theorem, with the J1 inputs constructed.** The branches are
`branch (f(xᵢ + t)) y₀ᵢ`; the `Wo` inverses exist. Remaining hypotheses: the divisor facts. -/
theorem kernel_multi' (hp2 : p ≠ 2) {g d M : ℕ} (hdg : d ≤ g) (hM : 1 ≤ M)
    {f A B : ℤ_[p][X]} (hf : f.natDegree = 2 * g + 1) (hfo : Odd (f.map red).natDegree)
    (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => red (x i))
    (y₀ : Fin d → ℤ_[p]) (hy₀ : ∀ i, y₀ i ^ 2 = f.eval (x i)) (hy₀u : ∀ i, red (y₀ i) ≠ 0)
    (τ : Fin d → ℤ_[p]) (hτ : ∀ i, τ i ∈ Ip p) (hτ0 : τ ≠ 0)
    (u v u' : Fin d → PowerSeries ℤ_[p])
    (hZu : ∀ i, ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
        branch ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) (y₀ i) =
        (((X - C (τ i)) ^ M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u i)
    (huv : ∀ i, u i * v i = 1)
    (hιD : ∀ i, ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
        branch ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) (y₀ i) =
        ((D0 M : ℤ_[p][X]) : PowerSeries ℤ_[p]) * u' i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d * M)) : False := by
  set Y : Fin d → PowerSeries ℤ_[p] := fun i =>
    branch ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) (y₀ i)
  have hyu : ∀ i, IsUnit (y₀ i) := fun i => isUnit_of_red_ne_zero (hy₀u i)
  have hspec : ∀ i, Y i ^ 2 = ((f.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∧
      PowerSeries.constantCoeff (Y i) = y₀ i := fun i =>
    branch_spec hp2 _ (hyu i) (by rw [constantCoeff_coe_comp, hy₀ i])
  have hYinv : ∀ i, ∃ H, Y i * H = 1 := fun i =>
    exists_inv_of_constantCoeff (by rw [(hspec i).2]; exact hyu i)
  have hWinv : ∀ i, ∃ H, ((Wo x M i : ℤ_[p][X]) : PowerSeries ℤ_[p]) * H = 1 := fun i =>
    exists_inv_of_constantCoeff (isUnit_Wo x hx i)
  choose Yinv hYinv using hYinv
  choose Woinv hWinv using hWinv
  exact kernel_multi hp2 hdg hM hf hfo x hx τ hτ hτ0 Y Yinv Woinv u v u'
    (fun i => (hspec i).1) hYinv (fun i => by rw [(hspec i).2]; exact hy₀u i) hWinv hZu huv hιD hinf

end Risch.Jac.Padic
