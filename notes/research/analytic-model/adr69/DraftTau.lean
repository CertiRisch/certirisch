import Risch.Analytic.HypAlong
import Risch.Sqrt.Defs

/-!
# ADR 0069 §28 (draft): the τ step, certificates read through a meromorphic coordinate

Statements for sign-off; proofs `sorry`. Tests at the end are proved.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.Tau

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6e

/-! ## Definitions -/

/-- **D-τN.** `τ` is not eventually constant on a punctured neighbourhood of `s`. -/
def NonConstAt (s : ℂ) (τ : ℂ → ℂ) : Prop := ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c

/-- **D-τT.** A log form's terms read through `τ`. -/
def termsComp (T : LTerms) (τ : ℂ → ℂ) : LTerms := T.map fun cu => (cu.1, fun w => cu.2 (τ w))

/-! ## τ-M: meromorphy of compositions -/

theorem lvlFn_comp_mero (a : Lvl 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => lvlFn a (τ w)) s := sorry

theorem rootFn_comp_mero (rs : RootSumX 0) (α : ℂ) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => rootFn rs α (τ w)) s := sorry

theorem lvlKFn_comp_mero {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0)
    {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) :
    MeromorphicAt (fun w => lvlKFn σ a (τ w)) s := sorry

theorem baseTerms_comp_mero {g : Lvl 0} (c : TowerIntegralCert Tower.base g) {τ : ℂ → ℂ} {s : ℂ}
    (hτ : MeromorphicAt τ s) : ∀ cu ∈ termsComp (baseTerms c) τ, MeromorphicAt cu.2 s := sorry

/-! ## τ-H: germs of compositions, through a ring hom reading `x` as `τ`'s germ -/

theorem germ_lvlFn_comp {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0)))
    (a : Lvl 0) : GermOf s (fun w => lvlFn a (τ w)) (φ a) := sorry

theorem germ_rootFn_comp {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0)))
    (rs : RootSumX 0) (α : ℂ) : GermOf s (fun w => rootFn rs α (τ w)) (rootArg s φ rs α) := sorry

theorem germ_lvlKFn_comp {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {s : ℂ}
    {τ : ℂ → ℂ} (ψ : LvlK k 0 →+* M s) (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c))
    (hτ : GermOf s τ (ψ (LvlK.x 0))) (a : LvlK k 0) : GermOf s (fun w => lvlKFn σ a (τ w)) (ψ a) := sorry

/-! ## τ-E, τ-T, τ-NC: Sq's `evalAt` at a non-constant germ is a ring hom; a parametrization makes `τ` non-constant -/

theorem evalAt_eq_hom {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range) :
    ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧ ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g := sorry

theorem not_const_of_param {s : ℂ} {t : M s} (X : Lvl 0) (h : Risch.Sqrt.evalAt ℂ t X = Analytic.X s) :
    t ∉ (algebraMap ℂ (M s)).range := sorry

theorem nonConst_of_germ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (h : GermOf s τ t)
    (ht : t ∉ (algebraMap ℂ (M s)).range) : NonConstAt s τ := sorry

/-! ## τ-C: Sq's `certValAt` at `τ`'s germ is the germ of the composed log form's derivative -/

theorem germ_certValAt_comp {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t)
    (ht : t ∉ (algebraMap ℂ (M s)).range) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)) :
    GermOf s (fun w => deriv (fun u => lvlFn v (τ u)) w +
        ((termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (Risch.Sqrt.certValAt ℂ t v logs roots) := sorry

/-! ## τ-N: composed terms are not identically zero (discharges `hnz`) -/

theorem comp_eventually_ne {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ)
    {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0 := sorry

theorem comp_hnz {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ}
    (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 := sorry

theorem lvlFn_rational (a : Lvl 0) : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, lvlFn a z = p.eval z / q.eval z := sorry

theorem rootFn_rational (rs : RootSumX 0) (α : ℂ) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, rootFn rs α z = p.eval z / q.eval z := sorry

/-! ## Tests and controls (proved in the draft) -/

/-- Control C1 (genuinely false): τ-N without `NonConstAt`, at `τ ≡ 0`, `p = X`, `q = 1`. -/
theorem ctl_comp_without_nonconst :
    ¬ (∀ (τ : ℂ → ℂ) (s : ℂ), MeromorphicAt τ s → ∀ {p q : ℂ[X]}, p ≠ 0 → q ≠ 0 →
        ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0) := by
  intro h
  have := h (fun _ => 0) 0 (MeromorphicAt.const 0 0) (p := Polynomial.X) (q := 1) Polynomial.X_ne_zero one_ne_zero
  obtain ⟨w, hw⟩ := this.exists
  simp at hw

/-- Control C2 (genuinely false): τ-E without `ht`, at `t = 0` (no ring hom out of `ℚ(x)` sends `x` to `0`). -/
theorem ctl_evalAt_without_ht :
    ¬ (∀ (s : ℂ) (t : M s), ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧
        ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g) := by
  intro h
  obtain ⟨φ, hφ, -⟩ := h 0 0
  have hx : (Lvl.x 0 : Lvl 0) ≠ 0 := Lvl.x_ne_zero 0
  exact hx (by simpa using (map_eq_zero φ).1 hφ)

/-- Control C3 (genuinely false): τ-NC without `ht` (a constant germ). -/
theorem ctl_nonConst_without_ht :
    ¬ (∀ (s : ℂ) (τ : ℂ → ℂ) (t : M s), GermOf s τ t → NonConstAt s τ) := by
  intro h
  have := h 0 (fun _ => 0) 0 GermOf.zero 0
  simp at this

/-- Probe (pole at `s`): `τ = 1/z` at `0`; composition stays meromorphic. -/
example (a : Lvl 0) : MeromorphicAt (fun w => lvlFn a ((fun z : ℂ => z⁻¹) w)) 0 :=
  lvlFn_comp_mero a (MeromorphicAt.id 0).inv

/-- Probe (trivial witness): the empty certificate reads as the zero function. -/
example {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range) :
    GermOf s (fun w => deriv (fun u => lvlFn 0 (τ u)) w +
        ((termsComp (baseTerms (g := 0) ⟨0, [], []⟩) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (Risch.Sqrt.certValAt ℂ t 0 [] []) :=
  germ_certValAt_comp hτ ht 0 [] []

end Risch.Analytic.Tau
