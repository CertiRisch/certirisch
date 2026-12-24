import Risch.Display.Loose

/-!
# Carrying a claim with limits over to the shown formula (ADR 0078 §17)

`AntiderivLim env a f I`: `f` has an antiderivative at every point of `I` that equals the formula `a` where `a` is defined
and is its limit everywhere on `I`. `looseSame` formulas have the same limits and make the same such claims.
-/

set_option autoImplicit false
namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display Filter Topology

/-- **Signed 2026-12-24.** `looseSame` formulas have the same limits, approached through points where they are defined. -/
theorem looseSame_limit {a b : DExpr} (h : looseSame a b = true) (env : ℕ → ℝ) (t L : ℝ) :
    Tendsto (fun s => a.val env s) (𝓝[{s | a.DefinedAt env s}] t) (𝓝 L) ↔
    Tendsto (fun s => b.val env s) (𝓝[{s | b.DefinedAt env s}] t) (𝓝 L) := by
  have e : {s | a.DefinedAt env s} = {s | b.DefinedAt env s} := Set.ext fun s => (looseSame_sound h env s).1
  rw [← e]
  exact tendsto_congr' (eventually_nhdsWithin_of_forall fun s hs => (looseSame_sound h env s).2 hs)

/-- **Signed 2026-12-24.** The formula `a`, with limits filled in at isolated points, is an antiderivative of `f` on `I`. -/
def AntiderivLim (env : ℕ → ℝ) (a : DExpr) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ∀ t ∈ I, HasDerivAt F (f t) t ∧
    (a.DefinedAt env t → F t = a.val env t) ∧
    (∀ᶠ s in 𝓝[≠] t, a.DefinedAt env s) ∧
    Tendsto (fun s => a.val env s) (𝓝[≠] t) (𝓝 (F t))

/-- **Signed 2026-12-24.** Such a claim carries over between `looseSame` formulas. -/
theorem looseSame_antiderivLim {a b : DExpr} (h : looseSame a b = true)
    {env : ℕ → ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (ha : AntiderivLim env a f I) : AntiderivLim env b f I := by
  obtain ⟨F, hF⟩ := ha
  refine ⟨F, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hF t ht
  have s := looseSame_sound h env
  exact ⟨h1, fun hb => (h2 ((s t).1.2 hb)).trans ((s t).2 ((s t).1.2 hb)), h3.mono fun u hu => (s u).1.1 hu,
    h4.congr' (h3.mono fun u hu => (s u).2 hu)⟩

/-- Where the formula is defined at a point inside `I`, it is itself the antiderivative there. -/
theorem AntiderivLim.hasDerivAt {env : ℕ → ℝ} {a : DExpr} {f : ℝ → ℝ} {I : Set ℝ} (h : AntiderivLim env a f I) {t : ℝ}
    (hI : I ∈ 𝓝 t) (hd : a.DefinedAt env t) : HasDerivAt (fun s => a.val env s) (f t) t := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hF t (mem_of_mem_nhds hI)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hI, eventually_nhdsWithin_iff.1 h3] with s hs h3s
  by_cases e : s = t
  · subst e; exact (h2 hd).symm
  · exact ((hF s hs).2.1 (h3s e)).symm

end Risch.Display.Atoms
