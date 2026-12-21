import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.CharP.Algebra
import Risch.Lint.DroppedHyp

/-!
# ADR 0037 D-G: the field of meromorphic germs at a point

Over `𝕜 = ℝ` or `ℂ` (`RCLike`): `M z₀` is the field of germs at `z₀`, on the punctured
neighbourhood, of functions meromorphic at `z₀`. Its derivation is `d/dz` on representatives
(`deriv_mk`, `rfl`), its constants are exactly `𝕜` (`constants`), and `X′ = 1` (`X_deriv`).
Mathlib has `MeromorphicAt` but no field of germs and no derivation on one.

Definitions signed off by the lead (2026-11-17, ADR 0037 stage A2): `G`, `IsMer`, `merSub`, `M`,
the `Field`, `Differential`, `Algebra 𝕜` and `CharZero` instances (on the new type `M z₀` only),
`gderiv`, `D0`, `Dz`, `mk`, `constHom`, `X`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

variable {𝕜 : Type} [RCLike 𝕜] (z₀ : 𝕜)

/-- Germs on the punctured neighbourhood. -/
abbrev G := Germ (𝓝[≠] z₀) 𝕜

/-- "Meromorphic at `z₀`" as a predicate on punctured germs. -/
def IsMer (g : G z₀) : Prop :=
  Germ.liftOn g (fun f => MeromorphicAt f z₀)
    (fun _ _ h => propext (MeromorphicAt.meromorphicAt_congr h))

@[simp] theorem isMer_coe (f : 𝕜 → 𝕜) : IsMer z₀ (f : G z₀) ↔ MeromorphicAt f z₀ := Iff.rfl

def merSub : Subring (G z₀) where
  carrier := {g | IsMer z₀ g}
  mul_mem' := by
    rintro a b ha hb
    induction a using Germ.inductionOn; induction b using Germ.inductionOn
    exact MeromorphicAt.mul ha hb
  one_mem' := MeromorphicAt.const 1 z₀
  add_mem' := by
    rintro a b ha hb
    induction a using Germ.inductionOn; induction b using Germ.inductionOn
    exact MeromorphicAt.add ha hb
  zero_mem' := MeromorphicAt.const 0 z₀
  neg_mem' := by
    rintro a ha
    induction a using Germ.inductionOn
    exact MeromorphicAt.neg ha

/-- **The field of meromorphic germs at `z₀`.** -/
abbrev M := merSub z₀

theorem M_isUnit_or_eq_zero (a : M z₀) : IsUnit a ∨ a = 0 := by
  obtain ⟨g, hg⟩ := a
  induction g using Germ.inductionOn with
  | h f =>
  rcases (show MeromorphicAt f z₀ from hg).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · right; exact Subtype.ext (Germ.coe_eq.mpr h0)
  · left
    refine ⟨⟨⟨(f : G z₀), hg⟩, ⟨((f⁻¹ : 𝕜 → 𝕜) : G z₀), (show MeromorphicAt f z₀ from hg).inv⟩,
      ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      show ((f * f⁻¹ : 𝕜 → 𝕜) : G z₀) = ((1 : 𝕜 → 𝕜) : G z₀)
      exact Germ.coe_eq.mpr (hne.mono fun z hz => by simp [hz])
    · apply Subtype.ext
      show ((f⁻¹ * f : 𝕜 → 𝕜) : G z₀) = ((1 : 𝕜 → 𝕜) : G z₀)
      exact Germ.coe_eq.mpr (hne.mono fun z hz => by simp [hz])

noncomputable instance : Field (M z₀) := Field.ofIsUnitOrEqZero (M_isUnit_or_eq_zero z₀)

/-! ## The derivation -/

/-- `deriv` on punctured germs (well defined by `EventuallyEq.nhdsNE_deriv`). -/
def gderiv (g : G z₀) : G z₀ :=
  Germ.liftOn g (fun f => ((deriv f : 𝕜 → 𝕜) : G z₀))
    (fun _ _ h => Germ.coe_eq.mpr h.nhdsNE_deriv)

theorem eventually_differentiableAt {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) :
    ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt 𝕜 f z :=
  hf.eventually_analyticAt.mono fun _ h => h.differentiableAt

def D0 : M z₀ →+ M z₀ where
  toFun a := ⟨gderiv z₀ a.1, by
    obtain ⟨g, hg⟩ := a
    induction g using Germ.inductionOn with
    | h f => exact (show MeromorphicAt f z₀ from hg).deriv⟩
  map_zero' := by
    apply Subtype.ext
    show ((deriv (fun _ : 𝕜 => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
    simp
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn with | h f => ?_
    induction b using Germ.inductionOn with | h g => ?_
    apply Subtype.ext
    show ((deriv (f + g) : 𝕜 → 𝕜) : G z₀) = ((deriv f + deriv g : 𝕜 → 𝕜) : G z₀)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_differentiableAt z₀ (show MeromorphicAt f z₀ from ha),
      eventually_differentiableAt z₀ (show MeromorphicAt g z₀ from hb)] with z h1 h2
    exact deriv_add h1 h2

/-- **The derivation of `M z₀`** (`′ = d/dz`). -/
def Dz : Derivation ℤ (M z₀) (M z₀) :=
  Derivation.mk' (D0 z₀).toIntLinearMap (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Germ.inductionOn with | h f => ?_
    induction b using Germ.inductionOn with | h g => ?_
    apply Subtype.ext
    show ((deriv (f * g) : 𝕜 → 𝕜) : G z₀) = ((f * deriv g + g * deriv f : 𝕜 → 𝕜) : G z₀)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_differentiableAt z₀ (show MeromorphicAt f z₀ from ha),
      eventually_differentiableAt z₀ (show MeromorphicAt g z₀ from hb)] with z h1 h2
    rw [deriv_mul h1 h2]; simp only [Pi.add_apply, Pi.mul_apply]; ring)

instance : Differential (M z₀) := ⟨Dz z₀⟩

open scoped Differential

/-- Elements from functions. -/
def mk (f : 𝕜 → 𝕜) (hf : MeromorphicAt f z₀) : M z₀ := ⟨(f : G z₀), hf⟩

theorem deriv_mk (f : 𝕜 → 𝕜) (hf : MeromorphicAt f z₀) :
    (mk z₀ f hf)′ = mk z₀ (deriv f) hf.deriv := rfl



/-! ## Constants -/

def constHom : 𝕜 →+* M z₀ where
  toFun c := mk z₀ (fun _ => c) (MeromorphicAt.const c z₀)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra 𝕜 (M z₀) := (constHom z₀).toAlgebra

theorem const_deriv (c : 𝕜) : (algebraMap 𝕜 (M z₀) c)′ = 0 := by
  apply Subtype.ext
  show ((deriv (fun _ : 𝕜 => c) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (0 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
  simp

/-- The segment `t ↦ z₀ + t` (`t > 0` real) tends to `z₀` inside the punctured neighbourhood. -/
theorem tendsto_seg : Tendsto (fun t : ℝ => z₀ + (t : 𝕜)) (𝓝[>] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun t : ℝ => z₀ + (t : 𝕜)) (𝓝 0) (𝓝 (z₀ + ((0 : ℝ) : 𝕜))) :=
      tendsto_const_nhds.add (RCLike.continuous_ofReal.tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, RCLike.ofReal_eq_zero]
    exact ht.ne'

/-- **Constants are `𝕜`.** A meromorphic germ with zero derivative is a constant germ: it is constant
along the segment `z₀ + t` (`t ∈ (0, ε)`), and a meromorphic function vanishing on a sequence
accumulating at `z₀` vanishes on a punctured neighbourhood (isolated zeros). -/
theorem constants (a : M z₀) (ha : a′ = 0) : a ∈ Set.range (algebraMap 𝕜 (M z₀)) := by
  obtain ⟨g, hg⟩ := a
  induction g using Germ.inductionOn with
  | h f =>
  have hf : MeromorphicAt f z₀ := hg
  have hd : deriv f =ᶠ[𝓝[≠] z₀] fun _ => 0 := by
    have := congrArg Subtype.val ha
    exact Germ.coe_eq.mp this
  -- along the segment, `f` has derivative `0`
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      DifferentiableAt 𝕜 f (z₀ + (↑t : 𝕜)) ∧ deriv f (z₀ + (↑t : 𝕜)) = 0 :=
    (tendsto_seg z₀).eventually ((eventually_differentiableAt z₀ hf).and hd)
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      DifferentiableAt 𝕜 f (z₀ + (↑t : 𝕜)) ∧ deriv f (z₀ + (↑t : 𝕜)) = 0 := by
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 hev
    exact ⟨u, hu, fun t h0 h1 => hsub ⟨h0, h1⟩⟩
  let φ : ℝ → 𝕜 := fun t => f (z₀ + (↑t : 𝕜))
  have hφ : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt φ 0 t := by
    intro t ⟨h0, h1⟩
    obtain ⟨hdiff, hzero⟩ := hεs t h0 h1
    have h2 : HasDerivAt (fun s : ℝ => z₀ + (↑s : 𝕜)) 1 t := by
      have := (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
      simpa using this.const_add z₀
    have := hdiff.hasDerivAt.scomp t h2
    simpa [φ, hzero, Function.comp_def] using this
  have hconst : ∀ t ∈ Set.Ioo 0 ε, φ t = φ (ε / 2) := by
    intro t ht
    have hopen : IsOpen (Set.Ioo (0 : ℝ) ε) := isOpen_Ioo
    exact hopen.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hφ s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hφ s hs).deriv) ht ⟨by positivity, by linarith⟩
  set c := φ (ε / 2)
  refine ⟨c, ?_⟩
  -- `f - c` vanishes frequently near `z₀`, hence eventually
  have hm : MeromorphicAt (fun z => f z - c) z₀ := hf.sub (MeromorphicAt.const c z₀)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z - c = 0 := by
    have : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (z₀ + (↑t : 𝕜)) - c = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      simpa [sub_eq_zero] using hconst t ht
    exact ((tendsto_seg z₀).frequently this.frequently)
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · apply Subtype.ext
    show ((fun _ => c : 𝕜 → 𝕜) : G z₀) = (f : G z₀)
    exact Germ.coe_eq.mpr (h0.mono fun z hz => (sub_eq_zero.mp hz).symm)
  · exact absurd hfreq (not_frequently.mpr hne)

/-- Sanity: `X′ = 1`, so `X` is not a constant and the derivation is not zero. -/
def X : M z₀ := mk z₀ id (MeromorphicAt.id z₀)

theorem X_deriv : (X z₀)′ = 1 := by
  apply Subtype.ext
  show ((deriv (id : 𝕜 → 𝕜) : 𝕜 → 𝕜) : G z₀) = (((fun _ => (1 : 𝕜)) : 𝕜 → 𝕜) : G z₀)
  simp

theorem X_not_const : X z₀ ∉ Set.range (algebraMap 𝕜 (M z₀)) := by
  rintro ⟨c, hc⟩
  have h := X_deriv z₀
  rw [← hc, const_deriv] at h
  exact zero_ne_one h


/-! ## Generic helpers on `mk` -/

theorem mk_eq_mk {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf = mk z₀ g hg ↔ f =ᶠ[𝓝[≠] z₀] g := by
  constructor
  · intro h; exact Germ.coe_eq.mp (congrArg Subtype.val h)
  · intro h; exact Subtype.ext (Germ.coe_eq.mpr h)

theorem mk_add {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf + mk z₀ g hg = mk z₀ (f + g) (hf.add hg) := rfl

theorem mk_mul {f g : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (hg : MeromorphicAt g z₀) :
    mk z₀ f hf * mk z₀ g hg = mk z₀ (f * g) (hf.mul hg) := rfl

theorem mk_neg {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) :
    -mk z₀ f hf = mk z₀ (-f) hf.neg := rfl

theorem mk_pow {f : 𝕜 → 𝕜} (hf : MeromorphicAt f z₀) (n : ℕ) :
    mk z₀ f hf ^ n = mk z₀ (f ^ n) (hf.pow n) := rfl

theorem mk_one : (1 : M z₀) = mk z₀ (fun _ => 1) (MeromorphicAt.const 1 z₀) := rfl

theorem mk_inv {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (h0 : f z₀ ≠ 0) :
    (mk z₀ f hf.meromorphicAt)⁻¹ = mk z₀ f⁻¹ hf.meromorphicAt.inv := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul, mk_one, mk_eq_mk]
  have hne : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 := hf.continuousAt.eventually_ne h0
  filter_upwards [nhdsWithin_le_nhds hne] with z hz
  simp [hz]

theorem mk_ne_zero {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (h0 : f z₀ ≠ 0) :
    mk z₀ f hf.meromorphicAt ≠ 0 := by
  intro h
  have h' : f =ᶠ[𝓝[≠] z₀] fun _ => 0 := (mk_eq_mk z₀ _ (MeromorphicAt.const 0 z₀)).1 h
  have hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  obtain ⟨z, hz1, hz2⟩ := (h'.and hne).exists
  exact hz2 hz1

/-- Two functions continuous at `z₀` that agree on a punctured neighbourhood agree at `z₀`. -/
theorem eq_of_punctured {f g : 𝕜 → 𝕜} (hf : ContinuousAt f z₀) (hg : ContinuousAt g z₀)
    (h : f =ᶠ[𝓝[≠] z₀] g) : f z₀ = g z₀ :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

instance : CharZero (M z₀) := charZero_of_injective_algebraMap (algebraMap 𝕜 (M z₀)).injective


end Risch.Analytic
