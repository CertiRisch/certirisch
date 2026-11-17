import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Risch.Build.Expr
import Risch.Interval.Eval
import Risch.Const.Sound

/-!
# Spike prototype P2: ADR 0026's real reading is the pointwise germ model

Scratch only (spike/analytic-model). The generic germ field of `GermFieldK.lean` (pasted), then:
* `realS r`: an `ExpLog` structure on the real germ field `M r` (`A` = germs analytic at `r`,
  `P` = those positive at `r`, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`);
* `bridge`: if every condition of `e` holds in ADR 0026's real reading at `r`, then `e` is
  `Defined` in `realS r` at `X`, its value is the germ of `s ↦ realValAt s e`, which is analytic at `r`;
* `hasDerivAt_of_formal`: a KC3-shaped formal identity (`e = G′` in every exp/log structure where
  `e` and `G` are defined) gives `HasDerivAt (realValAt · G) (realValAt r e) r` at every such `r`.
-/

open Filter Topology

noncomputable section

namespace Spike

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

/-! ## The real exp/log structure at a point -/

section RealS

open Risch.Build Risch.Interval

variable (r : ℝ)

def Aset : Set (M r) := {a | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, a = mk r f hf.meromorphicAt}

def Aₛ : AddSubgroup (M r) where
  carrier := Aset r
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def Pₛ : Set (M r) :=
  {p | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, 0 < f r ∧ p = mk r f hf.meromorphicAt}

open Classical in
def Eₛ (a : M r) : M r :=
  if h : a ∈ Aset r then
    mk r (Real.exp ∘ h.choose) (analyticAt_rexp.comp h.choose_spec.choose).meromorphicAt
  else 0

open Classical in
def Lgₛ (p : M r) : M r :=
  if h : p ∈ Pₛ r then
    mk r (Real.log ∘ h.choose)
      ((analyticAt_log h.choose_spec.choose_spec.1).comp h.choose_spec.choose).meromorphicAt
  else 0

theorem Eₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) :
    Eₛ r (mk r f hf.meromorphicAt) = mk r (Real.exp ∘ f) (analyticAt_rexp.comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Aset r := ⟨f, hf, rfl⟩
  rw [Eₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.symm
  filter_upwards [this] with z hz
  simp [hz]

theorem Lgₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) (hpos : 0 < f r) :
    Lgₛ r (mk r f hf.meromorphicAt) =
      mk r (Real.log ∘ f) ((analyticAt_log hpos).comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Pₛ r := ⟨f, hf, hpos, rfl⟩
  rw [Lgₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.2.symm
  filter_upwards [this] with z hz
  exact congrArg Real.log hz

/-- **The real exp/log structure on the germ field at `r`** (ADR 0008 D2's laws). -/
def realS : ExpLog (M r) where
  A := Aₛ r
  P := Pₛ r
  E := Eₛ r
  Lg := Lgₛ r
  P_ne_zero := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    exact mk_ne_zero r hf hpos.ne'
  E_mem := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf]
    exact ⟨_, analyticAt_rexp.comp hf, Real.exp_pos _, rfl⟩
  Lg_mem := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos]
    exact ⟨_, (analyticAt_log hpos).comp hf, rfl⟩
  E_add := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [mk_add, Eₛ_mk r (hf.add hg), Eₛ_mk r hf, Eₛ_mk r hg, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Real.exp_add]
  E_Lg := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos, Eₛ_mk r ((analyticAt_log hpos).comp hf), mk_eq_mk]
    have : ∀ᶠ z in 𝓝 r, 0 < f z := continuousAt_const.eventually_lt hf.continuousAt hpos
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    simp [Real.exp_log hz]
  Lg_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, Lgₛ_mk r (analyticAt_rexp.comp hf) (Real.exp_pos _), mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  deriv_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.exp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-! ## The bridge from ADR 0026's real reading -/

/-- A subterm's own condition holds in the real reading at `r`. -/
def RealLocal (s : Expr) : Prop := ∀ c, Expr.condOf s = some c → c.RealHoldsAt r

theorem bridge : ∀ e : Expr, (∀ s ∈ e.subterms, RealLocal r s) →
    e.Defined (realS r) (X r) ∧ ∃ ha : AnalyticAt ℝ (fun t => realValAt t e) r,
      e.eval (realS r) (X r) = mk r _ ha.meromorphicAt
  | .x, _ => ⟨trivial, analyticAt_id, rfl⟩
  | .rat q, _ => by
    refine ⟨trivial, analyticAt_const, ?_⟩
    show ((q : M r)) = _
    rw [← map_ratCast (algebraMap ℝ (M r))]
    rfl
  | .add a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [Expr.eval, ea, eb, mk_add]; rfl⟩
  | .mul a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [Expr.eval, ea, eb, mk_mul]; rfl⟩
  | .neg a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    exact ⟨da, ha.neg, by simp only [Expr.eval, ea, mk_neg]; rfl⟩
  | .inv a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, ha.fun_inv h0, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha h0
    · simp only [Expr.eval, ea]
      rw [mk_inv r ha h0]; rfl
  | .zpow a k, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    refine ⟨⟨da, fun hk => ?_⟩, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha (h0 hk)
    · rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · refine ⟨by simpa [realValAt] using ha.fun_pow n, ?_⟩
        simp only [Expr.eval, ea, zpow_natCast, mk_pow]; rfl
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · refine ⟨by simpa [realValAt] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) r), ?_⟩
          simp only [Expr.eval, Int.natCast_zero, neg_zero, zpow_zero]; rfl
        · have h0' := h0 (by omega)
          have hp : AnalyticAt ℝ (fun t => realValAt t a ^ n) r := ha.fun_pow n
          have hp0 : realValAt r a ^ n ≠ 0 := pow_ne_zero n h0'
          refine ⟨by simpa [realValAt, zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
          simp only [Expr.eval, ea, zpow_neg, zpow_natCast, mk_pow]
          rw [show mk r ((fun t => realValAt t a) ^ n) ((ha.meromorphicAt).pow n) =
            mk r (fun t => realValAt t a ^ n) hp.meromorphicAt from rfl, mk_inv r hp hp0]
          apply (mk_eq_mk r _ _).2
          exact Eventually.of_forall fun z => by simp [realValAt, zpow_neg, zpow_natCast]
  | .exp a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    refine ⟨⟨da, ?_⟩, analyticAt_rexp.comp ha, ?_⟩
    · show a.eval (realS r) (X r) ∈ Aset r
      rw [ea]; exact ⟨_, ha, rfl⟩
    · show Eₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Eₛ_mk r ha]; rfl
  | .log a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, AnalyticAt.log ha hpos, ?_⟩
    · show a.eval (realS r) (X r) ∈ Pₛ r
      rw [ea]; exact ⟨_, ha, hpos, rfl⟩
    · show Lgₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Lgₛ_mk r ha hpos]; rfl

theorem realLocal_of_conditions {e : Expr} (h : ∀ c ∈ e.conditions, c.RealHoldsAt r) :
    ∀ s ∈ e.subterms, RealLocal r s := by
  intro s hs c hc
  exact h c (by rw [Expr.conditions_eq]; exact List.mem_filterMap.2 ⟨s, hs, hc⟩)

/-- **The transfer (ADR 0026's first instance, in KC3's shape).** A formal identity `e = G′`,
proved in every exp/log structure on every char-0 differential field where `e` and `G` are
defined, gives the real derivative at every point where ADR 0026's real readings of `e`'s and
`G`'s conditions hold. -/
theorem hasDerivAt_of_formal (e G : Expr)
    (hK : ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
      e.Defined S X → G.Defined S X → e.eval S X = (G.eval S X)′)
    (hr : ∀ c ∈ e.conditions ++ G.conditions, c.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  obtain ⟨de, he, ee⟩ := bridge r e (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  obtain ⟨dG, hG, eG⟩ := bridge r G (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  have hid := hK (M r) (realS r) (X r) (X_deriv r) de dG
  rw [ee, eG, deriv_mk, mk_eq_mk] at hid
  have h := eq_of_punctured r he.continuousAt hG.deriv.continuousAt hid
  rw [h]
  exact hG.differentiableAt.hasDerivAt


/-! ## A2 headline: `integrateC`'s answer as a statement about real functions -/

open Risch.Const in
/-- **A2-H (draft).** If `integrateC` answers `integral` with precision `p`, then at every real `r`
within `2^{-p}` of the sample point `x₀`, the real reading of `G` is differentiable with derivative
the real reading of `e`. KC8 (conditions hold at `r`) + KC3 (in the germ structure at `r`) +
`hasDerivAt_of_formal`. -/
theorem integrateC_hasDerivAt (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  intro r hr
  refine hasDerivAt_of_formal r e G (fun L _ _ _ S X hX he hG => ?_)
    (integrateC_sample e G x₀ hint r hr)
  have h := integrateC_sound e G x₀ S X hX he
  rw [hint] at h
  have hc := (Expr.defined_iff_conditions S X G).mp hG
  exact h (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)
    (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)

end RealS

end Spike

#print axioms Spike.integrateC_hasDerivAt
