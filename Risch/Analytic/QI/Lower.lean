import Risch.Analytic.QI.Reading
import Risch.Printed.Semantics
import Risch.Roots.OfFactor
import Risch.S2b.DynK
import Risch.S2b.E2.DynOrcSound
import Risch.AlgC.F2.Deliver
import Risch.BuildK.Check
import Risch.Trig.T0
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# ADR 0076 Q1: the field, the fragment and the lowering (QI-D0–D2, QI-L1, QI-L)

Signed off (ADR 0076 §2; texts as in the frozen draft v2, `notes/research/analytic-model/adr68/qi/Draft.lean`):

* **QI-D0** `Pi`, `KI = NF Pi`, `ιI = NF.gen`, `PE`: `ℚ(i)` as GC's number field and the run's parameters (GC's
  probe, ADR 0065 §28.45).
* **QI-D1** `InQI`: the input fragment of ADR 0072's `DExpr`.
* **QI-D2** `sinQ`, `cosQ`, `lowerQ`: the lowering to `ExprK K`.
* **QI-L1** `lowerQ_isSome`, `lowerQ_none`; **QI-L** `lowerQ_real` (the transfer: for either embedding, the
  principal reading of the lowered input is analytic at a real point where the input is defined, and is the real
  integrand near it).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots
open Risch.M2I Risch.Analytic Risch.Printed
open Risch.Build (ExpLog)
open scoped Differential

noncomputable section

namespace Risch.Analytic.QI

/-! ## QI-D0: the field and the run's parameters -/

/-- `z² + 1`. -/
def mi : PQ := ofList [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by decide +kernel
/-- **QI-D0.** `ℚ(i)` as GC's number field `NF (z² + 1)`. -/
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by decide +kernel)
/-- **QI-D0.** -/
abbrev KI := NF Pi
/-- **QI-D0.** The generator, `i` under the tool's embedding. -/
def ιI : KI := NF.gen
/-- **QI-D0.** The run's parameters: S2b's `dyn` with the number-field root system (GC's probe). -/
def PE : RunParamsE KI := RunParamsE.dyn (rootSystemNF Pi).toRootFinder

end Risch.Analytic.QI

end

namespace Risch.Analytic.QI

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig

/-! ## QI-D1: the fragment -/

/-- **QI-D1.** The input fragment: `x`, rationals, `+ × − ⁻¹`, integer powers, `exp`, `log` and the six trigonometric
functions and `arctan` (ADR 0076 §13), with arguments in the fragment. No `π`, parameters, `|·|`, rational powers,
`⌊·⌋`, other inverse or hyperbolic functions, or algebraic constants. -/
def InQI : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => InQI a && InQI b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a
  | .arctan a => InQI a
  -- refused by name: the curve variable, and arccos (ADR 0076 §16 brings it, with its argument in `segArgs`)
  | .y | .arccos _ => false
  | _ => false

/-! ## QI-D2: the lowering -/

section Lower

variable {K : Type} [Field K]

/-- **QI-D2.** `sin a = (e^{ιa} − e^{−ιa})/(2ι)` (T0's `sinK` at any argument). -/
def sinQ (ι : K) (a : ExprK K) : ExprK K :=
  .mul (.add (.exp (.mul (.cst ι) a)) (.neg (.exp (.neg (.mul (.cst ι) a))))) (.inv (.mul (.cst 2) (.cst ι)))

/-- **QI-D2.** `cos a = (e^{ιa} + e^{−ιa})/2` (T0's `cosK` at any argument). -/
def cosQ (ι : K) (a : ExprK K) : ExprK K :=
  .mul (.add (.exp (.mul (.cst ι) a)) (.exp (.neg (.mul (.cst ι) a)))) (.cst ((1 / 2 : ℚ) : K))

/-- **QI-D2 (ADR 0076 §13).** `arctan b = (ι/2)·(log(1 − ιb) − log(1 + ιb))`: for real `b`, both arguments have real
part `1`, so the principal logs stay off the cut. -/
def atanQ (ι : K) (b : ExprK K) : ExprK K :=
  .mul (.cst (ι / 2)) (.add (.log (.add (.cst 1) (.neg (.mul (.cst ι) b))))
                            (.neg (.log (.add (.cst 1) (.mul (.cst ι) b)))))

/-- **QI-D2.** The lowering of the fragment; `none` outside it. `tan`, `cot`, `sec`, `csc` as T0's quotients. -/
def lowerQ (ι : K) : DExpr → Option (ExprK K)
  | .x => some .x
  | .rat q => some (.cst (q : K))
  | .add a b => do pure (.add (← lowerQ ι a) (← lowerQ ι b))
  | .mul a b => do pure (.mul (← lowerQ ι a) (← lowerQ ι b))
  | .neg a => do pure (.neg (← lowerQ ι a))
  | .inv a => do pure (.inv (← lowerQ ι a))
  | .zpow a k => do pure (.zpow (← lowerQ ι a) k)
  | .exp a => do pure (.exp (← lowerQ ι a))
  | .log a => do pure (.log (← lowerQ ι a))
  | .sin a => do pure (sinQ ι (← lowerQ ι a))
  | .cos a => do pure (cosQ ι (← lowerQ ι a))
  | .tan a => do let b ← lowerQ ι a; pure (.mul (sinQ ι b) (.inv (cosQ ι b)))
  | .cot a => do let b ← lowerQ ι a; pure (.mul (cosQ ι b) (.inv (sinQ ι b)))
  | .sec a => do pure (.inv (cosQ ι (← lowerQ ι a)))
  | .csc a => do pure (.inv (sinQ ι (← lowerQ ι a)))
  | .arctan a => do pure (atanQ ι (← lowerQ ι a))
  | _ => none

end Lower

/-! ## QI-L1, QI-L -/

section Transfer

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **QI-L1.** The fragment lowers. -/
theorem lowerQ_isSome (ι : K) (e : DExpr) (h : InQI e = true) : (lowerQ ι e).isSome = true := by
  induction e with
  | x | rat _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
    simp only [InQI, Bool.and_eq_true] at h
    obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.1 (iha h.1)
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.1 (ihb h.2)
    simp [lowerQ, hka, hkb]
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih | sin a ih | cos a ih | tan a ih | cot a ih | sec a ih
  | csc a ih | arctan a ih =>
    simp only [InQI] at h
    obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.1 (ih h)
    simp [lowerQ, hka]
  | _ => simp [InQI] at h

/-- **QI-L1.** Outside the fragment, nothing is lowered. -/
theorem lowerQ_none (ι : K) (e : DExpr) (h : InQI e = false) : lowerQ ι e = none := by
  induction e with
  | x | rat _ => simp [InQI] at h
  | add a b iha ihb | mul a b iha ihb =>
    simp only [InQI, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · simp [lowerQ, iha h]
    · simp [lowerQ, ihb h]
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih | sin a ih | cos a ih | tan a ih | cot a ih | sec a ih
  | csc a ih | arctan a ih =>
    simp only [InQI] at h
    simp [lowerQ, ih h]
  | _ => rfl

/-- `κ ι` is `I` or `−I`. -/
theorem kappa_iota (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) : κ ι = Complex.I ∨ κ ι = -Complex.I := by
  have h : (κ ι - Complex.I) * (κ ι + Complex.I) = 0 := by
    have : (κ ι - Complex.I) * (κ ι + Complex.I) = κ ι * κ ι + 1 := by ring_nf; simp [Complex.I_sq]; ring
    rw [this, hκ]; ring
  rcases mul_eq_zero.1 h with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

/-- `sinQ` reads as `sin`, for either embedding. -/
theorem cvalP_sinQ (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (b : ExprK K) (z : ℂ) :
    cvalP κ (sinQ ι b) z = Complex.sin (cvalP κ b z) := by
  simp only [sinQ, cvalP, map_ofNat]
  rw [Complex.sin]
  rcases kappa_iota κ ι hκ with h | h <;> rw [h]
  · rw [show Complex.I * cvalP κ b z = cvalP κ b z * Complex.I by ring,
      show -(cvalP κ b z * Complex.I) = -cvalP κ b z * Complex.I by ring]
    field_simp; ring_nf; simp [Complex.I_sq]; ring
  · rw [show -Complex.I * cvalP κ b z = -cvalP κ b z * Complex.I by ring,
      show -(-cvalP κ b z * Complex.I) = cvalP κ b z * Complex.I by ring]
    field_simp; ring_nf; simp [Complex.I_sq]

/-- `cosQ` reads as `cos`, for either embedding. -/
theorem cvalP_cosQ (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (b : ExprK K) (z : ℂ) :
    cvalP κ (cosQ ι b) z = Complex.cos (cvalP κ b z) := by
  simp only [cosQ, cvalP, map_ratCast]
  rw [Complex.cos]
  rcases kappa_iota κ ι hκ with h | h <;> rw [h]
  · rw [show Complex.I * cvalP κ b z = cvalP κ b z * Complex.I by ring,
      show -(cvalP κ b z * Complex.I) = -cvalP κ b z * Complex.I by ring]
    push_cast; ring
  · rw [show -Complex.I * cvalP κ b z = -cvalP κ b z * Complex.I by ring,
      show -(-cvalP κ b z * Complex.I) = cvalP κ b z * Complex.I by ring]
    push_cast; ring

/-- `atanQ` reads as `(κι/2)·(log(1 − κι·b) − log(1 + κι·b))`. -/
theorem cvalP_atanQ (κ : K →+* ℂ) (ι : K) (b : ExprK K) (z : ℂ) :
    cvalP κ (atanQ ι b) z =
      κ ι / 2 * (Complex.log (1 - κ ι * cvalP κ b z) - Complex.log (1 + κ ι * cvalP κ b z)) := by
  simp only [atanQ, cvalP, map_div₀, map_one, map_ofNat, sub_eq_add_neg, neg_mul]

/-- For `c = ±i` and real `y`, `(c/2)·(log(1 − cy) − log(1 + cy)) = arctan y` (Mathlib's `Complex.arctan`,
`Complex.ofReal_arctan`; the quotient split by `log_mul` and `log_inv`, both factors in the right half-plane). -/
theorem atan_log_eq (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (y : ℝ) :
    c / 2 * (Complex.log (1 - c * y) - Complex.log (1 + c * y)) = (Real.arctan y : ℂ) := by
  have key : ∀ u : ℝ, Complex.I / 2 * (Complex.log (1 - Complex.I * u) - Complex.log (1 + Complex.I * u)) =
      (Real.arctan u : ℂ) := by
    intro u
    rw [Complex.ofReal_arctan, Complex.arctan]
    have hre1 : 0 < (1 + (u:ℂ) * Complex.I).re := by simp
    have hre2 : 0 < (1 - (u:ℂ) * Complex.I).re := by simp
    have h1 : (1 + (u:ℂ) * Complex.I) ≠ 0 := fun h => by simp [h] at hre1
    have h2 : (1 - (u:ℂ) * Complex.I) ≠ 0 := fun h => by simp [h] at hre2
    have a1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre1)
    have a2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre2)
    have hpi2 : (1 - (u:ℂ) * Complex.I).arg ≠ Real.pi := by
      intro h; rw [h, abs_of_pos Real.pi_pos] at a2; linarith [Real.pi_pos]
    have hsplit : Complex.log ((1 + (u:ℂ) * Complex.I) / (1 - (u:ℂ) * Complex.I)) =
        Complex.log (1 + (u:ℂ) * Complex.I) - Complex.log (1 - (u:ℂ) * Complex.I) := by
      have harg : (1 + (u:ℂ) * Complex.I).arg + ((1 - (u:ℂ) * Complex.I)⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
        rw [Complex.arg_inv, if_neg hpi2]
        rw [abs_lt] at a1 a2
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, Real.pi_pos]
      rw [div_eq_mul_inv, Complex.log_mul h1 (inv_ne_zero h2) harg, Complex.log_inv _ hpi2]
      ring
    rw [hsplit, show (1 - Complex.I * (u:ℂ)) = 1 - (u:ℂ) * Complex.I by ring,
      show (1 + Complex.I * (u:ℂ)) = 1 + (u:ℂ) * Complex.I by ring]
    ring
  rcases hc with rfl | rfl
  · exact key y
  · rw [← key y]
    rw [show (1 : ℂ) - -Complex.I * y = 1 + Complex.I * y by ring, show (1 : ℂ) + -Complex.I * y = 1 - Complex.I * y by ring]
    ring

open scoped ContDiff in
/-- `Real.arctan` is real-analytic: Mathlib's `Real.contDiff_arctan` at `n = ω`. -/
theorem analyticAt_arctan (y : ℝ) : AnalyticAt ℝ Real.arctan y :=
  (Real.contDiff_arctan (n := ω)).contDiffAt.analyticAt

/-- Along the reals, an analytic reading is eventually close to its value. -/
theorem ev_real_of_analytic {f : ℂ → ℂ} {s : ℝ} (hf : AnalyticAt ℂ f s) {U : Set ℂ} (hU : IsOpen U)
    (hs : f s ∈ U) : ∀ᶠ t : ℝ in 𝓝 s, f t ∈ U :=
  ((hf.continuousAt.comp Complex.continuous_ofReal.continuousAt).preimage_mem_nhds (hU.mem_nhds hs))

/-- The composition step of the transfer: an outer function analytic at the real value, agreeing with the real
outer function near the point. -/
theorem comp_real {F G : ℂ → ℂ} {v : ℝ → ℝ} {R : ℝ → ℂ} {s : ℝ} (hG : AnalyticAt ℂ G s)
    (hev : ∀ᶠ t : ℝ in 𝓝 s, G t = v t) (hF : AnalyticAt ℂ F (v s)) (hR : ∀ᶠ t : ℝ in 𝓝 s, F (v t) = R t) :
    AnalyticAt ℂ (fun z => F (G z)) s ∧ ∀ᶠ t : ℝ in 𝓝 s, F (G t) = R t := by
  have h0 : G s = v s := hev.self_of_nhds
  refine ⟨?_, ?_⟩
  · rw [← h0] at hF; exact hF.comp hG
  · filter_upwards [hev, hR] with t h1 h2; rw [h1, h2]

/-- **QI-L (the transfer).** For **either** embedding (`κ ι² = −1`), at a real point where the input is defined
(ADR 0072's `DefinedAt`), the principal reading of the lowered expression is analytic, and on a real neighbourhood
it is the real integrand. -/
theorem lowerQ_real (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (e : DExpr) (k : ExprK K)
    (hk : lowerQ ι e = some k) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    AnalyticAt ℂ (cvalP κ k) s ∧ ∀ᶠ t : ℝ in 𝓝 s, cvalP κ k t = (e.val (fun _ => 0) t : ℂ) := by
  induction e generalizing k with
  | x =>
    simp only [lowerQ, Option.some.injEq] at hk; subst hk
    exact ⟨analyticAt_id, .of_forall fun t => by simp [cvalP, DExpr.val]⟩
  | rat q =>
    simp only [lowerQ, Option.some.injEq] at hk; subst hk
    exact ⟨analyticAt_const, .of_forall fun t => by simp [cvalP, DExpr.val, map_ratCast]⟩
  | add a b iha ihb =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := iha ka hka hs.1
    obtain ⟨hb, eb⟩ := ihb kb hkb hs.2
    exact ⟨ha.add hb, by filter_upwards [ea, eb] with t h1 h2; simp [cvalP, DExpr.val, h1, h2]⟩
  | mul a b iha ihb =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := iha ka hka hs.1
    obtain ⟨hb, eb⟩ := ihb kb hkb hs.2
    exact ⟨ha.mul hb, by filter_upwards [ea, eb] with t h1 h2; simp [cvalP, DExpr.val, h1, h2]⟩
  | neg a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs
    exact ⟨ha.neg, by filter_upwards [ea] with t h1; simp [cvalP, DExpr.val, h1]⟩
  | inv a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    have h0 : ((a.val (fun _ => 0) s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.2
    exact comp_real (F := fun w => w⁻¹) ha ea (analyticAt_inv h0) (.of_forall fun t => by simp [DExpr.val])
  | zpow a n ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    have hF : AnalyticAt ℂ (fun w : ℂ => w ^ n) ((a.val (fun _ => 0) s : ℝ) : ℂ) := by
      rcases hs.2 with hn | h0
      · exact analyticAt_id.zpow_nonneg hn
      · exact analyticAt_id.zpow (Complex.ofReal_ne_zero.2 h0)
    exact comp_real (F := fun w : ℂ => w ^ n) ha ea hF (.of_forall fun t => by simp [DExpr.val])
  | exp a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs
    exact comp_real (F := Complex.exp) ha ea analyticAt_cexp (.of_forall fun t => by simp [DExpr.val])
  | log a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    have hpos : ∀ᶠ t : ℝ in 𝓝 s, 0 < a.val (fun _ => 0) t := by
      have h0 : cvalP κ ka s = (a.val (fun _ => 0) s : ℂ) := ea.self_of_nhds
      have hU := ev_real_of_analytic ha (U := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re)
        (by simp [h0, hs.2])
      filter_upwards [hU, ea] with t h1 h2
      simpa [h2] using h1
    exact comp_real (F := Complex.log) ha ea (analyticAt_clog (Complex.ofReal_mem_slitPlane.2 hs.2))
      (by filter_upwards [hpos] with t ht; simp [DExpr.val, Complex.ofReal_log ht.le])
  | sin a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs
    rw [show cvalP κ (sinQ ι ka) = fun z => Complex.sin (cvalP κ ka z) from funext (cvalP_sinQ κ ι hκ ka)]
    exact comp_real ha ea Complex.analyticAt_sin (.of_forall fun t => by simp [DExpr.val])
  | cos a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs
    rw [show cvalP κ (cosQ ι ka) = fun z => Complex.cos (cvalP κ ka z) from funext (cvalP_cosQ κ ι hκ ka)]
    exact comp_real ha ea Complex.analyticAt_cos (.of_forall fun t => by simp [DExpr.val])
  | tan a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    rw [show cvalP κ (.mul (sinQ ι ka) (.inv (cosQ ι ka))) =
        fun z => Complex.sin (cvalP κ ka z) * (Complex.cos (cvalP κ ka z))⁻¹ from
      funext fun z => by simp only [cvalP, cvalP_sinQ κ ι hκ, cvalP_cosQ κ ι hκ]]
    have h0 : Complex.cos ((a.val (fun _ => 0) s : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hs.2
    exact comp_real (F := fun w => Complex.sin w * (Complex.cos w)⁻¹) ha ea
      (Complex.analyticAt_sin.mul (Complex.analyticAt_cos.inv h0))
      (.of_forall fun t => by simp [DExpr.val, div_eq_mul_inv])
  | cot a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    rw [show cvalP κ (.mul (cosQ ι ka) (.inv (sinQ ι ka))) =
        fun z => Complex.cos (cvalP κ ka z) * (Complex.sin (cvalP κ ka z))⁻¹ from
      funext fun z => by simp only [cvalP, cvalP_sinQ κ ι hκ, cvalP_cosQ κ ι hκ]]
    have h0 : Complex.sin ((a.val (fun _ => 0) s : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs.2
    exact comp_real (F := fun w => Complex.cos w * (Complex.sin w)⁻¹) ha ea
      (Complex.analyticAt_cos.mul (Complex.analyticAt_sin.inv h0))
      (.of_forall fun t => by simp [DExpr.val, div_eq_mul_inv])
  | sec a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    rw [show cvalP κ (.inv (cosQ ι ka)) = fun z => (Complex.cos (cvalP κ ka z))⁻¹ from
      funext fun z => by simp only [cvalP, cvalP_cosQ κ ι hκ]]
    have h0 : Complex.cos ((a.val (fun _ => 0) s : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hs.2
    exact comp_real (F := fun w => (Complex.cos w)⁻¹) ha ea (Complex.analyticAt_cos.inv h0)
      (.of_forall fun t => by simp [DExpr.val])
  | csc a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs.1
    rw [show cvalP κ (.inv (sinQ ι ka)) = fun z => (Complex.sin (cvalP κ ka z))⁻¹ from
      funext fun z => by simp only [cvalP, cvalP_sinQ κ ι hκ]]
    have h0 : Complex.sin ((a.val (fun _ => 0) s : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs.2
    exact comp_real (F := fun w => (Complex.sin w)⁻¹) ha ea (Complex.analyticAt_sin.inv h0)
      (.of_forall fun t => by simp [DExpr.val])
  | arctan a ih =>
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := ih ka hka hs
    have hc := kappa_iota κ ι hκ
    rw [show cvalP κ (atanQ ι ka) = fun z => κ ι / 2 * (Complex.log (1 - κ ι * cvalP κ ka z) -
        Complex.log (1 + κ ι * cvalP κ ka z)) from funext (cvalP_atanQ κ ι ka)]
    have hsl : ∀ (σ : ℂ) (y : ℝ), (σ = Complex.I ∨ σ = -Complex.I) → 1 + σ * (y : ℂ) ∈ Complex.slitPlane := by
      intro σ y hσ; refine Complex.mem_slitPlane_iff.2 (Or.inl ?_); rcases hσ with rfl | rfl <;> simp
    have hneg : (-κ ι = Complex.I ∨ -κ ι = -Complex.I) := by rcases hc with h | h <;> simp [h]
    have hF : AnalyticAt ℂ (fun w : ℂ => κ ι / 2 * (Complex.log (1 - κ ι * w) - Complex.log (1 + κ ι * w)))
        ((a.val (fun _ => 0) s : ℝ) : ℂ) := by
      have e1 : AnalyticAt ℂ (fun w : ℂ => Complex.log (1 - κ ι * w)) ((a.val (fun _ => 0) s : ℝ) : ℂ) := by
        have h' : (1 : ℂ) - κ ι * ((a.val (fun _ => 0) s : ℝ) : ℂ) ∈ Complex.slitPlane := by
          convert hsl (-κ ι) (a.val (fun _ => 0) s) hneg using 1; ring
        exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog (by simpa using h')
      have e2 : AnalyticAt ℂ (fun w : ℂ => Complex.log (1 + κ ι * w)) ((a.val (fun _ => 0) s : ℝ) : ℂ) :=
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).clog (by simpa using hsl _ (a.val (fun _ => 0) s) hc)
      exact analyticAt_const.mul (e1.sub e2)
    exact comp_real (F := fun w : ℂ => κ ι / 2 * (Complex.log (1 - κ ι * w) - Complex.log (1 + κ ι * w)))
      ha ea hF (.of_forall fun t => by simp only [DExpr.val]; exact atan_log_eq _ hc _)
  | _ => simp [lowerQ] at hk

end Transfer

end Risch.Analytic.QI
