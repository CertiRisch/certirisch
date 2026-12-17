import Risch.Analytic.Coverage

/-!
# ADR 0070 U4b: sin, cos, tan and arcsin are elementary (the basis of the tool's wording)

The tool's not-elementary note defines "elementary" as built from `x`, constants (complex too), field
operations, algebraic functions, `exp`, `log`, **sin, cos, tan and their inverses** (ADR 0070 §14.5, the
lead, 2026-12-16). The trig part of that sentence is true for the theorem's reading (germs over `ℂ(z)`,
ADR 0068's `AC1.ElementaryOn`, built on ADR 0040's `IsElementaryGerm`) only because complex constants are
allowed. This file proves it, so that the wording rests on a theorem:

* `elementaryOn_sin`, `elementaryOn_cos` on `ℝ`; `elementaryOn_tan` on `(−π/2, π/2)`: each germ lies in
  `ℂ(z)(e^{iz})`, a one-step exp tower (`e^{iz}`'s log-derivative is `(i·z)′`).
* `elementaryOn_arcsin`: `−i·log(i·z + √(1 − z²))` is elementary on `(−1, 1)` (tower: `√(1 − z²)`, algebraic;
  then a log step) and has derivative `1/√(1 − z²)` there; it is `0` at `0`, so it is `arcsin` on `(−1, 1)`.
  `arctan` is the library's positive control `AC1.elementaryOn_arctan`; `arccos = π/2 − arcsin`.

Negative controls (rule 9; the definition is not vacuous): `X_not_elemOver_bot` (over the constants alone,
`z` itself is not elementary) and `AC1.gaussian_not_elementaryOn` (`e^{−z²}` has no elementary antiderivative
on any set), restated below.
-/

open scoped Differential Topology
open Filter

noncomputable section

namespace Risch.Analytic.Adr70Elem

open Risch Risch.Analytic Risch.Analytic.AC1

/-! ## `e^{iz}` and the one-step tower `ℂ(z)(e^{iz})` -/

/-- `e^{iz}`. -/
def eiF (z : ℂ) : ℂ := Complex.exp (Complex.I * z)

theorem eiF_analytic (z₀ : ℂ) : AnalyticAt ℂ eiF z₀ := by unfold eiF; fun_prop

/-- The germ of `e^{iz}` at `z₀`. -/
def eiG (z₀ : ℂ) : M z₀ := mk z₀ eiF (eiF_analytic z₀).meromorphicAt

theorem eiG_ne_zero (z₀ : ℂ) : eiG z₀ ≠ 0 := mk_ne_zero z₀ (eiF_analytic z₀) (Complex.exp_ne_zero _)

theorem eiF_hasDerivAt (z : ℂ) : HasDerivAt eiF (Complex.I * eiF z) z := by
  have h := ((hasDerivAt_id z).const_mul Complex.I).cexp
  simp only [id, mul_one] at h
  unfold eiF; rw [mul_comm]; exact h

theorem eiG_deriv (z₀ : ℂ) : (eiG z₀)′ = algebraMap ℂ (M z₀) Complex.I * eiG z₀ := by
  rw [eiG, deriv_mk]
  show _ = mk z₀ (fun _ => Complex.I) (MeromorphicAt.const _ _) * _
  rw [mk_mul, mk_eq_mk]
  exact Filter.Eventually.of_forall fun z => (eiF_hasDerivAt z).deriv

/-- Every germ in `ℂ(z)(e^{iz})` is elementary. -/
theorem elem_of_mem_ei {z₀ : ℂ} {g : M z₀}
    (hg : g ∈ IntermediateField.adjoin (ratZ z₀) (Set.range ![eiG z₀])) : IsElementaryGerm z₀ g := by
  refine ⟨1, ![eiG z₀], fun i => ?_, hg⟩
  fin_cases i
  have hu : algebraMap ℂ (M z₀) Complex.I * X z₀ ∈ ratZ z₀ :=
    mul_mem ((ratZ z₀).algebraMap_mem _) (X_mem_ratZ z₀)
  refine Or.inr (Or.inr ⟨eiG_ne_zero z₀, ⟨_, IntermediateField.algebraMap_mem _ (⟨_, hu⟩ : ↥(ratZ z₀))⟩, ?_⟩)
  show (eiG z₀)′ / eiG z₀ = (algebraMap ℂ (M z₀) Complex.I * X z₀)′
  rw [eiG_deriv, mul_div_cancel_right₀ _ (eiG_ne_zero z₀), Derivation.leibniz, const_deriv, X_deriv]
  simp

theorem ei_mem (z₀ : ℂ) : eiG z₀ ∈ IntermediateField.adjoin (ratZ z₀) (Set.range ![eiG z₀]) :=
  IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩

theorem const_mem_ei (z₀ c : ℂ) :
    algebraMap ℂ (M z₀) c ∈ IntermediateField.adjoin (ratZ z₀) (Set.range ![eiG z₀]) :=
  IntermediateField.algebraMap_mem _ (⟨_, (ratZ z₀).algebraMap_mem c⟩ : ↥(ratZ z₀))

theorem eiG_inv (z₀ : ℂ) : (eiG z₀)⁻¹ = mk z₀ eiF⁻¹ (eiF_analytic z₀).meromorphicAt.inv :=
  mk_inv z₀ (eiF_analytic z₀) (Complex.exp_ne_zero _)

theorem exp_neg_eq (z : ℂ) : (eiF z)⁻¹ = Complex.exp (-(Complex.I * z)) := by
  rw [eiF, Complex.exp_neg]

/-! ## sin, cos, tan -/

theorem sin_germ (z₀ : ℂ) : mk z₀ Complex.sin Complex.analyticAt_sin.meromorphicAt =
    (eiG z₀ - (eiG z₀)⁻¹) * algebraMap ℂ (M z₀) (1 / (2 * Complex.I)) := by
  rw [eiG_inv, eiG, sub_eq_add_neg, mk_neg, mk_add]
  show _ = mk z₀ _ _ * mk z₀ (fun _ => _) (MeromorphicAt.const _ _)
  rw [mk_mul, mk_eq_mk]
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, eiF, Complex.sin, neg_mul,
    mul_comm z Complex.I, Complex.exp_neg, one_div, mul_inv, Complex.inv_I]
  ring

theorem cos_germ (z₀ : ℂ) : mk z₀ Complex.cos Complex.analyticAt_cos.meromorphicAt =
    (eiG z₀ + (eiG z₀)⁻¹) * algebraMap ℂ (M z₀) (1 / 2) := by
  rw [eiG_inv, eiG, mk_add]
  show _ = mk z₀ _ _ * mk z₀ (fun _ => _) (MeromorphicAt.const _ _)
  rw [mk_mul, mk_eq_mk]
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, eiF, Complex.cos, neg_mul,
    mul_comm z Complex.I, Complex.exp_neg]
  ring

theorem sin_mem (z₀ : ℂ) : mk z₀ Complex.sin Complex.analyticAt_sin.meromorphicAt ∈
    IntermediateField.adjoin (ratZ z₀) (Set.range ![eiG z₀]) := by
  rw [sin_germ]
  exact mul_mem (sub_mem (ei_mem z₀) (inv_mem (ei_mem z₀))) (const_mem_ei z₀ _)

theorem cos_mem (z₀ : ℂ) : mk z₀ Complex.cos Complex.analyticAt_cos.meromorphicAt ∈
    IntermediateField.adjoin (ratZ z₀) (Set.range ![eiG z₀]) := by
  rw [cos_germ]
  exact mul_mem (add_mem (ei_mem z₀) (inv_mem (ei_mem z₀))) (const_mem_ei z₀ _)

/-- **sin is elementary** on `ℝ` (indeed at every complex point). -/
theorem elementaryOn_sin : ElementaryOn Set.univ Complex.sin := fun s _ =>
  ⟨Complex.analyticAt_sin, elem_of_mem_ei (sin_mem (s : ℂ))⟩

/-- **cos is elementary** on `ℝ`. -/
theorem elementaryOn_cos : ElementaryOn Set.univ Complex.cos := fun s _ =>
  ⟨Complex.analyticAt_cos, elem_of_mem_ei (cos_mem (s : ℂ))⟩

theorem cos_ne_zero_of_mem {s : ℝ} (hs : s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Complex.cos (s : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_cos]
  exact_mod_cast (Real.cos_pos_of_mem_Ioo hs).ne'

/-- **tan is elementary** on `(−π/2, π/2)`. -/
theorem elementaryOn_tan : ElementaryOn (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Complex.tan := by
  intro s hs
  have hc := cos_ne_zero_of_mem hs
  have ha : AnalyticAt ℂ (fun z => Complex.sin z * (Complex.cos z)⁻¹) s :=
    Complex.analyticAt_sin.mul (Complex.analyticAt_cos.inv hc)
  have heq : Complex.tan = fun z => Complex.sin z * (Complex.cos z)⁻¹ := by
    funext z; rw [Complex.tan, div_eq_mul_inv]
  rw [heq]
  refine ⟨ha, elem_of_mem_ei ?_⟩
  have : mk (s : ℂ) (fun z => Complex.sin z * (Complex.cos z)⁻¹) ha.meromorphicAt =
      mk (s : ℂ) Complex.sin Complex.analyticAt_sin.meromorphicAt *
        (mk (s : ℂ) Complex.cos Complex.analyticAt_cos.meromorphicAt)⁻¹ := by
    rw [mk_inv (s : ℂ) Complex.analyticAt_cos hc, mk_mul]; rfl
  rw [this]
  exact mul_mem (sin_mem _) (inv_mem (cos_mem _))

/-! ## arcsin -/

/-- `√(1 − z²)`, principal branch. -/
def sqF (z : ℂ) : ℂ := Complex.exp (Complex.log (1 - z ^ 2) * (1 / 2))

/-- `i·z + √(1 − z²)`. -/
def uF (z : ℂ) : ℂ := Complex.I * z + sqF z

/-- `arcsin z = −i·log(i·z + √(1 − z²))`. -/
def asinF (z : ℂ) : ℂ := -Complex.I * Complex.log (uF z)

theorem one_sub_sq_slit {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : 1 - (s : ℂ) ^ 2 ∈ Complex.slitPlane := by
  left
  have : (1 - (s : ℂ) ^ 2).re = 1 - s ^ 2 := by simp [sq]
  rw [this]
  nlinarith [hs.1, hs.2]

theorem near_slit {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (s : ℂ), 1 - z ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun z : ℂ => 1 - z ^ 2) s by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (one_sub_sq_slit hs))

theorem sqF_analytic {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : AnalyticAt ℂ sqF s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 - z ^ 2) s := by fun_prop
  exact ((h1.clog (one_sub_sq_slit hs)).mul analyticAt_const).cexp

theorem sqF_sq {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) : sqF z ^ 2 = 1 - z ^ 2 := by
  simp only [sqF]
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 - z ^ 2) * (1 / 2)) =
    Complex.log (1 - z ^ 2) by ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem sqF_ne (z : ℂ) : sqF z ≠ 0 := Complex.exp_ne_zero _

/-- On `(−1, 1)`, `i·s + √(1 − s²)` has positive real part, so lies in the slit plane. -/
theorem uF_slit {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : uF s ∈ Complex.slitPlane := by
  left
  have h1 : (1 - (s : ℂ) ^ 2) = ((1 - s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpos : (0 : ℝ) < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq : sqF s = ((Real.exp (Real.log (1 - s ^ 2) * (1 / 2)) : ℝ) : ℂ) := by
    rw [sqF, h1, ← Complex.ofReal_log hpos.le]; push_cast; rfl
  have h0 : (Complex.I * (s : ℂ)).re = 0 := by simp
  show 0 < (Complex.I * (s : ℂ) + sqF s).re
  rw [hsq, Complex.add_re, Complex.ofReal_re, h0, zero_add]
  exact Real.exp_pos _

theorem uF_analytic {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : AnalyticAt ℂ uF s :=
  (analyticAt_const.mul analyticAt_id).add (sqF_analytic hs)

theorem logu_analytic {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    AnalyticAt ℂ (fun z => Complex.log (uF z)) s :=
  (uF_analytic hs).clog (uF_slit hs)

theorem asinF_analytic {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : AnalyticAt ℂ asinF s :=
  analyticAt_const.mul (logu_analytic hs)

theorem near_uF_slit {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (s : ℂ), uF z ∈ Complex.slitPlane :=
  (uF_analytic hs).continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (uF_slit hs))

theorem sqF_hasDerivAt {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt sqF (-z / sqF z) z := by
  have h1 : HasDerivAt (fun z : ℂ => 1 - z ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have h2 := ((h1.clog hz).mul_const (1 / 2 : ℂ)).cexp
  convert h2 using 1
  · rfl
  rw [show Complex.exp (Complex.log (1 - z ^ 2) * (1 / 2)) = sqF z from rfl, ← sqF_sq hz]
  have := sqF_ne z
  field_simp

theorem uF_hasDerivAt {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt uF (Complex.I + -z / sqF z) z := by
  have h := ((hasDerivAt_id z).const_mul Complex.I).add (sqF_hasDerivAt hz)
  convert h using 1
  · funext y; simp [uF]
  · ring

/-- `asinF′ = 1/√(1 − z²)` wherever `1 − z²` and `uF z` lie in the slit plane. -/
theorem asinF_hasDerivAt {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) (hu : uF z ∈ Complex.slitPlane) :
    HasDerivAt asinF (1 / sqF z) z := by
  have h := ((uF_hasDerivAt hz).clog hu).const_mul (-Complex.I)
  convert h using 1
  · rfl
  have hs := sqF_ne z
  have hu0 := Complex.slitPlane_ne_zero hu
  have e : uF z = Complex.I * z + sqF z := rfl
  rw [e] at hu0 ⊢
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The germ of `log u` has derivative `logDeriv` of `u`'s germ (`u` analytic, in the slit plane near `s`). -/
theorem logu_deriv {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (mk (s : ℂ) _ (logu_analytic hs).meromorphicAt)′ =
      Differential.logDeriv (mk (s : ℂ) uF (uF_analytic hs).meromorphicAt) := by
  have hu0 : uF s ≠ 0 := Complex.slitPlane_ne_zero (uF_slit hs)
  rw [Differential.logDeriv, deriv_mk, deriv_mk, div_eq_mul_inv,
    mk_inv (s : ℂ) (uF_analytic hs) hu0, mk_mul, mk_eq_mk]
  refine (((near_slit hs).and (near_uF_slit hs)).filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, ((uF_hasDerivAt hz.1).clog hz.2).deriv,
    (uF_hasDerivAt hz.1).deriv, div_eq_mul_inv]

/-- **arcsin is elementary** on `(−1, 1)`, and is an antiderivative of `1/√(1 − z²)` there. -/
theorem elementaryOn_arcsin :
    ElementaryOn (Set.Ioo (-1) 1) asinF ∧
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (t : ℂ), deriv asinF z = 1 / sqF z := by
  refine ⟨fun s hs => ⟨asinF_analytic hs, ?_⟩, fun t ht =>
    ((near_slit ht).and (near_uF_slit ht)).mono fun z hz => (asinF_hasDerivAt hz.1 hz.2).deriv⟩
  set S := mk (s : ℂ) sqF (sqF_analytic hs).meromorphicAt
  set L := mk (s : ℂ) _ (logu_analytic hs).meromorphicAt
  set U := mk (s : ℂ) uF (uF_analytic hs).meromorphicAt
  have hS2 : S ^ 2 ∈ ratZ (s : ℂ) := by
    have : S ^ 2 = 1 - X (s : ℂ) ^ 2 := by
      rw [mk_pow, X, mk_pow, mk_one, sub_eq_add_neg, mk_neg, mk_add, mk_eq_mk]
      exact ((near_slit hs).filter_mono nhdsWithin_le_nhds).mono fun z hz => by
        simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, id]; rw [sqF_sq hz]; ring
    rw [this]
    exact sub_mem (one_mem _) (pow_mem (X_mem_ratZ _) 2)
  have hU : U = algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ) + S := by
    show _ = mk (s : ℂ) (fun _ => Complex.I) (MeromorphicAt.const _ _) * mk (s : ℂ) id _ + S
    rw [mk_mul, mk_add]; rfl
  have hU0 : U ≠ 0 := mk_ne_zero _ (uF_analytic hs) (Complex.slitPlane_ne_zero (uF_slit hs))
  have hasin : mk (s : ℂ) asinF (asinF_analytic hs).meromorphicAt =
      algebraMap ℂ (M (s : ℂ)) (-Complex.I) * L := by
    show _ = mk (s : ℂ) (fun _ => -Complex.I) (MeromorphicAt.const _ _) * L
    rw [mk_mul]; rfl
  rw [hasin]
  refine ⟨2, ![S, L], fun i => ?_, ?_⟩
  · fin_cases i
    · -- `S` is algebraic: `S² ∈ ℂ(z)`
      let F := IntermediateField.adjoin (↥(ratZ (s : ℂ))) ((![S, L] : Fin 2 → M (s : ℂ)) '' Set.Iio 0)
      let c : F := ⟨S ^ 2, IntermediateField.algebraMap_mem F (⟨S ^ 2, hS2⟩ : ↥(ratZ (s : ℂ)))⟩
      refine Or.inl ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.X_pow_sub_C_ne_zero (by norm_num) c, ?_⟩
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      show S ^ 2 - S ^ 2 = 0
      rw [sub_self]
    · -- `L = log U` with `U = i·z + S ∈ ℂ(z)(S)`
      have hSm : S ∈ IntermediateField.adjoin (↥(ratZ (s : ℂ)))
          ((![S, L] : Fin 2 → M (s : ℂ)) '' Set.Iio 1) :=
        IntermediateField.subset_adjoin _ _ ⟨0, by simp, rfl⟩
      have hIX : algebraMap ℂ (M (s : ℂ)) Complex.I * X (s : ℂ) ∈ ratZ (s : ℂ) :=
        mul_mem ((ratZ _).algebraMap_mem _) (X_mem_ratZ _)
      have hUm : U ∈ IntermediateField.adjoin (↥(ratZ (s : ℂ)))
          ((![S, L] : Fin 2 → M (s : ℂ)) '' Set.Iio 1) := by
        rw [hU]
        exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hIX⟩ : ↥(ratZ (s : ℂ)))) hSm
      refine Or.inr (Or.inl ⟨⟨U, hUm⟩, fun h => hU0 (congrArg Subtype.val h), ?_⟩)
      exact logu_deriv hs
  · exact mul_mem (IntermediateField.algebraMap_mem _
      (⟨_, (ratZ (s : ℂ)).algebraMap_mem (-Complex.I)⟩ : ↥(ratZ (s : ℂ))))
      (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)

/-- `asinF 0 = 0`, so with the same derivative it agrees with `arcsin` on `(−1, 1)`. -/
theorem asinF_zero : asinF 0 = 0 := by
  simp [asinF, uF, sqF]

/-! ## Negative controls (restated): the definition is not vacuous -/

/-- Over the constants alone, `z` is not elementary. -/
example (z₀ : ℂ) : ¬ ElemOver z₀ ⊥ (X z₀) := X_not_elemOver_bot z₀

end Risch.Analytic.Adr70Elem
