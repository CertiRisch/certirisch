import Risch.Analytic.QI.Adm
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# ADR 0076 §13: arctan as input to the ℚ(i) route

QI-D1/D2/D8's `arctan` cases, sanity guards, and the machine-checked reason for `AdmQ`'s `val0` condition: for
`arctan(x + 1)` the log `log(1 − ι(x + 1))` has no admissible germ at `0`, since its imaginary part there is `∓π/4`,
irrational (`Cset`'s `u 0 = β` with `β : ℚ`). The "drop the `val0` condition" mutant must fail on it.
-/

set_option autoImplicit false

namespace Adr76Arctan

open Risch Risch.M2I Risch.Printed Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.Analytic.AC3
  Risch.Analytic.A6b Topology Filter

/-! ## The definitions' arctan cases -/

example : InQI (.arctan .x) = true := rfl
example : InQI (.arctan .pi) = false := rfl
example (ι : KI) (a : DExpr) : lowerQ ι (.arctan a) = (lowerQ ι a).map (atanQ ι) := by
  simp [lowerQ]; cases lowerQ ι a <;> rfl
example : val0 (.arctan .x) = some 0 := rfl
#guard (val0 (.arctan (.add .x (.rat 1)))).isNone
#guard AdmQ (.arctan .x)
#guard AdmQ (.mul .x (.arctan .x))
#guard AdmQ (.sin (.mul (.rat 4) (.arctan .x)))      -- val0 (4·arctan x) = 0: still admissible
#guard AdmQ (.exp (.arctan .x))
-- the val0 condition (ADR 0076 §13): an argument with a nonzero or no value at 0 is not admissible
#guard !AdmQ (.arctan (.add .x (.rat 1)))
#guard !AdmQ (.mul (.exp (.mul (.rat 3) .x)) (.arctan (.exp .x)))
#guard !AdmQ (.arctan (.log .x))

/-! ## Why: `arctan(x + 1)`'s log has no germ in `Cset 0` -/

/-- `Im log(1 + i) = π/4`, from `atan_log_eq` at `1` and `log_conj`. -/
theorem im_log_one_add_I : (Complex.log (1 + Complex.I)).im = Real.pi / 4 := by
  have h := atan_log_eq Complex.I (Or.inl rfl) 1
  rw [Real.arctan_one] at h
  have hc : (1 : ℂ) - Complex.I * ((1 : ℝ) : ℂ) = (starRingEnd ℂ) (1 + Complex.I * ((1 : ℝ) : ℂ)) := by
    simp [map_add, Complex.conj_I]; ring
  have harg : (1 + Complex.I * ((1 : ℝ) : ℂ)).arg ≠ Real.pi := by
    intro h'
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (1 + Complex.I * ((1 : ℝ) : ℂ)).re by simp))
    rw [h', abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  rw [hc, Complex.log_conj _ harg] at h
  have := congrArg Complex.re h
  simp [Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im] at this
  linarith

theorem im_log_one_sub_I : (Complex.log (1 - Complex.I)).im = -(Real.pi / 4) := by
  have harg : (1 + Complex.I).arg ≠ Real.pi := by
    intro h'
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (1 + Complex.I).re by simp))
    rw [h', abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  have : (1 : ℂ) - Complex.I = (starRingEnd ℂ) (1 + Complex.I) := by simp [map_add, Complex.conj_I]; ring
  rw [this, Complex.log_conj _ harg, Complex.conj_im, im_log_one_add_I]

/-- **The counterexample.** For either embedding, the log `log(1 − ι(x + 1))` that `arctan(x + 1)` lowers to fails
`GoodSub` (`KHypsκ`'s log condition for `acDom 0`): its principal log's germ is not in `Cset 0`. -/
theorem arctan_x_add_one_not_good (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) :
    ¬ GoodSub κ 0 (.log (.add (.cst 1) (.neg (.mul (.cst ιI) (.add .x (.cst 1)))))) := by
  rintro ⟨han, hsl, hC⟩
  have h := (analyticAt_clog hsl).comp han
  obtain ⟨f, hf, u, ⟨-, β, hβ⟩, hfu, hmk⟩ := hC h
  have e := eq_nhds_of_mk hf h hmk.symm
  have h0 : (f ((0 : ℝ) : ℂ)).im = u 0 := by simpa using hfu.self_of_nhds
  have h1 : f ((0 : ℝ) : ℂ) = Complex.log (1 - κ ιI) := by
    rw [e.self_of_nhds]; simp [cvalP]; ring_nf
  rw [h1, hβ] at h0
  rcases kappa_iota κ ιI hκ with hi | hi <;> rw [hi] at h0
  · rw [im_log_one_sub_I] at h0
    exact irrational_pi ⟨-4 * β, by push_cast; linarith⟩
  · rw [sub_neg_eq_add, im_log_one_add_I] at h0
    exact irrational_pi ⟨4 * β, by push_cast; linarith⟩

/-- … while `arctan x`'s logs meet it (`val0 x = some 0`; `good_log_one_add`). -/
example (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) :
    GoodSub κ s (.log (.add (.cst 1) (.neg (.mul (.cst ιI) .x)))) := by
  have hc := kappa_iota κ ιI hκ
  have hneg : (-κ ιI = Complex.I ∨ -κ ιI = -Complex.I) := by rcases hc with h | h <;> simp [h]
  exact good_log_one_add κ s (-κ ιI) hneg .x id (fun _ => analyticAt_id) rfl analyticAt_id
    (.of_forall fun t => by simp [cvalP]) _ (fun z => by simp only [cvalP, map_one]; ring)

end Adr76Arctan
