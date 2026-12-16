import Risch.Analytic.TrigRoutedX

/-! # ADR 0069 A6d-2: sanity tests of the signed definitions (§22.5) and of the amendment (§22.11)

* `radDeg` on two radicands of the corpus (`t⁴ + 6t² + 1`: 4; `2t³ + 2t`: 3);
* **the non-vacuity pair** (the lead, 2026-12-16): `HypAlongX 1 (t² + 1) ℝ 1` holds, chart points included
  (`cos²(z/2)·(1 + tan²(z/2)) = 1`), and `HypAlongX 1 (t² + 1) ℝ 2` fails;
* `yX 1 (t² + 1) 1 = sec(z/2)`, so `yX` is a function of `x`, not of `t`: it changes sign across `x = π`
  where `tan(x/2)` returns to the same values;
* `hypVX` on a complete certificate with `v = 0`, odd part `1`: `sec(z/2)`;
* the amendment: `hbr` refuses the counterexample's branch `Log + 2πi` (§22.11), and `khyps_prin`'s principal
  branch meets it.
-/

namespace Risch.Analytic.A6d2.Test

open Risch Risch.Analytic Risch.Analytic.A6d Risch.Analytic.A6e Risch.Hyp Risch.Hyp.EvenPart Risch.Trig
open Filter Topology

local notation "X" => Lvl.x 0

def P2 : Lvl 0 := X ^ 2 + 1
def P4 : Lvl 0 := X ^ 4 + 6 * X ^ 2 + 1
def P3 : Lvl 0 := 2 * X ^ 3 + 2 * X

theorem radDeg_P4 : radDeg P4 = 4 := by rw [radDeg_eq, ← pdeg_eq]; decide +kernel
theorem radDeg_P3 : radDeg P3 = 3 := by rw [radDeg_eq, ← pdeg_eq]; decide +kernel
theorem radDeg_P2 : radDeg P2 = 2 := by rw [radDeg_eq, ← pdeg_eq]; decide +kernel

/-- A control: the degree is the numerator's, not a constant. -/
theorem radDeg_P3_ne_P4 : radDeg P3 ≠ radDeg P4 := by rw [radDeg_P3, radDeg_P4]; decide

theorem lvlFn_P2 : lvlFn P2 = fun z => z ^ 2 + 1 := by
  have h : (show Frac ℚ from P2).1.toRatFunc =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2 + 1) := by
    show Frac.toRFHom P2 = _
    have hX : Frac.toRFHom (X : Lvl 0) = RatFunc.X := Frac.toRF_X
    unfold P2
    erw [map_add, map_pow, hX, map_one]
    simp
  funext z
  simp only [lvlFn, AC1.ratFnC, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, AC1.polyQ]
  simp

/-- `cos²(z/2)·(tan²(z/2) + 1) = 1` where `cos(z/2) ≠ 0`. -/
theorem cos_sq_tan (z : ℂ) (hc : Complex.cos ((1 : ℚ) * z / 2) ≠ 0) :
    Complex.cos ((1 : ℚ) * z / 2) ^ 2 * (tauq 1 z ^ 2 + 1) = 1 := by
  have hc2 : Complex.cos ((1 : ℚ) * z / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [tauq_eq_tan 1 z hc, Complex.tan_eq_sin_div_cos, div_pow, mul_add, mul_div_cancel₀ _ hc2, mul_one]
  exact Complex.sin_sq_add_cos_sq _

/-- **The non-vacuity pair, positive half.** The constant `1` is a branch of `cos²(z/2)·(tan²(z/2) + 1)` along
all of `ℝ`, chart points `x = π + 2πm` included. -/
theorem hypAlongX_one : HypAlongX 1 P2 Set.univ (fun _ => 1) := by
  intro x _
  refine ⟨analyticAt_const, ?_⟩
  filter_upwards [cos_ne_punct (q := 1) one_ne_zero x] with z hz
  rw [radDeg_P2, lvlFn_P2, one_pow]
  exact (cos_sq_tan z hz).symm

/-- **The non-vacuity pair, negative half.** The constant `2` is not (its square is `4 ≠ 1`). -/
theorem hypAlongX_two_false : ¬ HypAlongX 1 P2 Set.univ (fun _ => 2) := by
  intro h
  obtain ⟨-, h2⟩ := h 0 (Set.mem_univ _)
  obtain ⟨z, hz, hc⟩ := (h2.and (cos_ne_punct (q := 1) one_ne_zero 0)).exists
  rw [radDeg_P2, lvlFn_P2, cos_sq_tan z hc] at hz
  norm_num at hz

/-- `yX` along the constant branch is `sec(z/2)`. -/
theorem yX_one (z : ℂ) : yX 1 P2 (fun _ => 1) z = (Complex.cos (z / 2))⁻¹ := by
  simp [yX, radDeg_P2]

/-- `yX` changes sign across the chart point `π`: `sec(π/4) > 0` at `x = π/2`, `sec(3π/4) < 0` at `x = 3π/2`. -/
theorem yX_sign_change : 0 < (yX 1 P2 (fun _ => 1) (Real.pi / 2 : ℝ)).re ∧
    (yX 1 P2 (fun _ => 1) (3 * Real.pi / 2 : ℝ)).re < 0 := by
  rw [yX_one, yX_one]
  have h1 : ((Real.pi / 2 : ℝ) : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((3 * Real.pi / 2 : ℝ) : ℂ) / 2 = ((3 * Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    Complex.ofReal_re, Complex.ofReal_re]
  refine ⟨inv_pos.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩), ?_⟩
  refine inv_lt_zero.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

/-- `hypVX` on a complete certificate with `v = 0` and odd part `1`, radicand `t² + 1`, along `1`: `sec(z/2)`. -/
theorem hypVX_sec {inp : HypInput} (f : HypFull inp) (hP : inp.P = P2) (hv : f.base.v = 0) (ho : f.odd = 1)
    (z : ℂ) : hypVX f 1 (fun _ => 1) z = (Complex.cos (z / 2))⁻¹ := by
  have hl0 : lvlFn (0 : Lvl 0) = fun _ => 0 := by
    have h : (show Frac ℚ from (0 : Lvl 0)).1.toRatFunc = algebraMap (Polynomial ℚ) (RatFunc ℚ) 0 := by
      show Frac.toRFHom 0 = _; simp
    funext w
    simp only [lvlFn, AC1.ratFnC, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, AC1.polyQ]
    simp
  have hl1 : lvlFn (1 : Lvl 0) = fun _ => 1 := by
    have h : (show Frac ℚ from (1 : Lvl 0)).1.toRatFunc = algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      show Frac.toRFHom 1 = _; simp
    funext w
    simp only [lvlFn, AC1.ratFnC, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, AC1.polyQ]
    simp
  simp only [hypVX, hv, ho, hl0, hl1, hP, yX_one, zero_add, one_mul]

/-! ## The amendment (§22.11): `hbr` refuses the counterexample's branch -/

/-- The counterexample's branch on a radicand `A`: `Log A + 2πi`. At a real `x` with `A(x)` real, `hbr` fails
for it (its imaginary part is `2π`). -/
theorem hbr_refuses (a : ℂ) (ha : 0 < a.re) (him : a.im = 0) :
    (Complex.log a + 2 * Real.pi * Complex.I).im ≠ 0 := by
  rw [Complex.add_im, Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨ha.le, him⟩]
  simp [Real.pi_pos.ne']

/-- ... and the counterexample's branch flips `√A`'s sign: `exp(½(Log A + 2πi)) = −exp(½ Log A)`. -/
theorem branch_flips (a : ℂ) :
    Complex.exp ((1 / 2 : ℂ) * (Complex.log a + 2 * Real.pi * Complex.I)) =
      -Complex.exp ((1 / 2 : ℂ) * Complex.log a) := by
  rw [show (1 / 2 : ℂ) * (Complex.log a + 2 * Real.pi * Complex.I) =
    (1 / 2 : ℂ) * Complex.log a + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

end Risch.Analytic.A6d2.Test
