import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Risch.Jac.Disc.Decay

/-!
# Tiny Abel, part 3: the total residue over a disc, for power-series numerators

For `W` distinguished over `ℤ_p` and `A ∈ ℚ_p⟦t⟧` of logarithmic growth
(`‖aₙ‖ ≤ C (n + 1)`), the total residue of `A dt / W` over the open unit disc is
`res W A = ∑ₙ aₙ c_n(W)`, with `c_n(W) = resP W (Xⁿ) ∈ (p)^⌊n / deg W⌋`. Over `ℤ_p` this is
`coeff_{deg W - 1}` of Mathlib's Weierstrass remainder; the sum form also covers numerators with
`ℚ_p` coefficients, such as the abelian integrals `F` (`‖Fₙ‖ ≤ n`).

Proved here:
* summability, and the bound `‖res W A‖ ≤ C · deg W` (no summability needed);
* linearity;
* the termwise law `res W (A · Q) = ∑ₙ aₙ resP W (Xⁿ Q)` for a polynomial `Q`, and from it
  - representation independence `res (W V) (A V) = res W A`,
  - `res W (A W) = 0`,
  - exactness `res (W^(m+1)) (G' W - m G W') = 0` for `G` of logarithmic growth.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Series.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

/-- `a ≤ 1`, `0 ≤ b ≤ 1` ⇒ `a·b ≤ 1` (Mathlib's `mul_le_one₀` is deprecated without replacement). -/
lemma le_one_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PS" => PowerSeries ℚ_[p]

/-- `ℤ_p[X] → ℚ_p⟦X⟧`. -/
noncomputable def psH : ℤ_[p][X] →+* PowerSeries ℚ_[p] :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom PadicInt.Coe.ringHom)

/-- A polynomial over `ℤ_p`, as a power series over `ℚ_p`. -/
noncomputable abbrev ps (Q : ℤ_[p][X]) : PS := psH Q

lemma coeff_ps (Q : ℤ_[p][X]) (n : ℕ) : PowerSeries.coeff n (ps Q) = (Q.coeff n : ℚ_[p]) := by
  simp [ps, psH, Polynomial.coeff_coe]

lemma derivative_ps (Q : ℤ_[p][X]) :
    PowerSeries.derivative (ps Q) = ps (derivative Q) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_ps, coeff_ps, coeff_derivative]
  push_cast; ring

/-- `c_n(W)`, in `ℚ_p`. -/
noncomputable def cf (W : ℤ_[p][X]) (n : ℕ) : ℚ_[p] := ((resP W (X ^ n) : ℤ_[p]) : ℚ_[p])

lemma norm_cf (W : ℤ_[p][X]) (n : ℕ) : ‖cf W n‖ = ‖resP W (X ^ n)‖ := PadicInt.norm_coe _

/-- The total residue of `A dt / W` over the disc. -/
noncomputable def res (W : ℤ_[p][X]) (A : PS) : ℚ_[p] :=
  ∑' n, PowerSeries.coeff n A * cf W n

/-- Logarithmic growth: `‖aₙ‖ ≤ C (n + 1)`. -/
def Growth (A : PS) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖PowerSeries.coeff n A‖ ≤ C * (n + 1)

/-- Integral coefficients: `‖aₙ‖ ≤ 1`. -/
def Integral (H : PS) : Prop := ∀ n, ‖PowerSeries.coeff n H‖ ≤ 1

/-! ### Bounds and summability -/

lemma norm_term_le {W : ℤ_[p][X]} (hW : Dist W) {A : PS} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ n, ‖PowerSeries.coeff n A‖ ≤ C * (n + 1)) (n : ℕ) :
    ‖PowerSeries.coeff n A * cf W n‖ ≤ C * W.natDegree := by
  rw [norm_mul, norm_cf]
  calc ‖PowerSeries.coeff n A‖ * ‖resP W (X ^ n)‖ ≤ C * (n + 1) * ‖resP W (X ^ n)‖ :=
        mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)
    _ = C * (((n : ℝ) + 1) * ‖resP W (X ^ n)‖) := by ring
    _ ≤ C * W.natDegree := mul_le_mul_of_nonneg_left (succ_mul_norm_resP_le hW n) hC

/-- The estimate: `‖res W A‖ ≤ C · deg W` when `‖aₙ‖ ≤ C (n + 1)`. -/
theorem norm_res_le {W : ℤ_[p][X]} (hW : Dist W) {A : PS} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ n, ‖PowerSeries.coeff n A‖ ≤ C * (n + 1)) : ‖res W A‖ ≤ C * W.natDegree :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    (norm_term_le hW hC hA)

lemma summable_term {W : ℤ_[p][X]} (hW : Dist W) {A : PS} (hA : Growth A) :
    Summable (fun n => PowerSeries.coeff n A * cf W n) := by
  obtain ⟨C, hC, hA⟩ := hA
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have ht := (tendsto_succ_mul_norm_resP hW).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [norm_mul, norm_cf]
  calc ‖PowerSeries.coeff n A‖ * ‖resP W (X ^ n)‖ ≤ C * (n + 1) * ‖resP W (X ^ n)‖ :=
        mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)
    _ = C * (((n : ℝ) + 1) * ‖resP W (X ^ n)‖) := by ring

/-! ### Growth and integrality -/

lemma Integral.growth {H : PS} (h : Integral H) : Growth H :=
  ⟨1, zero_le_one, fun n => (h n).trans (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)⟩

lemma Growth.add {A B : PS} (hA : Growth A) (hB : Growth B) : Growth (A + B) := by
  obtain ⟨C, hC, hA⟩ := hA; obtain ⟨D, hD, hB⟩ := hB
  refine ⟨C + D, by positivity, fun n => ?_⟩
  rw [map_add]
  calc ‖PowerSeries.coeff n A + PowerSeries.coeff n B‖ ≤ ‖PowerSeries.coeff n A‖ +
        ‖PowerSeries.coeff n B‖ := norm_add_le _ _
    _ ≤ C * (n + 1) + D * (n + 1) := add_le_add (hA n) (hB n)
    _ = (C + D) * (n + 1) := by ring

lemma Growth.neg {A : PS} (hA : Growth A) : Growth (-A) := by
  obtain ⟨C, hC, hA⟩ := hA
  exact ⟨C, hC, fun n => by rw [map_neg, norm_neg]; exact hA n⟩

lemma Growth.sub {A B : PS} (hA : Growth A) (hB : Growth B) : Growth (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma Growth.smul {A : PS} (hA : Growth A) (c : ℚ_[p]) : Growth (c • A) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨‖c‖ * C, by positivity, fun n => ?_⟩
  rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)

lemma Growth.mul_integral {A H : PS} (hA : Growth A) (hH : Integral H) : Growth (A * H) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨C, hC, fun n => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun ij hij => ?_)
  have hij : ij.1 + ij.2 = n := by simpa using hij
  rw [norm_mul]
  have hi : (ij.1 : ℝ) ≤ n := by exact_mod_cast (show ij.1 ≤ n by omega)
  calc ‖PowerSeries.coeff ij.1 A‖ * ‖PowerSeries.coeff ij.2 H‖ ≤ C * (ij.1 + 1) * 1 :=
        mul_le_mul (hA _) (hH _) (norm_nonneg _) (by positivity)
    _ ≤ C * (n + 1) := by nlinarith

lemma Integral.mul {A B : PS} (hA : Integral A) (hB : Integral B) : Integral (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun ij _ => ?_)
  rw [norm_mul]
  exact le_one_mul_le_one (hA _) (norm_nonneg _) (hB _)

lemma Integral.add {A B : PS} (hA : Integral A) (hB : Integral B) : Integral (A + B) :=
  fun n => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA n) (hB n))

lemma Integral.neg {A : PS} (hA : Integral A) : Integral (-A) :=
  fun n => by rw [map_neg, norm_neg]; exact hA n

lemma Integral.sub {A B : PS} (hA : Integral A) (hB : Integral B) : Integral (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma integral_one : Integral (1 : PS) := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

lemma Integral.pow {A : PS} (hA : Integral A) (n : ℕ) : Integral (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact integral_one
  | succ n ih => rw [pow_succ]; exact ih.mul hA

lemma integral_ps (Q : ℤ_[p][X]) : Integral (ps Q) := fun n => by
  rw [coeff_ps, PadicInt.norm_coe]; exact PadicInt.norm_le_one _

lemma Integral.smul {A : PS} (hA : Integral A) {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) : Integral (c • A) :=
  fun n => by
    rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul]; exact le_one_mul_le_one hc (norm_nonneg _) (hA n)

lemma Integral.derivative {A : PS} (hA : Integral A) : Integral (PowerSeries.derivative A) :=
  fun n => by
    rw [PowerSeries.coeff_derivative, norm_mul]
    exact le_one_mul_le_one (hA _) (norm_nonneg _) (by exact_mod_cast
      (IsUltrametricDist.norm_natCast_le_one ℚ_[p] (n + 1)))

lemma Growth.derivative {A : PS} (hA : Growth A) : Growth (PowerSeries.derivative A) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  rw [PowerSeries.coeff_derivative, norm_mul]
  have h1 : ‖((n : ℚ_[p]) + 1)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[p] (n + 1)
  have h2 := hA (n + 1)
  push_cast at h2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ‖PowerSeries.coeff (n + 1) A‖ * ‖((n : ℚ_[p]) + 1)‖ ≤ C * (n + 1 + 1) * 1 :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ ≤ 2 * C * (n + 1) := by nlinarith

lemma Growth.X_pow_mul {A : PS} (hA : Growth A) (k : ℕ) : Growth (PowerSeries.X ^ k * A) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨C, hC, fun n => ?_⟩
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    linarith
  · rw [norm_zero]; positivity

/-- `‖(n : ℚ_p)‖ ≥ 1 / n`. -/
lemma one_le_norm_natCast_mul (n : ℕ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℚ_[p])‖ * n := by
  have h1 : ‖(n : ℚ_[p])‖ = padicNorm p n := by
    have := Padic.eq_padicNorm (p := p) (n : ℚ); push_cast at this; exact this
  have hv : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
  rw [h1, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), padicValRat.of_nat]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [zpow_neg, zpow_natCast]
  push_cast
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hv

/-- An integral of an integral differential has logarithmic growth: `‖Fₙ‖ ≤ n` for `n ≥ 1`. -/
lemma growth_of_derivative {F ω : PS} (hω : Integral ω) (hF : PowerSeries.derivative F = ω) :
    Growth F := by
  refine ⟨max ‖PowerSeries.coeff 0 F‖ 1, by positivity, fun n => ?_⟩
  rcases n with _ | n
  · simp
  have h := hω n
  rw [← hF, PowerSeries.coeff_derivative, norm_mul] at h
  have h2 := one_le_norm_natCast_mul (p := p) (n + 1) (Nat.succ_ne_zero n)
  push_cast at h2 ⊢
  have hpos : 0 < ‖((n : ℚ_[p]) + 1)‖ := by
    rcases (norm_nonneg ((n : ℚ_[p]) + 1)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h2; exact absurd h2 (by norm_num)
  have h3 : ‖PowerSeries.coeff (n + 1) F‖ ≤ (n : ℝ) + 1 := by
    have : ‖PowerSeries.coeff (n + 1) F‖ * 1 ≤ ‖PowerSeries.coeff (n + 1) F‖ *
        (‖((n : ℚ_[p]) + 1)‖ * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    nlinarith
  have h4 : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + 1 := by linarith
  calc ‖PowerSeries.coeff (n + 1) F‖ ≤ 1 * ((n : ℝ) + 1 + 1) := by linarith
    _ ≤ max ‖PowerSeries.coeff 0 F‖ 1 * ((n : ℝ) + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Linearity -/

lemma res_add {W : ℤ_[p][X]} (hW : Dist W) {A B : PS} (hA : Growth A) (hB : Growth B) :
    res W (A + B) = res W A + res W B := by
  simp only [res, map_add, add_mul]
  exact Summable.tsum_add (summable_term hW hA) (summable_term hW hB)

lemma res_neg (W : ℤ_[p][X]) (A : PS) : res W (-A) = -res W A := by
  simp only [res, map_neg, neg_mul, tsum_neg]

lemma res_sub {W : ℤ_[p][X]} (hW : Dist W) {A B : PS} (hA : Growth A) (hB : Growth B) :
    res W (A - B) = res W A - res W B := by
  rw [sub_eq_add_neg, res_add hW hA hB.neg, res_neg, sub_eq_add_neg]

lemma res_smul (W : ℤ_[p][X]) (c : ℚ_[p]) (A : PS) : res W (c • A) = c * res W A := by
  simp only [res, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma res_sum {W : ℤ_[p][X]} (hW : Dist W) {ι : Type*} (s : Finset ι) (A : ι → PS)
    (hA : ∀ i ∈ s, Growth (A i)) : res W (∑ i ∈ s, A i) = ∑ i ∈ s, res W (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add hW (hA a (by simp)), ih]
    · exact fun i hi => hA i (by simp [hi])
    · -- growth of a finite sum
      have : ∀ t : Finset ι, (∀ i ∈ t, Growth (A i)) → Growth (∑ i ∈ t, A i) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simpa using (integral_one (p := p)).growth.sub (integral_one (p := p)).growth
        | insert b t hb ih' =>
          rw [Finset.sum_insert hb]
          exact (ht b (by simp)).add (ih' (fun i hi => ht i (by simp [hi])))
      exact this s (fun i hi => hA i (by simp [hi]))

/-! ### The termwise law -/

lemma res_X_pow_mul {W : ℤ_[p][X]} (hW : Dist W) {A : PS} (hA : Growth A) (k : ℕ) :
    Summable (fun n => PowerSeries.coeff n A * cf W (n + k)) ∧
      res W (PowerSeries.X ^ k * A) = ∑' n, PowerSeries.coeff n A * cf W (n + k) := by
  have hs := summable_term hW (hA.X_pow_mul k)
  have hshift : ∀ n, PowerSeries.coeff (n + k) (PowerSeries.X ^ k * A) * cf W (n + k) =
      PowerSeries.coeff n A * cf W (n + k) := by
    intro n; rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel]
  refine ⟨by simpa only [hshift] using (summable_nat_add_iff k).mpr hs, ?_⟩
  rw [res, ← Summable.sum_add_tsum_nat_add k hs, Finset.sum_eq_zero, zero_add]
  · exact tsum_congr hshift
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), zero_mul]

lemma ps_monomial (k : ℕ) (c : ℤ_[p]) :
    ps (monomial k c) = (c : ℚ_[p]) • PowerSeries.X ^ k := by
  ext n
  rw [coeff_ps, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, coeff_monomial, smul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The termwise law: `res W (A · Q) = ∑ₙ aₙ resP W (Xⁿ Q)`. -/
theorem res_mul_ps {W : ℤ_[p][X]} (hW : Dist W) {A : PS} (hA : Growth A) (Q : ℤ_[p][X]) :
    Summable (fun n => PowerSeries.coeff n A * ((resP W (X ^ n * Q) : ℤ_[p]) : ℚ_[p])) ∧
      res W (A * ps Q) = ∑' n, PowerSeries.coeff n A * ((resP W (X ^ n * Q) : ℤ_[p]) : ℚ_[p]) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ =>
    have hs : ∀ n, PowerSeries.coeff n A * ((resP W (X ^ n * (Q₁ + Q₂)) : ℤ_[p]) : ℚ_[p]) =
        PowerSeries.coeff n A * ((resP W (X ^ n * Q₁) : ℤ_[p]) : ℚ_[p]) +
          PowerSeries.coeff n A * ((resP W (X ^ n * Q₂) : ℤ_[p]) : ℚ_[p]) := by
      intro n; rw [mul_add, resP_add, PadicInt.coe_add, mul_add]
    refine ⟨by simpa only [hs] using h₁.1.add h₂.1, ?_⟩
    rw [show ps (Q₁ + Q₂) = ps Q₁ + ps Q₂ from map_add psH _ _, mul_add, res_add hW (hA.mul_integral (integral_ps _))
      (hA.mul_integral (integral_ps _)), h₁.2, h₂.2, ← Summable.tsum_add h₁.1 h₂.1]
    exact tsum_congr (fun n => (hs n).symm)
  | monomial k c =>
    obtain ⟨hs, hr⟩ := res_X_pow_mul hW hA k
    have hterm : ∀ n, PowerSeries.coeff n A * ((resP W (X ^ n * monomial k c) : ℤ_[p]) : ℚ_[p]) =
        (c : ℚ_[p]) * (PowerSeries.coeff n A * cf W (n + k)) := by
      intro n
      rw [← C_mul_X_pow_eq_monomial, show (X : ℤ_[p][X]) ^ n * (C c * X ^ k) =
        C c * X ^ (n + k) by ring, resP_C_mul, PadicInt.coe_mul, cf]
      ring
    refine ⟨by simpa only [hterm] using hs.mul_left (c : ℚ_[p]), ?_⟩
    rw [ps_monomial, mul_smul_comm, res_smul, mul_comm A, hr, tsum_congr hterm, tsum_mul_left]

/-- Representation independence: `res (W V) (A V) = res W A`. -/
theorem res_mul_mul {W V : ℤ_[p][X]} (hW : Dist W) (hV : Dist V) {A : PS} (hA : Growth A) :
    res (W * V) (A * ps V) = res W A := by
  rw [(res_mul_ps (hW.mul hV) hA V).2, res]
  refine tsum_congr (fun n => ?_)
  rw [resP_mul_mul hW.1 hV.1, cf]

/-- No residue without a denominator: `res W (A W) = 0`. -/
theorem res_mul_self {W : ℤ_[p][X]} (hW : Dist W) {A : PS} (hA : Growth A) :
    res W (A * ps W) = 0 := by
  rw [(res_mul_ps hW hA W).2]
  simp [resP_mul_self hW.1]

/-- Exactness: `res (W^(m+1)) (G' W - m G W') = 0`, the residue of `d (G / W^m)`. -/
theorem res_exact {W : ℤ_[p][X]} (hW : Dist W) (m : ℕ) {G : PS} (hG : Growth G) :
    res (W ^ (m + 1)) (PowerSeries.derivative G * ps W -
      (m : ℚ_[p]) • (G * ps (derivative W))) = 0 := by
  have hWm := hW.pow (m + 1)
  rw [res_sub hWm (hG.derivative.mul_integral (integral_ps _))
    ((hG.mul_integral (integral_ps _)).smul _), res_smul]
  obtain ⟨s1, r1⟩ := res_mul_ps hWm hG.derivative W
  obtain ⟨s2, r2⟩ := res_mul_ps hWm hG (derivative W)
  rw [r1, r2]
  -- reindex the first sum: (dG)ₙ = (n + 1) G_{n+1}
  set f : ℕ → ℚ_[p] := fun n => PowerSeries.coeff n G * ((n : ℚ_[p]) *
    ((resP (W ^ (m + 1)) (X ^ (n - 1) * W) : ℤ_[p]) : ℚ_[p]))
  have hf : ∀ n, f (n + 1) = PowerSeries.coeff n (PowerSeries.derivative G) *
      ((resP (W ^ (m + 1)) (X ^ n * W) : ℤ_[p]) : ℚ_[p]) := by
    intro n; simp only [f, PowerSeries.coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
  have hfs : Summable f := by
    rw [← summable_nat_add_iff 1]; simpa only [hf] using s1
  have hf0 : f 0 = 0 := by simp [f]
  have e1 : ∑' n, PowerSeries.coeff n (PowerSeries.derivative G) *
      ((resP (W ^ (m + 1)) (X ^ n * W) : ℤ_[p]) : ℚ_[p]) = ∑' n, f n := by
    rw [hfs.tsum_eq_zero_add, hf0, zero_add]; exact (tsum_congr hf).symm
  rw [e1, ← tsum_mul_left, ← Summable.tsum_sub hfs (s2.mul_left _)]
  refine (tsum_congr (fun n => ?_)).trans tsum_zero
  -- the polynomial identity, termwise
  have key := resP_exact hW.1 m (X ^ n)
  have hd : derivative ((X : ℤ_[p][X]) ^ n) * W - C (m : ℤ_[p]) * X ^ n * derivative W =
      C (n : ℤ_[p]) * (X ^ (n - 1) * W) - C (m : ℤ_[p]) * (X ^ n * derivative W) := by
    rw [derivative_X_pow]; ring
  rw [hd, resP_sub, resP_C_mul, resP_C_mul] at key
  simp only [f]
  have := congrArg (fun z : ℤ_[p] => (PowerSeries.coeff n G) * (z : ℚ_[p])) key
  simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_zero,
    mul_zero] at this
  rw [← this]; ring

end Risch.Jac.Padic
