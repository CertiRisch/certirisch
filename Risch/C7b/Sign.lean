import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Risch.Lint.DroppedHyp

/-!
# ADR 0065 C7b: the sign lemma (frozen v2, ADR 0065 §28.39; copied verbatim from
`~/scratch/adr65/c7b/d1/Draft.v2.lean`, namespace `C7bSign` → `Risch.C7b.Sign`). SP (`sign_principal`) was false as signed
(a discontinuous `q`) and is removed (lead, 2026-12-21; ADR 0065 §28.43); SP2 stays

`w = q(x)·∏ rᵢ^eᵢ` with `w^m = T` checked exactly; `Reads`/`bridge3` need no sign. The sign enters where a reading
names the branch as a chosen root `W` of `T`: then `w = ζ·W`, `ζ` a constant `m`-th root of unity per interval.
`ζ` is computed (`zetaP`, `zetaR`) from the signs at one point, so the printer and the statements share one
executable definition.
-/

open Complex

namespace Risch.C7b.Sign

/-! ## Definitions (computable: the printer uses them) -/

/-- The least `m ≥ 1` with `nᵢ ∣ m·eᵢ` for all `i` (the merged index). -/
def mergeM (n e : List ℕ) : ℕ :=
  (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1

/-- A root of unity `exp(iπ·ang)`, `ang ∈ [0, 2)`. -/
structure Zeta where
  ang : ℚ
deriving DecidableEq, Repr

/-- Reduce an angle (in units of `π`) to `[0, 2)`. -/
def Zeta.mk' (a : ℚ) : Zeta := ⟨a - 2 * ⌊a / 2⌋⟩

/-- `exp(iπ·ang)`. -/
noncomputable def Zeta.toC (z : Zeta) : ℂ := Complex.exp (Real.pi * I * (z.ang : ℂ))

/-- **C7b-DZP. `ζ` for principal roots**, from the signs at one point: `aneg i` (`aᵢ < 0`), `qneg`, `Tneg`.
`ζ = sign q · exp(iπ(Σ eᵢ[aᵢ<0]/nᵢ − [T<0]/m))`. -/
def zetaP (n e : List ℕ) (aneg : List Bool) (qneg Tneg : Bool) : Zeta :=
  let m := mergeM n e
  Zeta.mk' ((if qneg then 1 else 0) +
    ((List.zipWith₃ (fun ni ei b => if b then (ei : ℚ) / ni else 0) n e aneg).sum) -
    (if Tneg then (1 : ℚ) / m else 0))

/-- **C7b-DZR. `ζ` for real roots** (odd roots of any sign, even roots of positive radicands), against `|T|^(1/m)`:
`ζ = sign q · ∏ sign(aᵢ)^eᵢ`, as `0` (for `+1`) or `1` (for `−1`). -/
def zetaR (e : List ℕ) (aneg : List Bool) (qneg : Bool) : Zeta :=
  Zeta.mk' ((if qneg then 1 else 0) + ((List.zipWith (fun ei b => if b && ei % 2 == 1 then (1 : ℚ) else 0) e aneg).sum))

/-! ## The roots -/

/-- The principal `n`-th root `exp(Log z / n)` (the complex reading). -/
noncomputable def proot (n : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / n)

/-- The real odd root `sign x · |x|^(1/n)` (the proposed `∛`). -/
noncomputable def oroot (n : ℕ) (x : ℝ) : ℝ := SignType.sign x * |x| ^ ((1 : ℝ) / n)

/-- The merged monomial `q ∏ rᵢ^eᵢ` for any choice of roots. -/
noncomputable def mono {k : ℕ} (e : Fin k → ℕ) (q : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (t : ℝ) : ℂ :=
  (q t : ℂ) * ∏ i, r i t ^ e i

/-! ## Helper lemmas (proof support; added by the C7b build) -/

lemma foldl_lcm_dvd_acc (l : List ℕ) (acc : ℕ) : acc ∣ l.foldl Nat.lcm acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => exact (Nat.dvd_lcm_left acc x).trans (ih _)

lemma foldl_lcm_dvd_mem (l : List ℕ) (acc x : ℕ) (hx : x ∈ l) : x ∣ l.foldl Nat.lcm acc := by
  induction l generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact (Nat.dvd_lcm_right acc x).trans (foldl_lcm_dvd_acc _ _)
    · exact ih _ h

lemma foldl_lcm_pos (l : List ℕ) (acc : ℕ) (hacc : 0 < acc) (hl : ∀ x ∈ l, 0 < x) :
    0 < l.foldl Nat.lcm acc := by
  induction l generalizing acc with
  | nil => simpa
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact ih _ (Nat.lcm_pos hacc (hl y (by simp))) (fun x hx => hl x (by simp [hx]))

lemma foldl_lcm_odd (l : List ℕ) (acc : ℕ) (hacc : Odd acc) (hl : ∀ x ∈ l, Odd x) :
    Odd (l.foldl Nat.lcm acc) := by
  induction l generalizing acc with
  | nil => simpa
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact ih _ (Odd.of_dvd_nat (hacc.mul (hl y (by simp))) (Nat.lcm_dvd_mul acc y))
      (fun x hx => hl x (by simp [hx]))

lemma zipWith_ofFn' {α β γ : Type*} {k : ℕ} (f : α → β → γ) (u : Fin k → α) (v : Fin k → β) :
    List.zipWith f (List.ofFn u) (List.ofFn v) = List.ofFn (fun i => f (u i) (v i)) := by
  apply List.ext_getElem <;> simp

lemma mem_mergeList {k : ℕ} (n e : Fin k → ℕ) (i : Fin k) :
    n i / Nat.gcd (n i) (e i) ∈
      List.zipWith (fun ni ei => ni / Nat.gcd ni ei) (List.ofFn n) (List.ofFn e) := by
  rw [zipWith_ofFn']
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

lemma dvd_mergeM {k : ℕ} (n e : Fin k → ℕ) (i : Fin k) :
    n i ∣ mergeM (List.ofFn n) (List.ofFn e) * e i := by
  have h1 : n i / Nat.gcd (n i) (e i) ∣ mergeM (List.ofFn n) (List.ofFn e) :=
    foldl_lcm_dvd_mem _ _ _ (mem_mergeList n e i)
  have h2 : n i ∣ n i / Nat.gcd (n i) (e i) * e i := by
    have hg := Nat.gcd_dvd_left (n i) (e i)
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right (n i) (e i)
    refine ⟨c, ?_⟩
    calc n i / Nat.gcd (n i) (e i) * e i
        = n i / Nat.gcd (n i) (e i) * (Nat.gcd (n i) (e i) * c) := by rw [← hc]
      _ = n i * c := by rw [← mul_assoc, Nat.div_mul_cancel hg]
  exact h2.trans (Nat.mul_dvd_mul_right h1 _)

lemma mergeM_pos {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i) :
    0 < mergeM (List.ofFn n) (List.ofFn e) := by
  unfold mergeM
  apply foldl_lcm_pos _ _ one_pos
  intro x hx
  rw [zipWith_ofFn'] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.div_pos (Nat.gcd_le_left _ (hn i)) (Nat.gcd_pos_of_pos_left _ (hn i))

lemma mergeM_odd {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, Odd (n i)) :
    Odd (mergeM (List.ofFn n) (List.ofFn e)) := by
  unfold mergeM
  apply foldl_lcm_odd _ _ odd_one
  intro x hx
  rw [zipWith_ofFn'] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Odd.of_dvd_nat (hn i) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

/-- The merged monomial's `m`-th power, for any roots `f i` with `f i ^ n i = a i`. -/
lemma pow_merge {R : Type*} [CommMonoid R] {k : ℕ} (n e : Fin k → ℕ) (f a : Fin k → R)
    (hf : ∀ i, f i ^ n i = a i) (q : R) :
    (q * ∏ i, f i ^ e i) ^ mergeM (List.ofFn n) (List.ofFn e) =
      q ^ mergeM (List.ofFn n) (List.ofFn e) *
        ∏ i, a i ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i) := by
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← hf i, ← pow_mul, mul_comm (e i), Nat.mul_div_cancel' (dvd_mergeM n e i)]

lemma oroot_pow {n : ℕ} (hn : Odd n) (x : ℝ) : oroot n x ^ n = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  unfold oroot
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (abs_nonneg x) hn0]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, SignType.coe_neg_one, hn.neg_one_pow, abs_of_neg h]; ring
  · subst h; simp
  · rw [sign_pos h, SignType.coe_one, one_pow, abs_of_pos h, one_mul]

lemma oroot_neg {n : ℕ} {x : ℝ} (hx : x < 0) : oroot n x < 0 := by
  unfold oroot
  rw [sign_neg hx, SignType.coe_neg_one, neg_one_mul, neg_lt_zero]
  exact Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _

lemma oroot_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oroot n x := by
  unfold oroot
  rcases hx.lt_or_eq with h | h
  · rw [sign_pos h, SignType.coe_one, one_mul]
    exact Real.rpow_nonneg (abs_nonneg x) _
  · subst h; simp

lemma rroot_pow {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / n)) ^ n = x := by
  rw [one_div, Real.rpow_inv_natCast_pow hx hn.ne']

/-- `|y| = |y^m|^(1/m)`. -/
lemma abs_eq_root {m : ℕ} (hm : 0 < m) (y : ℝ) : |y| = |y ^ m| ^ ((1 : ℝ) / m) := by
  rw [abs_pow, one_div, Real.pow_rpow_inv_natCast (abs_nonneg y) hm.ne']

lemma abs_pow_sign {f a : ℝ} (e : ℕ) (h1 : a < 0 → f < 0) (h2 : 0 ≤ a → 0 ≤ f) :
    |f| ^ e = (if decide (a < 0) && e % 2 == 1 then (-1 : ℝ) else 1) * f ^ e := by
  by_cases ha : a < 0
  · have hf := h1 ha
    rw [abs_of_neg hf, neg_pow]
    rcases Nat.even_or_odd e with he | he
    · have : e % 2 = 0 := Nat.even_iff.mp he
      simp [ha, this, he.neg_one_pow]
    · have : e % 2 = 1 := Nat.odd_iff.mp he
      simp [ha, this, he.neg_one_pow]
  · have hf := h2 (not_lt.mp ha)
    simp [ha, abs_of_nonneg hf]

lemma ite_sq_one (c : Bool) : (if c then (-1 : ℝ) else 1) * (if c then (-1 : ℝ) else 1) = 1 := by
  cases c <;> simp

lemma toC_mk' (a : ℚ) : (Zeta.mk' a).toC = Complex.exp (Real.pi * I * (a : ℂ)) := by
  unfold Zeta.toC Zeta.mk'
  push_cast
  rw [show (Real.pi : ℂ) * I * ((a : ℂ) - 2 * ((⌊a / 2⌋ : ℤ) : ℂ)) =
      Real.pi * I * a + ((-⌊a / 2⌋ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_pi_ite (c : Bool) :
    Complex.exp (Real.pi * I * (((if c then (1 : ℚ) else 0 : ℚ)) : ℂ)) =
      (((if c then (-1 : ℝ) else 1 : ℝ)) : ℂ) := by
  cases c <;> simp [Complex.exp_pi_mul_I]

lemma zetaR_toC {k : ℕ} (e : Fin k → ℕ) (b : Fin k → Bool) (qn : Bool) :
    (zetaR (List.ofFn e) (List.ofFn b) qn).toC =
      (((if qn then (-1 : ℝ) else 1) *
        ∏ i, (if b i && e i % 2 == 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
  unfold zetaR
  rw [toC_mk', zipWith_ofFn', List.sum_ofFn]
  rw [Rat.cast_add, Rat.cast_sum, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
  push_cast
  congr 1
  · exact exp_pi_ite qn
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact exp_pi_ite _

lemma sign_const {J : Set ℝ} (hJ : IsPreconnected J) {q : ℝ → ℝ} (hq : ∀ t ∈ J, q t ≠ 0)
    (hqc : ContinuousOn q J) {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    SignType.sign (q t) = SignType.sign (q t₀) := by
  have key : ∀ x ∈ J, ∀ y ∈ J, q x < 0 → ¬ 0 < q y := by
    intro x hx y hy hx' hy'
    obtain ⟨z, hz, hz0⟩ := hJ.intermediate_value hx hy hqc ⟨hx'.le, hy'.le⟩
    exact hq z hz hz0
  rcases lt_or_gt_of_ne (hq t ht) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hq t₀ ht₀) with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · exact absurd h2 (key t ht t₀ ht₀ h1)
  · exact absurd h1 (key t₀ ht₀ t ht h2)
  · rw [sign_pos h1, sign_pos h2]

lemma root_unity_finite {m : ℕ} (hm : 0 < m) : {z : ℂ | z ^ m = 1}.Finite := by
  apply ((Set.finite_Iio m).image (fun k : ℕ => Complex.exp (2 * Real.pi * I * k / m))).subset
  intro z hz
  have hz' : z ^ m = 1 := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [zero_pow hm.ne'] at hz'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : Complex.exp (m * Complex.log z) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log hz0]; exact hz'
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.mp h1
  have h0 := Int.emod_nonneg N hmZ
  refine ⟨(N % m).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos N (by exact_mod_cast hm : (0 : ℤ) < m)
    show (N % m).toNat < m
    omega
  · have hcast : (((N % m).toNat : ℕ) : ℂ) = ((N % m : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    simp only
    rw [hcast]
    have hlog : Complex.log z = (N : ℂ) * (2 * Real.pi * I) / m := by
      rw [eq_div_iff hmC]; linear_combination hN
    conv_rhs => rw [← Complex.exp_log hz0, hlog]
    have hN' : (N : ℂ) = ((N % m : ℤ) : ℂ) + (m : ℂ) * ((N / m : ℤ) : ℂ) := by
      have := Int.emod_def N m
      have : N = N % m + m * (N / m) := by omega
      exact_mod_cast this
    rw [hN', show (((N % m : ℤ) : ℂ) + (m : ℂ) * ((N / m : ℤ) : ℂ)) * (2 * Real.pi * I) / m =
        2 * Real.pi * I * ((N % m : ℤ) : ℂ) / m + ((N / m : ℤ) : ℂ) * (2 * Real.pi * I) by
          field_simp]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## Statements -/

/-- **C7b-SG (general; degenerate zeros allowed).** If `{t ∈ J | T t ≠ 0}` is preconnected, any continuous choice
of roots gives `mono = ζ·W` on all of `J` for any continuous branch `W` of `W^m = T`, `ζ^m = 1` (at a zero of `T`
both sides vanish: a radicand vanishing at an endpoint, `q = 0`, repeated factors). -/
theorem sign_general {J : Set ℝ} {k m : ℕ} (hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (hW : ∀ t ∈ J, W t ^ m = T t)
    (hc : ContinuousOn (mono e q r) J) (hWc : ContinuousOn W J) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  by_cases hS : ∃ t₀, t₀ ∈ J ∧ T t₀ ≠ 0
  · obtain ⟨t₀, ht₀J, hT₀⟩ := hS
    have hWne : ∀ t ∈ J, T t ≠ 0 → W t ≠ 0 := by
      intro t ht hT0 hW0
      apply hT0
      have := hW t ht
      rw [hW0, zero_pow hm.ne'] at this
      exact_mod_cast this.symm
    let g : ℝ → ℂ := fun t => mono e q r t / W t
    have hgc : ContinuousOn g {t | t ∈ J ∧ T t ≠ 0} :=
      (hc.mono fun t ht => ht.1).div (hWc.mono fun t ht => ht.1) fun t ht => hWne t ht.1 ht.2
    have hgm : ∀ t ∈ {t | t ∈ J ∧ T t ≠ 0}, g t ^ m = 1 := by
      intro t ht
      simp only [g, div_pow, hmono t ht.1, hW t ht.1]
      exact div_self (by exact_mod_cast ht.2)
    have hmaps : Set.MapsTo g {t | t ∈ J ∧ T t ≠ 0} {z : ℂ | z ^ m = 1} := fun t ht => hgm t ht
    refine ⟨g t₀, hgm t₀ ⟨ht₀J, hT₀⟩, fun t ht => ?_⟩
    by_cases hTt : T t = 0
    · have h1 : mono e q r t = 0 := (pow_eq_zero_iff hm.ne').mp (by rw [hmono t ht, hTt]; simp)
      have h2 : W t = 0 := (pow_eq_zero_iff hm.ne').mp (by rw [hW t ht, hTt]; simp)
      rw [h1, h2, mul_zero]
    · have hgt := hJ.constant_of_mapsTo (root_unity_finite hm).isDiscrete hgc hmaps
        (show t ∈ {t | t ∈ J ∧ T t ≠ 0} from ⟨ht, hTt⟩) ⟨ht₀J, hT₀⟩
      rw [← hgt]
      exact (div_mul_cancel₀ (mono e q r t) (hWne t ht hTt)).symm
  · push Not at hS
    refine ⟨1, one_pow _, fun t ht => ?_⟩
    have hTt := hS t ht
    have h1 : mono e q r t = 0 := (pow_eq_zero_iff hm.ne').mp (by rw [hmono t ht, hTt]; simp)
    have h2 : W t = 0 := (pow_eq_zero_iff hm.ne').mp (by rw [hW t ht, hTt]; simp)
    rw [h1, h2, mul_zero]

/-- **C7b-SP2 (the lead's case).** `√a·√b = −√(ab)` for principal roots of negative reals. -/
theorem sqrt_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : proot 2 a * proot 2 b = - proot 2 (a * b) := by
  have hla : Complex.log (a : ℂ) = (Real.log |a| : ℂ) + Real.pi * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_ofReal_of_neg ha]
  have hlb : Complex.log (b : ℂ) = (Real.log |b| : ℂ) + Real.pi * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_ofReal_of_neg hb]
  have hab : (0 : ℝ) < a * b := mul_pos_of_neg_of_neg ha hb
  have hlab : Complex.log ((a : ℂ) * b) = (Real.log |a| : ℂ) + Real.log |b| := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_log hab.le, Real.log_mul ha.ne hb.ne,
      Real.log_abs, Real.log_abs]
    push_cast; ring
  unfold proot
  push_cast
  rw [← Complex.exp_add, hla, hlb, hlab]
  rw [show ((Real.log |a| : ℂ) + Real.pi * I) / 2 + ((Real.log |b| : ℂ) + Real.pi * I) / 2 =
      ((Real.log |a| : ℂ) + Real.log |b|) / 2 + Real.pi * I by ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- **C7b-SR′ (real roots, positive radicands, on an interval; analytic's form).** On a preconnected `J` where every
`aᵢ > 0` and `q ≠ 0` (continuous), the real roots' monomial is `sign(q t₀)·|T|^(1/m)`, and that value `W` is a
branch: `W^m = T` (even `m`: `T > 0`; odd `m`: `T` has `q`'s sign). Stated on the open gap, so a radicand vanishing at
an endpoint is outside `J`. -/
theorem sign_real' {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, 0 < a i t) (hq : ∀ t ∈ J, q t ≠ 0) (hqc : ContinuousOn q J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
        (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) ∧
      ((SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e))) ^
        mergeM (List.ofFn n) (List.ofFn e) = T t := by
  intro t ht
  have hMpos := mergeM_pos n e hn
  have hsgn : SignType.sign (q t) = SignType.sign (q t₀) := sign_const hJ hq hqc ht ht₀
  have hfpow : ∀ i, (a i t ^ ((1 : ℝ) / n i)) ^ n i = a i t :=
    fun i => rroot_pow (hn i) (ha i t ht).le
  have hL : (q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i) ^ mergeM (List.ofFn n) (List.ofFn e) = T t := by
    rw [hT]; exact pow_merge n e _ (fun i => a i t) hfpow (q t)
  have habs : |q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i| =
      |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
    rw [← hL]; exact abs_eq_root hMpos _
  have hP : 0 < ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i :=
    Finset.prod_pos fun i _ => pow_pos (Real.rpow_pos_of_pos (ha i t ht) _) _
  have hEq : q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
      (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
    rw [← hsgn, ← habs, abs_mul, abs_of_pos hP, ← mul_assoc, sign_mul_abs]
  exact ⟨hEq, by rw [← hEq, hL]⟩

/-- **C7b-SR (real roots, pointwise; mixed indices).** Odd `nᵢ`: `oroot`, any sign; even `nᵢ`: `Real.rpow`, `aᵢ > 0`. Then
`mono = ζ·|T|^(1/m)` with `ζ = (zetaR …)` (`±1`), at every `t` (no interval needed: signs read at `t`). -/
theorem sign_real {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (t : ℝ) (heven : ∀ i, n i % 2 = 0 → 0 < a i t) :
    q t * ∏ i, (if n i % 2 = 1 then oroot (n i) (a i t) else a i t ^ ((1 : ℝ) / n i)) ^ e i =
      ((zetaR (List.ofFn e) (List.ofFn fun i => decide (a i t < 0)) (decide (q t < 0))).toC).re *
        |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
  have hMpos := mergeM_pos n e hn
  set f : Fin k → ℝ := fun i =>
    if n i % 2 = 1 then oroot (n i) (a i t) else a i t ^ ((1 : ℝ) / n i) with hf
  have hfpow : ∀ i, f i ^ n i = a i t := by
    intro i
    simp only [hf]
    split_ifs with h
    · exact oroot_pow (Nat.odd_iff.mpr h) _
    · exact rroot_pow (hn i) (heven i (by omega)).le
  have h1 : ∀ i, a i t < 0 → f i < 0 := by
    intro i hi
    simp only [hf]
    split_ifs with h
    · exact oroot_neg hi
    · exact absurd (heven i (by omega)) (not_lt.mpr hi.le)
  have h2 : ∀ i, 0 ≤ a i t → 0 ≤ f i := by
    intro i hi
    simp only [hf]
    split_ifs with h
    · exact oroot_nonneg hi
    · exact Real.rpow_nonneg hi _
  have hL : (q t * ∏ i, f i ^ e i) ^ mergeM (List.ofFn n) (List.ofFn e) = T t := by
    rw [hT]; exact pow_merge n e f (fun i => a i t) hfpow (q t)
  have habs : |q t * ∏ i, f i ^ e i| = |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
    rw [← hL]; exact abs_eq_root hMpos _
  set sq : ℝ := if decide (q t < 0) then (-1 : ℝ) else 1 with hsq
  set sp : ℝ := ∏ i, (if decide (a i t < 0) && e i % 2 == 1 then (-1 : ℝ) else 1) with hsp
  have hq' : |q t| = sq * q t := by
    by_cases h : q t < 0
    · simp [hsq, h, abs_of_neg h]
    · simp [hsq, h, abs_of_nonneg (not_lt.mp h)]
  have hs : |q t * ∏ i, f i ^ e i| = (sq * sp) * (q t * ∏ i, f i ^ e i) := by
    rw [abs_mul, Finset.abs_prod, hq']
    have : ∏ i, |f i ^ e i| = sp * ∏ i, f i ^ e i := by
      rw [hsp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_pow]
      exact abs_pow_sign (e i) (h1 i) (h2 i)
    rw [this]; ring
  have hss : (sq * sp) * (sq * sp) = 1 := by
    have hsq1 : sq * sq = 1 := ite_sq_one _
    have hsp1 : sp * sp = 1 := by
      rw [hsp, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => ite_sq_one _
    calc (sq * sp) * (sq * sp) = (sq * sq) * (sp * sp) := by ring
      _ = 1 := by rw [hsq1, hsp1, one_mul]
  rw [zetaR_toC, Complex.ofReal_re, ← habs, hs, ← mul_assoc]
  change _ = (sq * sp * (sq * sp)) * _
  rw [hss, one_mul]

/-- **C7b-SR-odd.** All `nᵢ` odd: `m` is odd and `mono` is exactly the real `m`-th root of `T` (`ζ = 1`). -/
theorem sign_real_odd {k : ℕ} (n e : Fin k → ℕ) (hodd : ∀ i, n i % 2 = 1) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i)) (t : ℝ) :
    q t * ∏ i, oroot (n i) (a i t) ^ e i = oroot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  have hMo := mergeM_odd n e (fun i => Nat.odd_iff.mpr (hodd i))
  have hL : (q t * ∏ i, oroot (n i) (a i t) ^ e i) ^ mergeM (List.ofFn n) (List.ofFn e) = T t := by
    rw [hT]
    exact pow_merge n e _ (fun i => a i t) (fun i => oroot_pow (Nat.odd_iff.mpr (hodd i)) _) (q t)
  exact (Odd.strictMono_pow hMo).injective (by rw [hL, oroot_pow hMo])

end Risch.C7b.Sign
