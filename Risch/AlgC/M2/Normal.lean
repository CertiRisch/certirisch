import Risch.AlgC.M2.Scale
import Risch.G5.K.Det

/-!
# ADR 0058 part A, S3: the `y_A = 1` normalization (A.3, review M-2)

**M2-S3b `taylorDetR_normal`**: in a differential field with `x′ = 1`, `x` transcendental over ℚ and
`yⁿ = T(x)`, the generic Taylor determinant evaluated at `x` is `y^e` times the determinant of the
Taylor coefficients of the `xⁱ·y⁻ʲ`.

* Evaluation at `x` is a field hom `nm_ev` (`RatFunc.liftRingHom`, `x` transcendental), and the Taylor
  matrix maps entrywise along it.
* The Taylor morphism `nm_tau = taylorPS` is a ring hom (`d/dt τ(a) = τ(a′)`); `τ(x) = x + t`.
* `shiftCK`, `sMulK` read `τ`'s truncations; `powSerK` is the unique truncation of `s` with
  `s₀ = 1`, `F·s′ = α·F′·s` (`nm_powSerK`), and `s = τ(y⁻¹)ʲ·yʲ` solves it for `F = τ(y)ⁿ/T(x)`,
  `α = −j/n` (`nm_ode`).
* So row `(i, j)` is `yʲ` times the coefficients of `τ(xⁱ y⁻ʲ)` (`nm_row`); the factors give `y^e`
  (`detK_scaleRows`), and `gcd(n, deg T) = 1` makes the matrix square (`length_holoIdx`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5
open scoped Differential

section Tau

variable {L : Type} [Field L] [CharZero L] [Differential L]

lemma nm_iter_add (k : ℕ) (a b : L) :
    (fun z : L => z′)^[k] (a + b) = (fun z : L => z′)^[k] a + (fun z : L => z′)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma nm_iter_const (k : ℕ) (c : L) (hc : c′ = 0) :
    (fun z : L => z′)^[k + 1] c = 0 := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma nm_ratCast_deriv (q : ℚ) : (q : L)′ = 0 := by
  have hint : ∀ z : ℤ, ((z : L))′ = 0 := fun z => by
    have := Differential.deriv.map_algebraMap (R := ℤ) (A := L) z
    simpa only [algebraMap_int_eq, eq_intCast] using this
  have hden : (q.den : L) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q : L) * q.den = q.num := by
    rw [Rat.cast_def]; field_simp
  have h := congrArg (fun z : L => z′) hq
  simp only [Derivation.leibniz, smul_eq_mul] at h
  rw [hint, show ((q.den : ℕ) : L) = ((q.den : ℤ) : L) by norm_cast, hint] at h
  simp only [mul_zero, zero_add] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by exact_mod_cast h) hden
  · exact h

lemma nm_coeff_taylorPS (a : L) (k : ℕ) :
    PowerSeries.coeff k (taylorPS a) = ((k.factorial : L))⁻¹ * (fun z : L => z′)^[k] a := by
  simp [taylorPS, PowerSeries.coeff_mk]

lemma nm_taylorPS_add (a b : L) : taylorPS (a + b) = taylorPS a + taylorPS b := by
  ext k
  simp only [nm_coeff_taylorPS, map_add, nm_iter_add, mul_add]

lemma nm_deriv_taylorPS (a : L) :
    PowerSeries.derivative (R := L) (taylorPS a) = taylorPS a′ := by
  ext k
  rw [PowerSeries.coeff_derivative, nm_coeff_taylorPS, nm_coeff_taylorPS,
    Function.iterate_succ_apply, Nat.factorial_succ]
  have : ((k.factorial : L)) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((k : L) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  push_cast
  field_simp

lemma nm_coeff_zero_taylorPS (a : L) : PowerSeries.coeff 0 (taylorPS a) = a := by
  simp [nm_coeff_taylorPS]

lemma nm_taylorPS_mul_coeff (k : ℕ) : ∀ a b : L,
    PowerSeries.coeff k (taylorPS (a * b)) = PowerSeries.coeff k (taylorPS a * taylorPS b) := by
  induction k with
  | zero =>
    intro a b
    rw [PowerSeries.coeff_mul]
    simp [nm_coeff_zero_taylorPS]
  | succ k ih =>
    intro a b
    have h2 : ((k : L) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have key : ∀ S : PowerSeries L, PowerSeries.coeff (k + 1) S =
        PowerSeries.coeff k (PowerSeries.derivative (R := L) S) / ((k : L) + 1) := fun S => by
      rw [PowerSeries.coeff_derivative]; field_simp
    rw [key, key, nm_deriv_taylorPS, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      nm_taylorPS_add, map_add, ih, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      nm_deriv_taylorPS, nm_deriv_taylorPS, map_add]

/-- The Taylor morphism `a ↦ Σ a^{(k)}/k! tᵏ` as a ring hom. -/
noncomputable def nm_tau : L →+* PowerSeries L where
  toFun := taylorPS
  map_one' := by
    ext k
    rcases k with _ | k
    · simp [nm_coeff_taylorPS]
    · rw [nm_coeff_taylorPS, nm_iter_const k 1 (Derivation.map_one_eq_zero _), PowerSeries.coeff_one]
      simp
  map_mul' a b := PowerSeries.ext fun k => nm_taylorPS_mul_coeff k a b
  map_zero' := by ext k; simp [nm_coeff_taylorPS]
  map_add' := nm_taylorPS_add

lemma nm_tau_apply (a : L) : nm_tau a = taylorPS a := rfl

lemma nm_tau_const (c : L) (hc : c′ = 0) : nm_tau c = PowerSeries.C c := by
  ext k
  rw [nm_tau_apply, PowerSeries.coeff_C]
  rcases k with _ | k
  · simp [nm_coeff_taylorPS]
  · rw [nm_coeff_taylorPS, nm_iter_const k c hc]; simp

lemma nm_tau_x (x : L) (hx : x′ = 1) : nm_tau x = PowerSeries.C x + PowerSeries.X := by
  ext k
  rw [nm_tau_apply, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases k with _ | _ | k
  · simp [nm_coeff_taylorPS]
  · simp [nm_coeff_taylorPS, hx]
  · rw [nm_coeff_taylorPS, Function.iterate_succ_apply, hx, nm_iter_const k 1 (Derivation.map_one_eq_zero _)]
    simp

end Tau

section Lists

variable {K : Type} [Field K] [DecidableEq K]

lemma nm_sgetK_range (N : ℕ) (g : ℕ → K) (k : ℕ) (hk : k < N) :
    Risch.GC.K.sgetK ((List.range N).map g) k = g k := by
  unfold Risch.GC.K.sgetK
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma nm_sum_range (n : ℕ) (f : ℕ → K) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [Risch.G5.K.sum_range_listK, Fin.sum_univ_eq_sum_range f n]

lemma nm_sMulK (N : ℕ) (a b : List K) (A B : PowerSeries K)
    (ha : ∀ i < N, Risch.GC.K.sgetK a i = PowerSeries.coeff i A)
    (hb : ∀ i < N, Risch.GC.K.sgetK b i = PowerSeries.coeff i B) :
    ∀ k < N, Risch.GC.K.sgetK (Risch.GC.K.sMulK N a b) k = PowerSeries.coeff k (A * B) := by
  intro k hk
  unfold Risch.GC.K.sMulK
  rw [nm_sgetK_range N _ k hk, nm_sum_range, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [ha i (by omega), hb (k - i) (by omega)]

/-- The recurrence of `powSerK`, coefficientwise: `F·s′ = α·F′·s`, `F₀ = 1`. -/
lemma nm_rec [CharZero K] (α : K) (FF s : PowerSeries K) (hF0 : PowerSeries.coeff 0 FF = 1)
    (hode : FF * PowerSeries.derivative (R := K) s =
      PowerSeries.C α * PowerSeries.derivative (R := K) FF * s) (m : ℕ) :
    PowerSeries.coeff (m + 1) s = (∑ i ∈ Finset.range (m + 1),
      (α * ((i : K) + 1) - ((m : K) - i)) * PowerSeries.coeff (i + 1) FF *
        PowerSeries.coeff (m - i) s) / ((m : K) + 1) := by
  have h := congrArg (PowerSeries.coeff m) hode
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_derivative] at h
  rw [Finset.sum_range_succ'] at h
  simp only [hF0, Nat.sub_zero, one_mul] at h
  have h2 : ((m : K) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [eq_div_iff h2]
  -- reindex the left sum
  have hL : ∑ i ∈ Finset.range m, PowerSeries.coeff (i + 1) FF *
      (PowerSeries.coeff (m - (i + 1) + 1) s * ((m - (i + 1) : ℕ) + 1 : K)) =
      ∑ i ∈ Finset.range (m + 1), ((m : K) - i) * PowerSeries.coeff (i + 1) FF *
        PowerSeries.coeff (m - i) s := by
    rw [Finset.sum_range_succ]
    simp only [sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : m - (i + 1) + 1 = m - i := by omega
    have e2 : (((m - (i + 1) : ℕ) : K) + 1) = (m : K) - i := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2]; ring
  have hR : α * ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff (i + 1) FF * ((i : K) + 1) *
      PowerSeries.coeff (m - i) s = ∑ i ∈ Finset.range (m + 1),
        α * ((i : K) + 1) * PowerSeries.coeff (i + 1) FF * PowerSeries.coeff (m - i) s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR] at h
  have : ∑ i ∈ Finset.range (m + 1), (α * ((i : K) + 1) - ((m : K) - i)) *
      PowerSeries.coeff (i + 1) FF * PowerSeries.coeff (m - i) s =
      ∑ i ∈ Finset.range (m + 1), α * ((i : K) + 1) * PowerSeries.coeff (i + 1) FF *
        PowerSeries.coeff (m - i) s - ∑ i ∈ Finset.range (m + 1), ((m : K) - i) *
          PowerSeries.coeff (i + 1) FF * PowerSeries.coeff (m - i) s := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← h]
  ring

lemma nm_fold_abstract (N : ℕ) (c : ℕ → K) (h0 : c 0 = 1) (step : List K → ℕ → List K)
    (hstep : ∀ k, k + 1 < N → step ((List.range (k + 1)).map c) k =
      (List.range (k + 1)).map c ++ [c (k + 1)])
    (hstop : ∀ l k, ¬ k + 1 < N → step l k = l) :
    ∀ k < N, Risch.GC.K.sgetK ((List.range N).foldl step [1]) k = c k := by
  have hfold : ∀ m, m + 1 ≤ N → (List.range m).foldl step [1] = (List.range (m + 1)).map c := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        hstep m (by omega)]
      simp [List.range_succ]
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [List.range_succ, List.foldl_append, hfold m le_rfl, List.foldl_cons, List.foldl_nil,
    hstop _ _ (by omega), nm_sgetK_range _ _ _ hk]

lemma nm_powSerK [CharZero K] (α : K) (F : List K) (N : ℕ) (FF s : PowerSeries K)
    (hF : ∀ i < N, Risch.GC.K.sgetK F i = PowerSeries.coeff i FF)
    (hF0 : PowerSeries.coeff 0 FF = 1) (hs0 : PowerSeries.coeff 0 s = 1)
    (hode : FF * PowerSeries.derivative (R := K) s =
      PowerSeries.C α * PowerSeries.derivative (R := K) FF * s) :
    ∀ k < N, Risch.GC.K.sgetK (Risch.GC.K.powSerK α F N) k = PowerSeries.coeff k s := by
  unfold Risch.GC.K.powSerK
  refine nm_fold_abstract N (fun k => PowerSeries.coeff k s) hs0 _ ?_ ?_
  · intro k hk
    simp only [hk, ↓reduceIte]
    congr 2
    rw [nm_rec α FF s hF0 hode k, nm_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hF (i + 1) (by omega), nm_sgetK_range _ _ _ (by omega)]
  · intro l k hk
    simp only [hk, ↓reduceIte]

end Lists

section Shift

variable {L : Type} [Field L] [CharZero L] [Differential L] [DecidableEq L]

lemma nm_pow_XC (x : L) (i : ℕ) :
    (PowerSeries.C x + PowerSeries.X) ^ i =
      (((Polynomial.X + Polynomial.C x) ^ i : Polynomial L) : PowerSeries L) := by
  rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

lemma nm_shiftCK (P : Poly L) (x : L) (hx : x′ = 1) (hc : ∀ i, (P.coeff i)′ = 0) (N : ℕ) :
    ∀ k < N, Risch.GC.K.sgetK (Risch.GC.K.shiftCK P x N) k =
      PowerSeries.coeff k (nm_tau (P.eval x)) := by
  intro k hk
  unfold Risch.GC.K.shiftCK
  rw [nm_sgetK_range _ _ _ hk, nm_sum_range, CPolynomial.eval_toPoly, Polynomial.eval_eq_sum_range,
    map_sum, map_sum, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, nm_tau_const _ (by rw [← CPolynomial.coeff_toPoly]; exact hc i),
    nm_tau_x x hx, PowerSeries.coeff_C_mul, nm_pow_XC, Polynomial.coeff_coe,
    Polynomial.coeff_X_add_C_pow, ← CPolynomial.coeff_toPoly]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

end Shift

section Row

variable {L : Type} [Field L] [CharZero L] [Differential L] [DecidableEq L] [Algebra ℚ L]

lemma nm_ode (n j : ℕ) (hn : (n : L) ≠ 0) (w v : PowerSeries L) (hwv : w * v = 1) (c e : L) :
    (w ^ n * PowerSeries.C c) * PowerSeries.derivative (R := L) (v ^ j * PowerSeries.C e) =
      PowerSeries.C (-(j : L) / n) * PowerSeries.derivative (R := L) (w ^ n * PowerSeries.C c) *
        (v ^ j * PowerSeries.C e) := by
  set D := PowerSeries.derivative (R := L)
  have hd : w * D v + v * D w = 0 := by
    have := congrArg D hwv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hα : PowerSeries.C (-(j : L) / n) * (n : PowerSeries L) = -(j : PowerSeries L) := by
    rw [← map_natCast (PowerSeries.C (R := L)) n, ← map_mul, div_mul_cancel₀ _ hn, map_neg,
      map_natCast]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
    rcases n with _ | n
    · simp at hn
    · simp⟩
  simp only [D, Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_C,
    smul_eq_mul, nsmul_eq_mul, add_tsub_cancel_right] at hd ⊢
  rcases j with _ | j'
  · simp
  · simp only [add_tsub_cancel_right]
    push_cast at hα ⊢
    linear_combination (PowerSeries.C c * PowerSeries.C e * ((j' : PowerSeries L) + 1) * w ^ n' *
      v ^ j') * hd + (-(PowerSeries.C c * w ^ n' * D w * v ^ (j' + 1) * PowerSeries.C e)) * hα

lemma nm_sgetK_map_div (c : L) (a : List L) (k : ℕ) :
    Risch.GC.K.sgetK (a.map (· / c)) k = Risch.GC.K.sgetK a k / c := by
  have : (fun z : L => z / c) = (· * c⁻¹) := funext fun z => div_eq_mul_inv z c
  rw [this, sgetK_map_mul, div_eq_mul_inv]

lemma nm_coeff_fL_deriv (f : PQ) (i : ℕ) :
    ((CPolynomial.mapRingHom (algebraMap ℚ L) f).coeff i)′ = 0 := by
  rw [coeff_mapRingHom, eq_ratCast]; exact nm_ratCast_deriv _

lemma nm_eval_fL (f : PQ) (x : L) :
    (CPolynomial.mapRingHom (algebraMap ℚ L) f).eval x =
      Polynomial.aeval x (CPolynomial.toPoly f) := by
  rw [CPolynomial.eval_toPoly, CPolynomial.toPoly_mapRingHom, Polynomial.eval_map,
    Polynomial.aeval_def]

lemma nm_coeff_pX_deriv (i m : ℕ) : (((pXK : Poly L) ^ i).coeff m)′ = 0 := by
  rw [← mapRingHom_pX_pow (algebraMap ℚ L) i]; exact nm_coeff_fL_deriv _ _

lemma nm_eval_pX (i : ℕ) (x : L) : ((pXK : Poly L) ^ i).eval x = x ^ i := by
  rw [CPolynomial.eval_toPoly, ← CPolynomial.toPolyRingHom_apply, map_pow,
    CPolynomial.toPolyRingHom_apply]
  unfold pXK
  rw [CPolynomial.X_toPoly, Polynomial.eval_pow, Polynomial.eval_X]

/-- Row `(i, j)` of the Taylor matrix over `L` at `(x, 1)`: `yʲ` times the Taylor coefficients
of `xⁱ y⁻ʲ`. -/
lemma nm_row (n : ℕ) (hn : (n : L) ≠ 0) (f : PQ) (x y : L) (hx : x′ = 1)
    (hy : y ^ n = Polynomial.aeval x (CPolynomial.toPoly f)) (hy0 : y ≠ 0) (N i j : ℕ) :
    ∀ k < N, Risch.GC.K.sgetK
      (Risch.GC.K.taylorRowK n (CPolynomial.mapRingHom (algebraMap ℚ L) f) x 1 N (i, j)) k =
        y ^ j * PowerSeries.coeff k (nm_tau (x ^ i * (y ^ j)⁻¹)) := by
  intro k hk
  set fL := CPolynomial.mapRingHom (algebraMap ℚ L) f
  have hfx : fL.eval x = y ^ n := by rw [nm_eval_fL, hy]
  have hfx0 : fL.eval x ≠ 0 := by rw [hfx]; exact pow_ne_zero _ hy0
  unfold Risch.GC.K.taylorRowK
  simp only [inv_one, one_pow, mul_one, List.map_id']
  set FF := nm_tau (fL.eval x) * PowerSeries.C (fL.eval x)⁻¹
  set s := nm_tau ((y ^ j)⁻¹) * PowerSeries.C (y ^ j)
  have hF : ∀ i < N, Risch.GC.K.sgetK ((Risch.GC.K.shiftCK fL x N).map (· / fL.eval x)) i =
      PowerSeries.coeff i FF := fun i hi => by
    rw [nm_sgetK_map_div, nm_shiftCK fL x hx (nm_coeff_fL_deriv f) N i hi, PowerSeries.coeff_mul_C,
      div_eq_mul_inv]
  have hF0 : PowerSeries.coeff 0 FF = 1 := by
    rw [PowerSeries.coeff_mul_C, nm_tau_apply, nm_coeff_zero_taylorPS, mul_inv_cancel₀ hfx0]
  have hs0 : PowerSeries.coeff 0 s = 1 := by
    rw [PowerSeries.coeff_mul_C, nm_tau_apply, nm_coeff_zero_taylorPS,
      inv_mul_cancel₀ (pow_ne_zero _ hy0)]
  have hwv : nm_tau y * nm_tau y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
  have hode : FF * PowerSeries.derivative (R := L) s =
      PowerSeries.C (-(j : L) / n) * PowerSeries.derivative (R := L) FF * s := by
    have h1 : FF = nm_tau y ^ n * PowerSeries.C (fL.eval x)⁻¹ := by
      rw [← map_pow, ← hfx]
    have h2 : s = nm_tau y⁻¹ ^ j * PowerSeries.C (y ^ j) := by rw [← map_pow, inv_pow]
    rw [h1, h2]
    exact nm_ode n j hn _ _ hwv _ _
  have hA : ∀ m < N, Risch.GC.K.sgetK (Risch.GC.K.shiftCK ((pXK : Poly L) ^ i) x N) m =
      PowerSeries.coeff m (nm_tau (x ^ i)) := fun m hm => by
    rw [nm_shiftCK _ x hx (nm_coeff_pX_deriv i) N m hm, nm_eval_pX]
  rw [nm_sMulK N _ _ _ _ hA (nm_powSerK _ _ N FF s hF hF0 hs0 hode) k hk,
    show nm_tau (x ^ i) * s = nm_tau (x ^ i * (y ^ j)⁻¹) * PowerSeries.C (y ^ j) by
      rw [map_mul (nm_tau (L := L)), mul_assoc],
    PowerSeries.coeff_mul_C, mul_comm]

end Row

section MapHom

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K']

open Risch.GC.K

lemma nm_sgetK_map (φ : K →+* K') (a : List K) (k : ℕ) : sgetK (a.map φ) k = φ (sgetK a k) := by
  unfold sgetK
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[k]? <;> simp

lemma nm_sMulK_map (φ : K →+* K') (N : ℕ) (a b : List K) :
    sMulK N (a.map φ) (b.map φ) = (sMulK N a b).map φ := by
  unfold sMulK
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, nm_sgetK_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp

lemma nm_shiftCK_map (φ : K →+* K') (P : Poly K) (Q : Poly K')
    (hPQ : Q.toPoly = P.toPoly.map φ) (a : K) (N : ℕ) :
    shiftCK Q (φ a) N = (shiftCK P a N).map φ := by
  have hdeg : Q.natDegree = P.natDegree := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly, hPQ,
      Polynomial.natDegree_map_eq_of_injective φ.injective]
  have hco : ∀ i, Q.coeff i = φ (P.coeff i) := fun i => by
    rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, hPQ, Polynomial.coeff_map]
  unfold shiftCK
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, map_list_sum, List.map_map, hdeg]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rw [hco, map_mul, map_mul, map_natCast, map_pow]
  · rw [map_zero]

lemma nm_eval_map (φ : K →+* K') (P : Poly K) (Q : Poly K')
    (hPQ : Q.toPoly = P.toPoly.map φ) (a : K) : Q.eval (φ a) = φ (P.eval a) := by
  rw [CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, hPQ, Polynomial.eval_map,
    Polynomial.eval₂_at_apply]

lemma nm_powSerK_fold_map (φ : K →+* K') (α : K) (F : List K) (N : ℕ) :
    ∀ (l : List ℕ) (s : List K),
      l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (φ α * ((i : K') + 1) - ((k : K') - i)) * sgetK (F.map φ) (i + 1) * sgetK s (k - i)).sum /
              ((k : K') + 1)]
        else s) (s.map φ) =
      (l.foldl (fun s k =>
        if k + 1 < N then
          s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
            (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i)).sum /
              ((k : K) + 1)]
        else s) s).map φ
  | [], _ => rfl
  | k :: ks, s => by
    simp only [List.foldl_cons]
    rw [← nm_powSerK_fold_map φ α F N ks]
    congr 1
    split_ifs
    · rw [List.map_append, List.map_singleton, map_div₀, map_list_sum, List.map_map]
      have hsum := congrArg List.sum (List.map_congr_left (l := List.range (k + 1))
        (f := fun i => (φ α * ((i : K') + 1) - ((k : K') - i)) * sgetK (F.map φ) (i + 1) *
          sgetK (s.map φ) (k - i))
        (g := ⇑φ ∘ fun i => (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i))
        fun i _ => by
          simp only [Function.comp_apply, nm_sgetK_map, map_mul, map_sub, map_add, map_natCast,
            map_one])
      rw [hsum, map_add, map_natCast, map_one]
    · rfl

lemma nm_powSerK_map (φ : K →+* K') (α : K) (F : List K) (N : ℕ) :
    powSerK (φ α) (F.map φ) N = (powSerK α F N).map φ := by
  unfold powSerK
  have h1 : ([1] : List K') = ([1] : List K).map φ := by simp
  rw [h1]
  exact nm_powSerK_fold_map φ α F N _ _

lemma nm_toPoly_pXpow (i : ℕ) : ((pXK : Poly K) ^ i).toPoly = Polynomial.X ^ i := by
  rw [← CPolynomial.toPolyRingHom_apply, map_pow, CPolynomial.toPolyRingHom_apply]
  unfold pXK
  rw [CPolynomial.X_toPoly]

lemma nm_taylorRowK_map (φ : K →+* K') (n : ℕ) (P : Poly K) (Q : Poly K')
    (hPQ : Q.toPoly = P.toPoly.map φ) (a : K) (N : ℕ) (ij : ℕ × ℕ) :
    (taylorRowK n P a 1 N ij).map φ = taylorRowK n Q (φ a) 1 N ij := by
  unfold taylorRowK
  simp only [inv_one, one_pow, mul_one, List.map_id']
  have hX : ((pXK : Poly K') ^ ij.1).toPoly = (((pXK : Poly K) ^ ij.1).toPoly).map φ := by
    rw [nm_toPoly_pXpow, nm_toPoly_pXpow, Polynomial.map_pow, Polynomial.map_X]
  rw [nm_shiftCK_map φ _ _ hX, nm_shiftCK_map φ _ _ hPQ, nm_eval_map φ _ _ hPQ, ← nm_sMulK_map]
  congr 1
  have hF : (shiftCK P a N).map (fun z => φ z / φ (P.eval a)) =
      ((shiftCK P a N).map (· / P.eval a)).map φ := by
    rw [List.map_map]
    exact List.map_congr_left fun z _ => by simp [map_div₀]
  have hα : (-(ij.2 : K') / n) = φ (-(ij.2 : K) / n) := by simp [map_div₀]
  rw [List.map_map, hα, ← nm_powSerK_map]
  congr 1
  rw [← hF]
  rfl

open Classical in
lemma nm_detK_map (φ : K →+* K') : ∀ M : List (List K), φ (detK M) = detK (M.map (·.map φ))
  | [] => by simp [detK]
  | r :: rs => by
    rw [List.map_cons, detK, detK, List.length_map, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp_apply, map_mul]
    rw [nm_detK_map φ (rs.map fun row => row.eraseIdx j), List.map_map, List.map_map, nm_sgetK_map]
    congr 1
    · congr 1
      split_ifs <;> simp
    · congr 2
      funext row
      simp [List.eraseIdx_map]
termination_by M => M.length

end MapHom

section Final

variable {L : Type} [Field L] [Algebra ℚ L]

lemma nm_hφ (x : L) (hxt : Transcendental ℚ x) :
    nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors L).comap (Polynomial.eval₂RingHom (algebraMap ℚ L) x) := by
  intro p hp
  refine mem_nonZeroDivisors_of_ne_zero ?_
  have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
  intro h
  apply hp0
  apply (transcendental_iff_injective.1 hxt)
  rw [map_zero, Polynomial.aeval_def]
  simpa using h

/-- Evaluation at a transcendental `x` as a field hom `ℚ(X) → L`. -/
noncomputable def nm_ev (x : L) (hxt : Transcendental ℚ x) : RatFunc ℚ →+* L :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap ℚ L) x) (nm_hφ x hxt)

lemma nm_eval_eq (x : L) (hxt : Transcendental ℚ x) (r : RatFunc ℚ) :
    RatFunc.eval (algebraMap ℚ L) x r = nm_ev x hxt r := by
  rw [nm_ev, RatFunc.liftRingHom_apply]
  rfl

lemma nm_ev_X (x : L) (hxt : Transcendental ℚ x) : nm_ev x hxt RatFunc.X = x := by
  rw [nm_ev, RatFunc.liftRingHom_X]; simp

lemma nm_ev_comp (x : L) (hxt : Transcendental ℚ x) :
    (nm_ev x hxt).comp (algebraMap ℚ (RatFunc ℚ)) = algebraMap ℚ L := RingHom.ext_rat _ _

end Final

lemma nm_holoIdx_n (n d : ℕ) (ij : ℕ × ℕ) (h : ij ∈ holoIdx n d) : n ≠ 0 := by
  rintro rfl
  simp [holoIdx] at h

lemma nm_len_holoIdx (n d : ℕ) (hgcd : Nat.gcd n d = 1) : (holoIdx n d).length = supGenus n d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [holoIdx, supGenus]
  · exact length_holoIdx n d hn hgcd

lemma nm_sgetK_ext {K : Type} [Field K] [DecidableEq K] (a b : List K) (h : a.length = b.length)
    (he : ∀ k < a.length, Risch.GC.K.sgetK a k = Risch.GC.K.sgetK b k) : a = b := by
  refine List.ext_getElem h fun k h1 h2 => ?_
  have := he k h1
  unfold Risch.GC.K.sgetK at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

lemma nm_length_taylorRowK {K : Type} [Field K] [DecidableEq K] (n : ℕ) (f : Poly K) (a b : K)
    (N : ℕ) (ij : ℕ × ℕ) : (Risch.GC.K.taylorRowK n f a b N ij).length = N := by
  simp [Risch.GC.K.taylorRowK, Risch.GC.K.sMulK]

theorem taylorDetR_normal {L : Type} [Field L] [CharZero L] [Differential L] [Algebra ℚ L]
    (n : ℕ) (f : PQ) (hgcd : Nat.gcd n f.natDegree = 1) (x y : L) (hx : x′ = 1)
    (hxt : Transcendental ℚ x)
    (hy : y ^ n = Polynomial.aeval x (CPolynomial.toPoly f)) (hy0 : y ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) x (taylorDetR n f) =
      y ^ taylorExp n f.natDegree *
        (Matrix.of fun r k : Fin (holoIdx n f.natDegree).length =>
          PowerSeries.coeff (k : ℕ) (taylorPS (holoFn n f x y r))).det := by
  classical
  set ev := nm_ev x hxt
  set N := supGenus n f.natDegree
  set H := holoIdx n f.natDegree
  have hN : H.length = N := nm_len_holoIdx n f.natDegree hgcd
  set fL := CPolynomial.mapRingHom (algebraMap ℚ L) f
  set fR := CPolynomial.mapRingHom (algebraMap ℚ (RatFunc ℚ)) f
  have hPQ : fL.toPoly = fR.toPoly.map ev := by
    rw [CPolynomial.toPoly_mapRingHom, CPolynomial.toPoly_mapRingHom, Polynomial.map_map,
      nm_ev_comp]
  -- step 1: evaluate the determinant entrywise
  have h1 : RatFunc.eval (algebraMap ℚ L) x (taylorDetR n f) =
      Risch.GC.K.detK (Risch.GC.K.taylorMK n fL x 1 N) := by
    rw [nm_eval_eq x hxt, taylorDetR, nm_detK_map]
    congr 1
    unfold Risch.GC.K.taylorMK
    rw [natDegree_mapRingHom, natDegree_mapRingHom, List.map_map]
    refine List.map_congr_left fun ij _ => ?_
    rw [Function.comp_apply, nm_taylorRowK_map ev n fR fL hPQ, nm_ev_X]
  rw [h1]
  -- step 2: rows are `yʲ` times Taylor coefficients
  set g : ℕ × ℕ → List L := fun ij =>
    (List.range N).map fun k => PowerSeries.coeff k (nm_tau (x ^ ij.1 * (y ^ ij.2)⁻¹))
  have h2 : Risch.GC.K.taylorMK n fL x 1 N =
      List.zipWith (fun c r => r.map (c * ·)) (H.map fun ij => y ^ ij.2) (H.map g) := by
    unfold Risch.GC.K.taylorMK
    rw [natDegree_mapRingHom, List.zipWith_map, List.zipWith_self]
    refine List.map_congr_left fun ij hij => ?_
    have hn : (n : L) ≠ 0 := by exact_mod_cast nm_holoIdx_n n _ ij hij
    obtain ⟨i, j⟩ := ij
    refine nm_sgetK_ext _ _ (by simp [g, nm_length_taylorRowK]) fun k hk => ?_
    rw [nm_length_taylorRowK] at hk
    rw [nm_row n hn f x y hx hy hy0 N i j k hk, List.map_map, nm_sgetK_range _ _ _ hk]
    rfl
  rw [h2, detK_scaleRows _ _ (by simp), prod_map_pow_snd, ← taylorExp]
  congr 1
  -- step 3: `detK` is `det`
  rw [Risch.G5.K.detK_eq_det_toMatK H.length (H.map g) (by simp) (fun r hr => by
    obtain ⟨ij, _, rfl⟩ := List.mem_map.1 hr
    simp [g, hN])]
  congr 1
  ext r k
  simp only [Risch.G5.K.toMatK, Matrix.of_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, nm_sgetK_range _ _ _ (by omega)]
  rfl

end Risch.AlgC.M2
