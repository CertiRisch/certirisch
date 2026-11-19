import Risch.G5.RedFibre
import Risch.G5.DiscRoots
import Risch.G5.GoodPrime
import Risch.JacK.ResAlgClosed

/-!
# G5c milestone 2 (C2a): what good reduction gives on `C̄` and over `𝕂`

From `goodRed5 p n f gw`:
* `n ≥ 2`, `n ≠ 0` in `𝕂` and in `k = 𝓀[𝕂]` (`p ∤ n` since `p ≡ 1 (mod n)`);
* `redPoly` is a ring map on `p`-integral polynomials, commuting with `d/dx` (`redPoly_mul`, …);
* Bézout `s̄f̄ + t̄f̄′ = 1` over `k` and `sf + tf′ = 1` over `𝕂`; with `deg f ≥ 1` (from
  `gcd(n, deg f) = 1`), `f̄` and `f` have a simple root (`exists_simple_root`);
* a `p`-integral `b` with a `p`-unit coefficient reduces to `b̄ ≠ 0`, and `b ≠ 0`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-! ### `n` -/

lemma two_le_of_mod (n : ℕ) (h : p % n = 1) : 2 ≤ n := by
  rcases n with _ | _ | n
  · rw [Nat.mod_zero] at h; exact absurd h hp.out.one_lt.ne'
  · rw [Nat.mod_one] at h; exact absurd h zero_ne_one
  · omega

lemma not_dvd_of_mod (n : ℕ) (h : p % n = 1) : ¬ p ∣ n := by
  intro hd
  have h2 := two_le_of_mod n h
  have hle : p ≤ n := Nat.le_of_dvd (by omega) hd
  rcases Nat.lt_or_ge p n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; exact hp.out.one_lt.ne' h
  · have : p = n := le_antisymm hle hge
    rw [this, Nat.mod_self] at h; exact zero_ne_one h

lemma natCast_ne_zero_res (n : ℕ) (h : p % n = 1) : (n : 𝓀[𝕂]) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff 𝓀[𝕂] p]; exact not_dvd_of_mod n h

lemma natCast_ne_zero_K (n : ℕ) (h : p % n = 1) : (n : 𝕂) ≠ 0 :=
  Nat.cast_ne_zero.2 (by have := two_le_of_mod n h; omega)

/-! ### `redPoly` as a ring map on `p`-integral polynomials -/

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

lemma map_zLift (P : ℚ[X]) (h : QInt p P) : (zLift P h).map ι = P.map (algebraMap ℚ ℚ_[p]) :=
  map_liftZP _ _

lemma qInt_of_map (P : ℚ[X]) (Z : ℤ_[p][X]) (hZ : Z.map ι = P.map (algebraMap ℚ ℚ_[p])) :
    QInt p P := fun i => by
  have := congrArg (fun Q => Q.coeff i) hZ
  simp only [coeff_map, eq_ratCast] at this
  rw [← this]; exact (Z.coeff i).2

lemma zLift_unique (P : ℚ[X]) (h : QInt p P) (Z : ℤ_[p][X])
    (hZ : Z.map ι = P.map (algebraMap ℚ ℚ_[p])) : zLift P h = Z :=
  Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
    ((map_zLift P h).trans hZ.symm)

lemma qInt_mul {P Q : ℚ[X]} (hP : QInt p P) (hQ : QInt p Q) : QInt p (P * Q) :=
  qInt_of_map _ (zLift P hP * zLift Q hQ) (by rw [Polynomial.map_mul, map_zLift, map_zLift,
    Polynomial.map_mul])

lemma qInt_add {P Q : ℚ[X]} (hP : QInt p P) (hQ : QInt p Q) : QInt p (P + Q) :=
  qInt_of_map _ (zLift P hP + zLift Q hQ) (by rw [Polynomial.map_add, map_zLift, map_zLift,
    Polynomial.map_add])

lemma qInt_derivative {P : ℚ[X]} (hP : QInt p P) : QInt p (derivative P) :=
  qInt_of_map _ (derivative (zLift P hP)) (by rw [← derivative_map, map_zLift, derivative_map])

lemma redPoly_mul {P Q : ℚ[X]} (hP : QInt p P) (hQ : QInt p Q) :
    redPoly (p := p) (P * Q) = redPoly (p := p) P * redPoly (p := p) Q := by
  rw [redPoly_zLift _ (qInt_mul hP hQ), redPoly_zLift _ hP, redPoly_zLift _ hQ,
    zLift_unique _ _ (zLift P hP * zLift Q hQ) (by rw [Polynomial.map_mul, map_zLift, map_zLift,
      Polynomial.map_mul]), Polynomial.map_mul, Polynomial.map_mul]

lemma redPoly_add {P Q : ℚ[X]} (hP : QInt p P) (hQ : QInt p Q) :
    redPoly (p := p) (P + Q) = redPoly (p := p) P + redPoly (p := p) Q := by
  rw [redPoly_zLift _ (qInt_add hP hQ), redPoly_zLift _ hP, redPoly_zLift _ hQ,
    zLift_unique _ _ (zLift P hP + zLift Q hQ) (by rw [Polynomial.map_add, map_zLift, map_zLift,
      Polynomial.map_add]), Polynomial.map_add, Polynomial.map_add]

lemma redPoly_derivative {P : ℚ[X]} (hP : QInt p P) :
    redPoly (p := p) (derivative P) = derivative (redPoly (p := p) P) := by
  rw [redPoly_zLift _ (qInt_derivative hP), redPoly_zLift _ hP,
    zLift_unique _ _ (derivative (zLift P hP)) (by rw [← derivative_map, map_zLift, derivative_map]),
    derivative_map, derivative_map]

lemma redPoly_one : redPoly (p := p) (1 : ℚ[X]) = 1 := by
  have h := redPoly_map_int (p := p) 1
  rwa [Polynomial.map_one, Polynomial.map_one] at h

lemma toKK_derivative (P : ℚ[X]) : toKK (p := p) (derivative P) = derivative (toKK (p := p) P) :=
  (derivative_map _ _).symm

/-! ### Simple roots -/

/-- Over an algebraically closed field, `sF + tF′ = 1` and `deg F ≥ 1` give a simple root. -/
lemma exists_simple_root {K : Type*} [Field K] [IsAlgClosed K] (F s t : K[X])
    (hst : s * F + t * derivative F = 1) (hdeg : 1 ≤ F.natDegree) :
    ∃ a : K, X - C a ∣ F ∧ ¬ (X - C a) ^ 2 ∣ F := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root F (by
    rw [degree_eq_natDegree (by rintro rfl; simp at hdeg)]; exact_mod_cast (by omega : F.natDegree ≠ 0))
  refine ⟨a, dvd_iff_isRoot.2 ha, fun ⟨g, hg⟩ => ?_⟩
  have hd : (derivative F).eval a = 0 := by
    rw [hg, derivative_mul, derivative_pow]; simp
  have := congrArg (eval a) hst
  rw [eval_add, eval_mul, eval_mul, ha.eq_zero, hd, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

/-! ### Good reduction -/

omit hp in
lemma goodRed5_unpack {n : ℕ} {f : PQ} {gw : GoodW} (h : goodRed5 p n f gw = true) :
    p % n = 1 ∧ polyInt p f = true ∧ polyInt p gw.s = true ∧ polyInt p gw.t = true ∧
      pUnit p (f.coeff f.natDegree) = true ∧ gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  simp only [goodRed5, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

omit hp in
lemma bezout_toPoly {f : PQ} {gw : GoodW} (h : gw.s * f + gw.t * CPolynomial.derivative f = 1) :
    CPolynomial.toPoly gw.s * CPolynomial.toPoly f +
      CPolynomial.toPoly gw.t * derivative (CPolynomial.toPoly f) = 1 := by
  have := congrArg CPolynomial.toPoly h
  rwa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul,
    CPolynomial.derivative_toPoly, CPolynomial.toPoly_one] at this

/-- The leading coefficient of `f` stays nonzero in `f̄`, so `deg f̄ ≥ deg f`. -/
lemma natDegree_redPoly_ge (P : ℚ[X]) (hlc : pUnit p (P.coeff P.natDegree) = true) :
    P.natDegree ≤ (redPoly (p := p) P).natDegree := by
  refine le_natDegree_of_ne_zero ?_
  rw [redPoly, Risch.JacK.coeff_redP, toKK, coeff_map]
  intro h0
  have h1 := norm_eq_one_of_pUnit (p := p) _ hlc
  rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at h0
  exact lt_irrefl _ h0

/-- **`f̄` has a simple root** at a good prime with `gcd(n, deg f) = 1`. -/
theorem exists_simple_root_red {n : ℕ} {f : PQ} {gw : GoodW} (h : goodRed5 p n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) :
    ∃ a : 𝓀[𝕂], X - C a ∣ redPoly (p := p) (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ redPoly (p := p) (CPolynomial.toPoly f) := by
  obtain ⟨hmod, hf, hs, ht, hlc, hb⟩ := goodRed5_unpack h
  have hfi := qInt_toPoly (p := p) f hf
  have hsi := qInt_toPoly (p := p) gw.s hs
  have hti := qInt_toPoly (p := p) gw.t ht
  have hB := congrArg (redPoly (p := p)) (bezout_toPoly hb)
  rw [redPoly_add (qInt_mul hsi hfi) (qInt_mul hti (qInt_derivative hfi)), redPoly_mul hsi hfi,
    redPoly_mul hti (qInt_derivative hfi), redPoly_derivative hfi, redPoly_one] at hB
  refine exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  have hd1 : 1 ≤ f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hgcd; omega
    · exact h0
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have := natDegree_redPoly_ge (p := p) _ hlc'
  rw [← CPolynomial.natDegree_toPoly] at this
  omega

/-- **`f` has a simple root over `𝕂`** at a good prime with `gcd(n, deg f) = 1`. -/
theorem exists_simple_root_K {n : ℕ} {f : PQ} {gw : GoodW} (h : goodRed5 p n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) :
    ∃ a : 𝕂, X - C a ∣ toKK (p := p) (CPolynomial.toPoly f) ∧
      ¬ (X - C a) ^ 2 ∣ toKK (p := p) (CPolynomial.toPoly f) := by
  obtain ⟨hmod, -, -, -, -, hb⟩ := goodRed5_unpack h
  have hB := congrArg (toKK (p := p)) (bezout_toPoly hb)
  simp only [toKK, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hB
  rw [← derivative_map] at hB
  refine exists_simple_root _ _ _ hB ?_
  have hn2 := two_le_of_mod n hmod
  rw [toKK, natDegree_map, ← CPolynomial.natDegree_toPoly]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [h0, Nat.gcd_zero_right] at hgcd; omega
  · exact h0

/-- A `p`-unit coefficient survives reduction: `b̄ ≠ 0`. -/
lemma redPoly_ne_zero_of_pUnit {n : ℕ} (b : Fin n → ℚ[X]) (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true) :
    (fun k => redPoly (p := p) (b k)) ≠ 0 := by
  obtain ⟨k, i, hki⟩ := hb0
  intro h0
  have := congrArg (fun g => (g k).coeff i) h0
  simp only [Pi.zero_apply, coeff_zero, redPoly, Risch.JacK.coeff_redP, toKK, coeff_map] at this
  have h1 := norm_eq_one_of_pUnit (p := p) _ hki
  rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at this
  exact lt_irrefl _ this

/-- … and `b ≠ 0` over `𝕂`. -/
lemma toKK_ne_zero_of_pUnit {n : ℕ} (b : Fin n → ℚ[X]) (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true) :
    (fun k => toKK (p := p) (b k)) ≠ 0 := by
  obtain ⟨k, i, hki⟩ := hb0
  intro h0
  have := congrArg (fun g => (g k).coeff i) h0
  simp only [Pi.zero_apply, coeff_zero, toKK, coeff_map] at this
  have h1 := norm_eq_one_of_pUnit (p := p) _ hki
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

end Risch.G5
