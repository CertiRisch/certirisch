import Risch.JacK.CompleteK

/-!
# ADR 0027 K6: T20 — eligible primes exist

A prime factor `q` of `N²·D₀ − 1` (`N` the product of every bad number, `D₀ = num(d)·den(d)`)
avoids the bad set, and `d ≡ (N·D₀)²/D₀²·… ` is a square mod `q`: `(N·D₀)² ≡ D₀ (mod q)`.
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- `checkCurve`'s Bézout pair, over `ℚ[X]`. -/
lemma checkCurve_bezout {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true) :
    ∃ a b : ℚ[X], a * numQ inp.P + b * derivative (numQ inp.P) = 1 := by
  simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hP, -⟩, hs⟩, ht⟩, hb⟩ := h
  have hb' := congrArg toR0 hb
  rw [map_add, map_mul, map_mul, map_one, toR0_D0_of_isPoly hP,
    toRF_of_isPoly hP, toRF_of_isPoly hs, toRF_of_isPoly ht, ← map_mul, ← map_mul,
    ← map_add, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hb'
  exact ⟨numQ c.s, numQ c.t, RatFunc.algebraMap_injective ℚ hb'⟩

section Red

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])

/-- A `p`-integral rational polynomial's model. -/
lemma qmodel (f : ℚ[X]) (hf : ∀ i, pInt p (f.coeff i) = true) :
    ∃ fz : ℤ_[p][X], fz.map ιz = f.map (Rat.castHom ℚ_[p]) ∧
      ∀ i, (fz.map red).coeff i = modP p (f.coeff i) := by
  obtain ⟨fz, h1, h2⟩ := exists_model (Rat.castHom ℚ_[p]) (CPolynomial.ringEquiv.symm f)
    (fun i => modP p (f.coeff i)) fun i => by
      obtain ⟨w, hw, hwr⟩ := exists_ratInt' (p := p) (hf i)
      exact ⟨w, by rw [tp_symm, hw]; rfl, hwr⟩
  rw [tp_symm] at h1
  exact ⟨fz, h1, h2⟩

/-- **Good reduction from `checkCurve`**: at a prime not dividing the denominators of `P` and of the
Bézout pair, `P̄` is squarefree. -/
lemma squarefree_pbar {P : Lvl 0} {a b : ℚ[X]} (hab : a * numQ P + b * derivative (numQ P) = 1)
    (hP : ∀ i, pInt p (pcoeff P i) = true) (ha : ∀ i, pInt p (a.coeff i) = true)
    (hb : ∀ i, pInt p (b.coeff i) = true) : Squarefree (tp (pbarPoly p P)) := by
  have hinj : Function.Injective ιz := fun x y h => PadicInt.coe_inj.1 h
  obtain ⟨Pz, hP1, hP2⟩ := qmodel (numQ P) (fun i => by rw [← pcoeff_eq]; exact hP i)
  obtain ⟨az, ha1, ha2⟩ := qmodel a ha
  obtain ⟨bz, hb1, hb2⟩ := qmodel b hb
  have hz : az * Pz + bz * derivative Pz = 1 := by
    apply Polynomial.map_injective ιz hinj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, ha1, hP1, hb1,
      derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one, Polynomial.map_one]
  have hred := congrArg (Polynomial.map red) hz
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
    ← derivative_map] at hred
  have hPb : Pz.map red = tp (pbarPoly p P) := Polynomial.ext fun i => by
    rw [hP2, tp_pbarPoly (e := (⟨p, 0, 0, 0⟩ : PEmb)), pcoeff_eq]
  rw [hPb] at hred
  exact (Polynomial.separable_def' _ |>.2 ⟨_, _, hred⟩).squarefree

end Red

/-- **A good prime**: a prime factor `q` of `N²·D₀ − 1` does not divide `N` or `D₀`, and `D₀` is a
square mod `q` (`(N·D₀)² ≡ D₀`). -/
lemma exists_good_prime (N : ℕ) (hN : 2 ≤ N) (D0 : ℤ) (hD0 : D0 ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ ¬ (q : ℤ) ∣ D0 ∧ (q : ℤ) ∣ ((N : ℤ) * D0) ^ 2 - D0 := by
  set K : ℤ := (N : ℤ) ^ 2 * D0 - 1
  have hN2 : (4 : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [show (2 : ℤ) ≤ N by exact_mod_cast hN]
  have hK : K.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq K with h | h <;> rw [h1] at h
    · -- `N²·D₀ = 2`
      have : (N : ℤ) ^ 2 * D0 = 2 := by simp only [K] at h; push_cast at h; linarith
      rcases lt_or_gt_of_ne hD0 with hn | hp'
      · nlinarith
      · nlinarith
    · have : (N : ℤ) ^ 2 * D0 = 0 := by simp only [K] at h; push_cast at h; linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · nlinarith
      · exact hD0 h0
  obtain ⟨π, hπ, hπK⟩ := Int.exists_prime_and_dvd hK
  have hq : π.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hπ
  have hqK : ((π.natAbs : ℕ) : ℤ) ∣ K := Int.natAbs_dvd.2 hπK
  refine ⟨π.natAbs, hq, fun hdN => ?_, fun hdD => ?_, ?_⟩
  · have h1 : ((π.natAbs : ℕ) : ℤ) ∣ (N : ℤ) ^ 2 * D0 :=
      dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.2 hdN) two_ne_zero) _
    have h2 : ((π.natAbs : ℕ) : ℤ) ∣ 1 := by
      have := dvd_sub h1 hqK; simp only [K, sub_sub_cancel] at this; exact this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have h1 : ((π.natAbs : ℕ) : ℤ) ∣ (N : ℤ) ^ 2 * D0 := dvd_mul_of_dvd_right hdD _
    have h2 : ((π.natAbs : ℕ) : ℤ) ∣ 1 := by
      have := dvd_sub h1 hqK; simp only [K, sub_sub_cancel] at this; exact this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  · have : ((N : ℤ) * D0) ^ 2 - D0 = D0 * K := by simp only [K]; ring
    rw [this]; exact dvd_mul_of_dvd_right hqK _

end Risch.JacK
