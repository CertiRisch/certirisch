import Risch.Rational.FastRoots
import Mathlib.Algebra.Field.ZMod

/-!
# "No rational root" by reduction modulo a prime

If `q` is a prime not dividing the leading coefficient of `F ∈ ℤ[z]` and `F`
has no root modulo `q`, then `F` has no rational root: a root `n/d` in lowest
terms has `d ∣ lc(F)` (rational root theorem), so `d` is invertible mod `q`
and `n·d⁻¹` would be a root mod `q` (`eval_ne_zero_of_noRoot_zmod`).

`Poly.noRootPrime R` searches the first 20 primes for such a `q` for the
primitive integer form of `R` (`intCoeffs`); `noRootPrime_spec` turns a hit
into `∀ a : ℚ, R(a) ≠ 0`. The search itself is executable code; only the
implication is proved. Some polynomials without rational roots have a root
mod every prime (e.g. `(z²−2)(z²−3)(z²−6)`); for those the search fails and
the integrator falls back to the complete divisor search.
-/

namespace Risch

open Polynomial

/-- **Reduction mod `q`.** -/
theorem eval_ne_zero_of_noRoot_zmod {F : ℤ[X]} {q : ℕ} [Fact q.Prime]
    (hlc : ((F.leadingCoeff : ℤ) : ZMod q) ≠ 0)
    (hno : ∀ x : ZMod q, (F.map (Int.castRingHom (ZMod q))).eval x ≠ 0) (a : ℚ) :
    (F.map (Int.castRingHom ℚ)).eval a ≠ 0 := by
  intro ha
  have hroot : aeval a F = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ha]
  set φ := Int.castRingHom (ZMod q)
  set n := IsFractionRing.num ℤ a
  set d := (IsFractionRing.den ℤ a : ℤ)
  have hd : d ∣ F.leadingCoeff := den_dvd_of_is_root (A := ℤ) hroot
  have hdq : φ d ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := hd
    exact hlc (by rw [hk, Int.cast_mul]; simp only [φ, eq_intCast] at h0; rw [h0, zero_mul])
  -- `scaleRoots F d` has the integer root `n`
  have hsc : (scaleRoots F d).eval n = 0 := num_isRoot_scaleRoots_of_aeval_eq_zero hroot
  have hmap : ((scaleRoots F d).map φ).eval (φ n) = 0 := by
    rw [eval_map, eval₂_at_apply, hsc, map_zero]
  have hlc' : φ F.leadingCoeff ≠ 0 := by simpa [φ] using hlc
  rw [map_scaleRoots _ _ _ hlc'] at hmap
  have key := scaleRoots_eval₂_mul (RingHom.id (ZMod q)) (φ n * (φ d)⁻¹) (φ d)
    (p := F.map φ)
  simp only [eval₂_id, RingHom.id_apply] at key
  rw [show φ d * (φ n * (φ d)⁻¹) = φ n by field_simp] at key
  rw [key] at hmap
  exact hno _ ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero _ hdq))

end Risch

namespace Risch.Poly

open CompPoly CPolynomial

/-- The primitive integer coefficients of `R` (degree 0 first): `contentScale R · R`. -/
def intCoeffs (R : Poly ℚ) : List ℤ :=
  (List.range (R.natDegree + 1)).map fun i => (contentScale R * R.coeff i).num

/-- `q` does not divide the leading coefficient and `F` has no root mod `q`. -/
def noRootMod (F : List ℤ) (q : ℕ) : Bool :=
  (F.getLastD 0 % (q : ℤ) != 0) && (List.range q).all fun x => evalModZ F x q != 0

/-- A prime among the first 20 certifying that `R` has no rational root. -/
def noRootPrime (R : Poly ℚ) : Option ℕ :=
  ((smallPrimes 80).take 20).find? (noRootMod (intCoeffs R))

lemma prime_of_mem_smallPrimes {n k : ℕ} (h : k ∈ smallPrimes n) : k.Prime := by
  simp only [smallPrimes, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨-, h2, hall⟩ := h
  refine Nat.prime_def_lt.mpr ⟨h2, fun m hm hmk => ?_⟩
  rcases hall m hm with h | h
  · interval_cases m
    · exact absurd (Nat.eq_zero_of_zero_dvd hmk) (by omega)
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hmk) h

/-- Horner's rule as a sum. -/
lemma foldr_horner {S : Type*} [CommSemiring S] (L : List S) (x : S) :
    L.foldr (fun c acc => c + x * acc) 0 = ∑ i ∈ Finset.range L.length, L.getD i 0 * x ^ i := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.foldr_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma evalModZ_cast (L : List ℤ) (x : ℤ) (m : ℕ) :
    ((evalModZ L x m : ℤ) : ZMod m) =
      (L.map (Int.cast : ℤ → ZMod m)).foldr (fun c acc => c + (x : ZMod m) * acc) 0 := by
  induction L with
  | nil => simp [evalModZ]
  | cons c L ih =>
    change (((c + x * evalModZ L x m) % (m : ℤ) : ℤ) : ZMod m) = _
    rw [ZMod.intCast_mod, List.map_cons, List.foldr_cons, ← ih]
    push_cast; ring

lemma evalModZ_nonneg_lt {c : ℤ} {L : List ℤ} {x : ℤ} {m : ℕ} (hm : 0 < m) :
    0 ≤ evalModZ (c :: L) x m ∧ evalModZ (c :: L) x m < m :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- **A no-root prime certifies that `R` has no rational root.** -/
theorem noRootPrime_spec {R : Poly ℚ} {q : ℕ} (h : noRootPrime R = some q) (a : ℚ) :
    (toPoly R).eval a ≠ 0 := by
  have hq : q.Prime := prime_of_mem_smallPrimes (List.mem_of_mem_take (List.mem_of_find?_eq_some h))
  have : Fact q.Prime := ⟨hq⟩
  have hcert := List.find?_some h
  simp only [noRootMod, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range] at hcert
  obtain ⟨hlc, hall⟩ := hcert
  set c := contentScale R
  set n := R.natDegree
  have hlast : (intCoeffs R).getLastD 0 = (c * R.coeff n).num := by
    rw [intCoeffs, List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_range]
    rfl
  rw [hlast] at hlc
  have hR : toPoly R ≠ 0 := by
    intro h0
    apply hlc
    rw [coeff_toPoly, h0, Polynomial.coeff_zero, MulZeroClass.mul_zero, Rat.num_zero, Int.zero_emod]
  have hc : c ≠ 0 := contentScale_ne_zero hR
  -- the integer polynomial `P = c·R`
  set Q := Polynomial.C c * toPoly R
  have hQ : Q ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    refine ⟨(c * R.coeff k).num, ?_⟩
    rw [Polynomial.coeff_C_mul, eq_intCast, ← coeff_toPoly, ← contentScale_isInt R k]
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.mp hQ
  have hcoeff : ∀ k, P.coeff k = (c * R.coeff k).num := by
    intro k
    have := congrArg (fun p => p.coeff k) hP
    simp only [Polynomial.coeff_map, eq_intCast, Q, Polynomial.coeff_C_mul] at this
    rw [← coeff_toPoly, contentScale_isInt R k] at this
    exact_mod_cast this
  have hdeg : P.natDegree = n := by
    have := Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) P
    rw [hP, Polynomial.natDegree_C_mul hc, ← natDegree_toPoly] at this
    exact this.symm
  have hlcP : P.leadingCoeff = (c * R.coeff n).num := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff]
  have hlc' : ((P.leadingCoeff : ℤ) : ZMod q) ≠ 0 := by
    rw [hlcP, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hd => hlc (Int.emod_eq_zero_of_dvd hd)
  have hlist : intCoeffs R = (List.range (n + 1)).map P.coeff :=
    List.map_congr_left fun k _ => (hcoeff k).symm
  set φ := Int.castRingHom (ZMod q)
  have hno : ∀ x : ZMod q, (P.map φ).eval x ≠ 0 := by
    intro x hx
    apply hall x.val (ZMod.val_lt x)
    have hcast : ((evalModZ (intCoeffs R) (x.val : ℤ) q : ℤ) : ZMod q) = 0 := by
      rw [evalModZ_cast, foldr_horner, ← hx,
        Polynomial.eval_eq_sum_range' (n := n + 1) ((Polynomial.natDegree_map_le).trans_lt
          (by omega)), hlist, List.map_map, List.length_map, List.length_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp [φ, Polynomial.coeff_map]
    obtain ⟨c0, L, hL⟩ := List.exists_cons_of_ne_nil (by simp [intCoeffs] : intCoeffs R ≠ [])
    rw [hL] at hcast ⊢
    obtain ⟨h0, hlt⟩ := evalModZ_nonneg_lt (c := c0) (L := L) (x := (x.val : ℤ)) hq.pos
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    exact Int.eq_zero_of_dvd_of_nonneg_of_lt h0 hlt hcast
  have := eval_ne_zero_of_noRoot_zmod hlc' hno a
  rw [hP, Polynomial.eval_mul, Polynomial.eval_C] at this
  exact fun h0 => this (by rw [h0, MulZeroClass.mul_zero])

end Risch.Poly
