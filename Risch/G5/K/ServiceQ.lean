import Risch.G5.K.Defs
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Risch.NatFindImpl

/-!
# ADR 0057 amendment D (K0-3), K0-R3: ℚ's degree-1-prime service

Appendix D.1's text (A.8's preview, restated; `least` added), verbatim, with its proofs: the least
prime `p > B` with `p ≡ 1 (mod max n 1)`; `isInt` reads the denominator, `res` is `num · den⁻¹`
mod `p`. Realized by the canonical `ℚ → ℚ_p`.
-/

namespace Risch.GC.K

/-- **K0-R3 (A.8's preview, restated; `least` added).** ℚ's service: the least prime `p > B` with
`p ≡ 1 (mod max n 1)`; `isInt` reads the denominator, `res` is `num · den⁻¹` mod `p`. -/
def ratRes (p : ℕ) (a : ℚ) : ZMod p := (a.num : ZMod p) * ((a.den : ZMod p))⁻¹

theorem exists_prime_gt_mod (B n : ℕ) : ∃ p, B < p ∧ p.Prime ∧ p % max n 1 = 1 % max n 1 := by
  obtain ⟨p, hp, hB, hm⟩ := Nat.exists_prime_gt_modEq_one (k := max n 1) B (by omega)
  exact ⟨p, hB, hp, hm⟩

def findPrime (B n : ℕ) : ℕ := Nat.find (exists_prime_gt_mod B n)

section Proofs

variable {p : ℕ} [Fact p.Prime]

/-- `p`-integrality of a rational is `p ∤ den`. -/
theorem norm_rat_le_one_iff (q : ℚ) : ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  refine ⟨fun h hd => ?_, Padic.norm_rat_le_one⟩
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hn
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
    have := Nat.dvd_gcd h1 hd
    rw [q.reduced.gcd_eq_one] at this
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp this)
  have hn1 : padicNorm p (q.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
  have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdlt : padicNorm p (q.den : ℚ) < 1 := by
    have h' := (padicNorm.dvd_iff_norm_le (p := p) (n := 1) (z := (q.den : ℤ))).mp
      (by simpa using Int.natCast_dvd_natCast.mpr hd)
    have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : (p : ℚ) ^ (-(1 : ℤ)) < 1 := by
      rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp1
    exact lt_of_le_of_lt (by simpa using h') this
  have hdpos : 0 < padicNorm p (q.den : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hd0).symm
  rw [Padic.eq_padicNorm, ← Rat.num_div_den q, padicNorm.div, hn1] at h
  have : (1 : ℚ) < 1 / padicNorm p (q.den : ℚ) := by
    rw [lt_div_iff₀ hdpos]; simpa using hdlt
  exact absurd (by exact_mod_cast h) (not_le.mpr this)

/-- The residue of a `p`-integral rational is `num · den⁻¹` mod `p`. -/
theorem toZMod_rat (q : ℚ) (h : ‖(q : ℚ_[p])‖ ≤ 1) :
    PadicInt.toZMod (⟨(q : ℚ_[p]), h⟩ : ℤ_[p]) = ratRes p q := by
  have hd : ¬ p ∣ q.den := (norm_rat_le_one_iff q).mp h
  have hden : ((q.den : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hd
  set z : ℤ_[p] := ⟨(q : ℚ_[p]), h⟩ with hz
  have e : z * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
    apply Subtype.ext
    have := congrArg (fun r : ℚ => (r : ℚ_[p])) (Rat.mul_den_eq_num q)
    push_cast at this
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast]
    exact this
  have := congrArg PadicInt.toZMod e
  rw [map_mul, map_natCast, map_intCast] at this
  rw [ratRes, ← this, mul_assoc, mul_inv_cancel₀ hden, mul_one]

end Proofs

theorem findPrime_spec (B n : ℕ) :
    B < findPrime B n ∧ (findPrime B n).Prime ∧ findPrime B n % max n 1 = 1 % max n 1 :=
  Nat.find_spec (exists_prime_gt_mod B n)

theorem findPrime_le (B n m : ℕ) (h : B < m ∧ m.Prime ∧ m % max n 1 = 1 % max n 1) :
    findPrime B n ≤ m :=
  Nat.find_min' _ h

def degOnePrimeQ : DegOnePrimeSystem ℚ where
  find B n := ⟨findPrime B n, fun a => a.den % findPrime B n != 0, ratRes (findPrime B n)⟩
  prime B n := (Nat.find_spec (exists_prime_gt_mod B n)).2.1
  gt B n := (Nat.find_spec (exists_prime_gt_mod B n)).1
  cong B n hn := by
    have h : findPrime B n % max n 1 = 1 % max n 1 := (Nat.find_spec (exists_prime_gt_mod B n)).2.2
    have hm : max n 1 = n := by omega
    show findPrime B n % n = 1 % n
    rwa [hm] at h
  realizes B n := by
    haveI : Fact (findPrime B n).Prime := ⟨(findPrime_spec B n).2.1⟩
    refine ⟨Rat.castHom _, ⟨fun a => ?_, fun a h => ?_⟩⟩
    · show (a.den % findPrime B n != 0) = true ↔ ‖((a : ℚ) : ℚ_[findPrime B n])‖ ≤ 1
      rw [norm_rat_le_one_iff, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
    · exact toZMod_rat a h
  cofinite n a ha := by
    refine ⟨a.den + a.num.natAbs, fun B hB => ?_⟩
    have hgt := (findPrime_spec B n).1
    have hp := (findPrime_spec B n).2.1
    have hden : ¬ findPrime B n ∣ a.den := fun hd =>
      absurd (Nat.le_of_dvd a.den_pos hd) (by omega)
    have hnum : ¬ findPrime B n ∣ a.num.natAbs := fun hd =>
      absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)) hd) (by omega)
    refine ⟨?_, ?_⟩
    · show (a.den % findPrime B n != 0) = true
      rw [bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]; exact hden
    · show ratRes (findPrime B n) a ≠ 0
      haveI : Fact (findPrime B n).Prime := ⟨hp⟩
      have h1 : ((a.num : ZMod (findPrime B n))) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact fun h => hnum (Int.natCast_dvd.mp h)
      have h2 : ((a.den : ZMod (findPrime B n))) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hden
      exact mul_ne_zero h1 (inv_ne_zero h2)
  least B n p hB hp := by
    show findPrime p n = findPrime B n
    have hs := findPrime_spec B n
    have hs' := findPrime_spec p n
    apply le_antisymm
    · exact findPrime_le p n _ ⟨hp, hs.2.1, hs.2.2⟩
    · exact findPrime_le B n _ ⟨by omega, hs'.2.1, hs'.2.2⟩

end Risch.GC.K
