import Risch.JacK.Hensel
import Mathlib.Data.ZMod.Units
import Risch.Jac.V8Model

/-!
# ADR 0027 K6 (F9): `henselSqrt` converges

`henselSqrt_spec`: for `p` odd, `d` a `p`-adic unit and `s² ≡ d (mod p)`, the `n` Newton steps mod
`p^n` from `s` give `sk` with `p^n ∣ sk − ρ` in `ℤ_p`, where `ρ` is the square root of `d` with
`ρ ≡ s`. Each step squares the error: `x' − ρ ∈ (x − ρ)²ℤ_p + p^nℤ_p`.
-/

namespace Risch.JacK

open Risch Risch.Tor Risch.Jac

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- `foldl` ignoring the index is iteration. -/
lemma foldl_range_eq_iterate {α : Type*} (f : α → α) (a : α) :
    ∀ n, (List.range n).foldl (fun x _ => f x) a = f^[n] a
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_iterate f a n,
      Function.iterate_succ_apply']
    rfl

lemma p_dvd_sub_of_red {x y : ℤ_[p]} (h : red x = red y) : (p : ℤ_[p]) ∣ x - y := by
  have : x - y ∈ RingHom.ker red := by rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at this
  exact Ideal.mem_span_singleton.1 this

/-- The reduction of `d` mod `p^n`, as an integer, is `ρ²` mod `p^n`. -/
lemma dvd_dk_sub {d : ℚ} (hdi : pInt p d = true) {ρ : ℤ_[p]} (hρ : (ρ : ℚ_[p]) ^ 2 = d) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ (((modP (p ^ n) d).val : ℤ) : ℤ_[p]) - ρ ^ 2 := by
  have hden : ¬ p ∣ d.den := (pInt_iff d).1 hdi
  have hcop : Nat.Coprime d.den (p ^ n) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hden))
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set dk := (modP (p ^ n) d).val
  -- `dk · den ≡ num (mod p^n)`
  have hz : (((dk : ℤ) * d.den - d.num : ℤ) : ZMod (p ^ n)) = 0 := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id', id, modP, mul_assoc, ZMod.inv_mul_of_unit _
      ((ZMod.isUnit_iff_coprime _ _).2 hcop), mul_one, sub_self]
  have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
  have hdvd := map_dvd (Int.castRingHom ℤ_[p]) hdvdZ
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_sub, Int.cast_mul] at hdvd
  -- `ρ²·den = num`
  have hnum : ρ ^ 2 * (d.den : ℤ_[p]) = (d.num : ℤ_[p]) := by
    apply PadicInt.coe_inj.1
    have := congrArg (fun q : ℚ => (q : ℚ_[p])) (Rat.mul_den_eq_num d)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    push_cast
    rw [hρ]; exact this
  have hu : IsUnit (d.den : ℤ_[p]) := by
    rw [isUnit_iff_red, map_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hden
  have hdvd' : (p : ℤ_[p]) ^ n ∣ (((dk : ℤ) : ℤ_[p]) - ρ ^ 2) * d.den := by
    rw [sub_mul, hnum]; push_cast at hdvd ⊢; exact hdvd
  exact (hu.dvd_mul_right).1 hdvd'

/-- One Newton step mod `p^n` (the body of `henselSqrt`). -/
def hstep (p : ℕ) (d : ℚ) (n : ℕ) (x : ℤ) : ℤ :=
  (x - (x * x - ((modP (p ^ n) d : ZMod (p ^ n)).val : ℤ)) *
    ((((2 * x : ℤ) : ZMod (p ^ n))⁻¹).val : ℤ)) % ((p : ℤ) ^ n)

lemma henselSqrt_eq (d : ℚ) (s n : ℕ) : henselSqrt p d s n = (hstep p d n)^[n] (s : ℤ) := by
  unfold henselSqrt
  rw [← foldl_range_eq_iterate]
  rfl

/-- **One step squares the error.** -/
lemma hstep_spec (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) {ρ : ℤ_[p]}
    (hρ : (ρ : ℚ_[p]) ^ 2 = d) (hρu : red ρ ≠ 0) {n : ℕ} {x : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hx : (p : ℤ_[p]) ^ m ∣ (x : ℤ_[p]) - ρ) :
    (p : ℤ_[p]) ^ (min (2 * m) n) ∣ ((hstep p d n x : ℤ) : ℤ_[p]) - ρ := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  -- `p ∤ x`
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro h
    have h1 : (p : ℤ_[p]) ∣ (x : ℤ_[p]) := by
      have := map_dvd (Int.castRingHom ℤ_[p]) h; simpa using this
    have h2 : (p : ℤ_[p]) ∣ (x : ℤ_[p]) - ρ := (dvd_pow_self _ (by omega)).trans hx
    have h3 : (p : ℤ_[p]) ∣ ρ := by
      have := dvd_sub h1 h2; rwa [sub_sub_cancel] at this
    apply hρu
    obtain ⟨c, hc⟩ := h3
    rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  -- `2x` is a unit mod `p^n`
  have h2x : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases hpZ.dvd_or_dvd h with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
    · exact hpx h
  have hunit : IsUnit (((2 * x : ℤ)) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).2 h2x)
  set inv := (((2 * x : ℤ) : ZMod (p ^ n))⁻¹).val
  set dk := (modP (p ^ n) d).val
  have hinvZ : (((p ^ n : ℕ) : ℤ)) ∣ 2 * x * inv - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_val, ZMod.cast_id', id, ZMod.mul_inv_of_unit _ hunit, Int.cast_one, sub_self]
  have hinv : (p : ℤ_[p]) ^ n ∣ 2 * (x : ℤ_[p]) * (inv : ℤ_[p]) - 1 := by
    have := map_dvd (Int.castRingHom ℤ_[p]) hinvZ; simp only [eq_intCast] at this; push_cast at this; exact this
  have hdk := dvd_dk_sub hdi hρ n
  set a := x - (x * x - (dk : ℤ)) * (inv : ℤ)
  have hmodZ : ((p : ℤ) ^ n) ∣ a - hstep p d n x := by
    have h' : hstep p d n x = a % ((p : ℤ) ^ n) := rfl
    rw [h', Int.emod_def, sub_sub_cancel]; exact dvd_mul_right _ _
  have hmod : (p : ℤ_[p]) ^ n ∣ (a : ℤ_[p]) - (hstep p d n x : ℤ_[p]) := by
    have := map_dvd (Int.castRingHom ℤ_[p]) hmodZ; simp only [eq_intCast] at this; push_cast at this; exact this
  -- the error identity
  have key : ((hstep p d n x : ℤ) : ℤ_[p]) - ρ = ((x : ℤ_[p]) - ρ) ^ 2 * (inv : ℤ_[p]) -
      ((x : ℤ_[p]) - ρ) * (2 * (x : ℤ_[p]) * (inv : ℤ_[p]) - 1) +
      (((dk : ℤ) : ℤ_[p]) - ρ ^ 2) * (inv : ℤ_[p]) - ((a : ℤ_[p]) - (hstep p d n x : ℤ_[p])) := by
    simp only [a]; push_cast; ring
  rw [key]
  have hle1 : min (2 * m) n ≤ 2 * m := min_le_left _ _
  have hle2 : min (2 * m) n ≤ n := min_le_right _ _
  refine dvd_sub (dvd_add (dvd_sub ?_ ?_) ?_) ?_
  · refine (pow_dvd_pow _ hle1).trans (dvd_mul_of_dvd_left ?_ _)
    rw [show 2 * m = m * 2 by ring, pow_mul]
    exact pow_dvd_pow_of_dvd hx 2
  · exact (pow_dvd_pow _ hle2).trans (dvd_mul_of_dvd_right hinv _)
  · exact (pow_dvd_pow _ hle2).trans (dvd_mul_of_dvd_left (by exact_mod_cast hdk) _)
  · exact (pow_dvd_pow _ hle2).trans hmod

/-- **`henselSqrt` converges to `ρ`.** -/
theorem henselSqrt_spec (hp2 : p ≠ 2) {d : ℚ} (hdi : pInt p d = true) (hd0 : modP p d ≠ 0)
    {s : ℕ} {ρ : ℤ_[p]} (hρ : (ρ : ℚ_[p]) ^ 2 = d) (hρs : red ρ = s) {n : ℕ} (hn : 1 ≤ n) :
    (p : ℤ_[p]) ^ n ∣ ((henselSqrt p d s n : ℤ) : ℤ_[p]) - ρ := by
  obtain ⟨z, hz, hzr⟩ := exists_ratInt' (p := p) hdi
  have hρz : ρ ^ 2 = z := PadicInt.coe_inj.1 (by push_cast; rw [hρ, hz])
  have hρu : red ρ ≠ 0 := by
    intro h0
    apply hd0
    rw [← hzr, ← hρz, map_pow, h0, zero_pow two_ne_zero]
  have hinv : ∀ j, (p : ℤ_[p]) ^ (min (2 ^ j) n) ∣ (((hstep p d n)^[j] (s : ℤ) : ℤ) : ℤ_[p]) - ρ := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Function.iterate_zero, id]
      rw [min_eq_left hn, pow_one]
      have := p_dvd_sub_of_red (p := p) (x := ((s : ℤ) : ℤ_[p])) (y := ρ) (by
        rw [hρs, map_intCast]; push_cast; rfl)
      exact this
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h := hstep_spec hp2 hdi hρ hρu (n := n) (m := min (2 ^ j) n)
        (by have := Nat.one_le_two_pow (n := j); omega) ih
      rwa [show min (2 * min (2 ^ j) n) n = min (2 ^ (j + 1)) n by
        rw [pow_succ]; omega] at h
  have := hinv n
  rwa [min_eq_right (Nat.lt_two_pow_self).le, ← henselSqrt_eq] at this

end Risch.JacK
