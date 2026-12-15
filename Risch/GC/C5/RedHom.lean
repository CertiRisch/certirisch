import Risch.GC.C5.Sound

/-!
# ADR 0065 C5a-S2, the base layer: reduction at `q` as a ring map on `q`-integral data

* `Zq q`: the rationals whose denominator is prime to `q`, a subring of `ℚ`; `σq : Zq q →+* ZMod q` (`Rat.cast`).
* `Lift a a'`: `a : Poly ℚ` is the image of `a' : (Zq q)[X]`. Lifts are closed under ring operations and `derivative`.
* `rPc a`: the coefficientwise reduction of `a` (total); on a lift it is `a'.map σq`, so it respects every ring operation
  there.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C5

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

lemma den_ne_of_dvd {a b : ℕ} (h : a ∣ b) (hb : (b : ZMod q) ≠ 0) : (a : ZMod q) ≠ 0 := by
  obtain ⟨k, rfl⟩ := h
  intro ha; apply hb; rw [Nat.cast_mul, ha, zero_mul]

/-- The `q`-integral rationals. -/
def Zq : Subring ℚ where
  carrier := {r | ((r.den : ℕ) : ZMod q) ≠ 0}
  mul_mem' {a b} ha hb := den_ne_of_dvd q (Rat.mul_den_dvd a b) (by rw [Nat.cast_mul]; exact mul_ne_zero ha hb)
  one_mem' := by simp
  add_mem' {a b} ha hb := den_ne_of_dvd q (Rat.add_den_dvd a b) (by rw [Nat.cast_mul]; exact mul_ne_zero ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma mem_Zq {r : ℚ} : r ∈ Zq q ↔ ((r.den : ℕ) : ZMod q) ≠ 0 := Iff.rfl

/-- Reduction mod `q` on `q`-integral rationals. -/
def σq : Zq q →+* ZMod q where
  toFun r := ((r : ℚ) : ZMod q)
  map_one' := by simp
  map_mul' a b := by simp only [Subring.coe_mul]; exact Rat.cast_mul_of_ne_zero a.2 b.2
  map_zero' := by simp
  map_add' a b := by simp only [Subring.coe_add]; exact Rat.cast_add_of_ne_zero a.2 b.2

/-- The total coefficientwise reduction of a `ℚ`-polynomial. -/
noncomputable def rPoly (p : ℚ[X]) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff i : ℚ) : ZMod q) * X ^ i

lemma coeff_rPoly (p : ℚ[X]) (i : ℕ) : (rPoly q p).coeff i = ((p.coeff i : ℚ) : ZMod q) := by
  rw [rPoly, finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), Rat.cast_zero]

/-- `a` is the image of a polynomial over `Zq`. -/
def Lift (p : ℚ[X]) (p' : (Zq q)[X]) : Prop := p = p'.map (Zq q).subtype

lemma rPoly_of_lift {p : ℚ[X]} {p' : (Zq q)[X]} (h : Lift q p p') : rPoly q p = p'.map (σq q) := by
  ext i
  rw [coeff_rPoly, coeff_map, h, coeff_map]
  rfl

lemma lift_add {p r : ℚ[X]} {p' r' : (Zq q)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p + r) (p' + r') := by
  rw [Lift, Polynomial.map_add, ← hp, ← hr]
lemma lift_mul {p r : ℚ[X]} {p' r' : (Zq q)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p * r) (p' * r') := by
  rw [Lift, Polynomial.map_mul, ← hp, ← hr]
lemma lift_sub {p r : ℚ[X]} {p' r' : (Zq q)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p - r) (p' - r') := by
  rw [Lift, Polynomial.map_sub, ← hp, ← hr]
lemma lift_neg {p : ℚ[X]} {p' : (Zq q)[X]} (hp : Lift q p p') : Lift q (-p) (-p') := by
  rw [Lift, Polynomial.map_neg, ← hp]
lemma lift_derivative {p : ℚ[X]} {p' : (Zq q)[X]} (hp : Lift q p p') :
    Lift q (derivative p) (derivative p') := by
  unfold Lift at hp ⊢; rw [hp, Polynomial.derivative_map]
lemma lift_zero : Lift q 0 0 := by rw [Lift, Polynomial.map_zero]
lemma lift_one : Lift q 1 1 := by rw [Lift, Polynomial.map_one]
lemma lift_X : Lift q X X := by rw [Lift, Polynomial.map_X]
lemma lift_pow {p : ℚ[X]} {p' : (Zq q)[X]} (hp : Lift q p p') (k : ℕ) : Lift q (p ^ k) (p' ^ k) := by
  rw [Lift, Polynomial.map_pow, ← hp]

end Risch.GC.C5
