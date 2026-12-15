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

namespace Risch.GC.C5

open CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

/-- The `q`-integral polynomials over `ℚ` (`CompPoly`), a subring. -/
noncomputable def PI : Subring (Poly ℚ) :=
  ((Polynomial.mapRingHom (Zq q).subtype).range).comap (CPolynomial.ringEquiv (R := ℚ) : Poly ℚ →+* ℚ[X])

lemma mem_PI {a : Poly ℚ} : a ∈ PI q ↔ ∃ a' : (Zq q)[X], Lift q (tp a) a' := by
  simp only [PI, Subring.mem_comap, RingHom.mem_range, Polynomial.coe_mapRingHom, Lift, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, CPolynomial.ringEquiv_apply]
  exact ⟨fun ⟨a', h⟩ => ⟨a', h.symm⟩, fun ⟨a', h⟩ => ⟨a', h.symm⟩⟩

/-- The total coefficientwise reduction of a `CompPoly` polynomial. -/
noncomputable def rc (a : Poly ℚ) : Poly (ZMod q) := (CPolynomial.ringEquiv (R := ZMod q)).symm (rPoly q (tp a))

lemma tp_rc (a : Poly ℚ) : tp (rc q a) = rPoly q (tp a) := by
  rw [rc, ← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

lemma rc_eq_map {a : Poly ℚ} {a' : (Zq q)[X]} (h : Lift q (tp a) a') : tp (rc q a) = a'.map (σq q) := by
  rw [tp_rc, rPoly_of_lift q h]

lemma rc_mul {a b : Poly ℚ} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a * b) = rc q a * rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a * b)) (a' * b') := by rw [CPolynomial.toPoly_mul]; exact lift_mul q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mul, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_mul]

lemma rc_add {a b : Poly ℚ} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a + b) = rc q a + rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a + b)) (a' + b') := by rw [CPolynomial.toPoly_add]; exact lift_add q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_add, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_add]

lemma rc_sub {a b : Poly ℚ} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a - b) = rc q a - rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a - b)) (a' - b') := by rw [CPolynomial.toPoly_sub]; exact lift_sub q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_sub, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_sub]

lemma rc_neg {a : Poly ℚ} (ha : a ∈ PI q) : rc q (-a) = -rc q a := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  have h1 : Lift q (tp (-a)) (-a') := by rw [CPolynomial.toPoly_neg]; exact lift_neg q ha'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_neg, rc_eq_map q h1, rc_eq_map q ha', Polynomial.map_neg]

lemma rc_zero : rc q 0 = 0 := by
  apply CPolynomial.toPoly_injective; rw [tp_rc, CPolynomial.toPoly_zero, CPolynomial.toPoly_zero]
  ext i; rw [coeff_rPoly]; simp

lemma rc_one : rc q 1 = 1 := by
  apply CPolynomial.toPoly_injective; rw [tp_rc, CPolynomial.toPoly_one, CPolynomial.toPoly_one]
  ext i; rw [coeff_rPoly, coeff_one, coeff_one]; split_ifs <;> simp

lemma rc_derivative {a : Poly ℚ} (ha : a ∈ PI q) :
    rc q (CPolynomial.derivative a) = CPolynomial.derivative (rc q a) := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  have h1 : Lift q (tp (CPolynomial.derivative a)) (derivative a') := by
    rw [CPolynomial.derivative_toPoly]; exact lift_derivative q ha'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.derivative_toPoly, rc_eq_map q h1, rc_eq_map q ha', Polynomial.derivative_map]

end Risch.GC.C5
