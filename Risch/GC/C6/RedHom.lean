import Risch.GC.C5.Sound

/-!
# ADR 0065 C6-7a: C5a's reduction core, generic over a reduction datum

C5a's base layer (`Risch/GC/C5/RedHom.lean`) with `ℚ`, `Zq q`, `σq q` and the `Rat` cast replaced by a
**`RedData K Fk`**: a subring `S` of a field `K` (the integral elements), a ring hom `φ : S →+* Fk` to a field (the
reduction), a total map `ρ : K → Fk` that agrees with `φ` on `S`, and the local-ring property (an integral element with
nonzero reduction has an integral inverse), with a computable membership test `isIn`. `RedData.ofQ q` recovers C5a's data; `RedData.ofPrime R hR` is a degree-one
prime of `K` (`R.Realizes σ`).
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial

namespace Risch.GC.C6

local notation "tp" => CPolynomial.toPoly

/-- **A reduction datum.** -/
structure RedData (K Fk : Type) [Field K] [Field Fk] where
  S : Subring K
  φ : S →+* Fk
  ρ : K → Fk
  ρ_eq : ∀ (x : K) (hx : x ∈ S), ρ x = φ ⟨x, hx⟩
  inv_mem : ∀ (x : K) (hx : x ∈ S), φ ⟨x, hx⟩ ≠ 0 → x⁻¹ ∈ S
  /-- A computable membership test (what the run evaluates). -/
  isIn : K → Bool
  isIn_iff : ∀ x, isIn x = true ↔ x ∈ S

variable {K Fk : Type} [Field K] [DecidableEq K] [Field Fk] [DecidableEq Fk] (q : RedData K Fk)

lemma RedData.ρ_zero : q.ρ 0 = 0 := by rw [q.ρ_eq 0 q.S.zero_mem]; exact map_zero q.φ
lemma RedData.ρ_one : q.ρ 1 = 1 := by rw [q.ρ_eq 1 q.S.one_mem]; exact map_one q.φ

/-- The total coefficientwise reduction of a polynomial. -/
noncomputable def rPoly (p : K[X]) : Fk[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (q.ρ (p.coeff i)) * X ^ i

lemma coeff_rPoly (p : K[X]) (i : ℕ) : (rPoly q p).coeff i = q.ρ (p.coeff i) := by
  rw [rPoly, finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), q.ρ_zero]

/-- `a` is the image of a polynomial over `S`. -/
def Lift (p : K[X]) (p' : (q.S)[X]) : Prop := p = p'.map q.S.subtype

lemma rPoly_of_lift {p : K[X]} {p' : (q.S)[X]} (h : Lift q p p') : rPoly q p = p'.map q.φ := by
  ext i
  rw [coeff_rPoly, coeff_map, h, coeff_map]
  exact q.ρ_eq _ _

lemma lift_add {p r : K[X]} {p' r' : (q.S)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p + r) (p' + r') := by
  rw [Lift, Polynomial.map_add, ← hp, ← hr]
lemma lift_mul {p r : K[X]} {p' r' : (q.S)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p * r) (p' * r') := by
  rw [Lift, Polynomial.map_mul, ← hp, ← hr]
lemma lift_sub {p r : K[X]} {p' r' : (q.S)[X]} (hp : Lift q p p') (hr : Lift q r r') : Lift q (p - r) (p' - r') := by
  rw [Lift, Polynomial.map_sub, ← hp, ← hr]
lemma lift_neg {p : K[X]} {p' : (q.S)[X]} (hp : Lift q p p') : Lift q (-p) (-p') := by
  rw [Lift, Polynomial.map_neg, ← hp]
lemma lift_derivative {p : K[X]} {p' : (q.S)[X]} (hp : Lift q p p') :
    Lift q (derivative p) (derivative p') := by
  unfold Lift at hp ⊢; rw [hp, Polynomial.derivative_map]
lemma lift_zero : Lift q 0 0 := by rw [Lift, Polynomial.map_zero]
lemma lift_one : Lift q 1 1 := by rw [Lift, Polynomial.map_one]
lemma lift_X : Lift q X X := by rw [Lift, Polynomial.map_X]
lemma lift_pow {p : K[X]} {p' : (q.S)[X]} (hp : Lift q p p') (n : ℕ) : Lift q (p ^ n) (p' ^ n) := by
  rw [Lift, Polynomial.map_pow, ← hp]

/-- The integral polynomials (`CompPoly`), a subring. -/
noncomputable def PI : Subring (Poly K) :=
  ((Polynomial.mapRingHom q.S.subtype).range).comap (CPolynomial.ringEquiv (R := K) : Poly K →+* K[X])

lemma mem_PI {a : Poly K} : a ∈ PI q ↔ ∃ a' : (q.S)[X], Lift q (tp a) a' := by
  simp only [PI, Subring.mem_comap, RingHom.mem_range, Polynomial.coe_mapRingHom, Lift, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, CPolynomial.ringEquiv_apply]
  exact ⟨fun ⟨a', h⟩ => ⟨a', h.symm⟩, fun ⟨a', h⟩ => ⟨a', h.symm⟩⟩

/-- The total coefficientwise reduction of a `CompPoly` polynomial. -/
noncomputable def rc (a : Poly K) : Poly Fk := (CPolynomial.ringEquiv (R := Fk)).symm (rPoly q (tp a))

lemma tp_rc (a : Poly K) : tp (rc q a) = rPoly q (tp a) := by
  rw [rc, ← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

lemma rc_eq_map {a : Poly K} {a' : (q.S)[X]} (h : Lift q (tp a) a') : tp (rc q a) = a'.map q.φ := by
  rw [tp_rc, rPoly_of_lift q h]

lemma rc_mul {a b : Poly K} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a * b) = rc q a * rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a * b)) (a' * b') := by rw [CPolynomial.toPoly_mul]; exact lift_mul q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mul, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_mul]

lemma rc_add {a b : Poly K} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a + b) = rc q a + rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a + b)) (a' + b') := by rw [CPolynomial.toPoly_add]; exact lift_add q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_add, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_add]

lemma rc_sub {a b : Poly K} (ha : a ∈ PI q) (hb : b ∈ PI q) : rc q (a - b) = rc q a - rc q b := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  obtain ⟨b', hb'⟩ := (mem_PI q).1 hb
  have hab : Lift q (tp (a - b)) (a' - b') := by rw [CPolynomial.toPoly_sub]; exact lift_sub q ha' hb'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_sub, rc_eq_map q hab, rc_eq_map q ha', rc_eq_map q hb', Polynomial.map_sub]

lemma rc_neg {a : Poly K} (ha : a ∈ PI q) : rc q (-a) = -rc q a := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  have h1 : Lift q (tp (-a)) (-a') := by rw [CPolynomial.toPoly_neg]; exact lift_neg q ha'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_neg, rc_eq_map q h1, rc_eq_map q ha', Polynomial.map_neg]

lemma rc_zero : rc q 0 = 0 := by
  apply CPolynomial.toPoly_injective; rw [tp_rc, CPolynomial.toPoly_zero, CPolynomial.toPoly_zero]
  ext i; rw [coeff_rPoly]; simp [q.ρ_zero]

lemma rc_one : rc q 1 = 1 := by
  apply CPolynomial.toPoly_injective; rw [tp_rc, CPolynomial.toPoly_one, CPolynomial.toPoly_one]
  ext i; rw [coeff_rPoly, coeff_one, coeff_one]; split_ifs <;> simp [q.ρ_zero, q.ρ_one]

lemma rc_derivative {a : Poly K} (ha : a ∈ PI q) :
    rc q (CPolynomial.derivative a) = CPolynomial.derivative (rc q a) := by
  obtain ⟨a', ha'⟩ := (mem_PI q).1 ha
  have h1 : Lift q (tp (CPolynomial.derivative a)) (derivative a') := by
    rw [CPolynomial.derivative_toPoly]; exact lift_derivative q ha'
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.derivative_toPoly, rc_eq_map q h1, rc_eq_map q ha', Polynomial.derivative_map]

end Risch.GC.C6
