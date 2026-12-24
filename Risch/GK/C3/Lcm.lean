import Risch.GK.C3.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3: the gcd reduction and the lcm fold of `derivC` (C3-S1/S2, step A3)

Ported from `Risch/GC/C3/Lcm.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

* `gcd_split`: with `g` the normalized gcd, `a = g·a₁`, `b = g·b₁`, `a₁, b₁` coprime;
* `red_facts`: `coord`'s reduction gives `num/den` in lowest terms;
* `lcmP_facts`, `fold_facts`, `fold2_facts`: the fold is a common multiple of the denominators, nonzero, and divides
  every common multiple.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding fold2_facts fold_facts gcd_split lcmP_facts red_facts tp_monicP


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly

local notation "tp" => CPolynomial.toPoly

/-- **The normalized gcd** splits `a` and `b` into coprime cofactors. -/
lemma gcd_split (a b : (Poly K)) (hb : tp b ≠ 0) :
    tp (CPolynomial.normXgcd a b).1 ≠ 0 ∧
      tp (CPolynomial.normXgcd a b).1 * (tp a / tp (CPolynomial.normXgcd a b).1) = tp a ∧
      tp (CPolynomial.normXgcd a b).1 * (tp b / tp (CPolynomial.normXgcd a b).1) = tp b ∧
      IsCoprime (tp a / tp (CPolynomial.normXgcd a b).1) (tp b / tp (CPolynomial.normXgcd a b).1) := by
  classical
  set g := tp (CPolynomial.normXgcd a b).1
  have hg : g = normalize (EuclideanDomain.gcd (tp a) (tp b)) := CPolynomial.normXgcd_fst_toPoly a b
  have hG0 : EuclideanDomain.gcd (tp a) (tp b) ≠ 0 := fun h => hb (EuclideanDomain.gcd_eq_zero_iff.1 h).2
  have hassoc : Associated g (EuclideanDomain.gcd (tp a) (tp b)) := hg ▸ normalize_associated _
  have hg0 : g ≠ 0 := fun h => hG0 (hassoc.eq_zero_iff.1 h)
  have hga : g ∣ tp a := hassoc.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgb : g ∣ tp b := hassoc.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have ha1 := EuclideanDomain.mul_div_cancel' hg0 hga
  have hb1 := EuclideanDomain.mul_div_cancel' hg0 hgb
  refine ⟨hg0, ha1, hb1, isCoprime_of_irreducible_dvd (fun h => hb (by rw [← hb1, h.2, mul_zero]))
    fun p hp hpa hpb => ?_⟩
  have h1 : p * g ∣ tp a := by rw [← ha1, mul_comm p]; exact mul_dvd_mul_left _ hpa
  have h2 : p * g ∣ tp b := by rw [← hb1, mul_comm p]; exact mul_dvd_mul_left _ hpb
  have h3 : p * g ∣ g := (EuclideanDomain.dvd_gcd h1 h2).trans hassoc.symm.dvd
  have h4 : g * p ∣ g * 1 := by rw [mul_one, mul_comm]; exact h3
  exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).1 h4))

/-- `coord`'s reduction: `num/den` in lowest terms, with a nonzero denominator. -/
lemma red_facts (num den : (Poly K)) (hden : tp den ≠ 0) :
    let c : (Poly K) × (Poly K) := if num = 0 then (0, 1) else
      (num / (CPolynomial.normXgcd num den).1, den / (CPolynomial.normXgcd num den).1)
    tp c.2 ≠ 0 ∧ tp c.1 * tp den = tp num * tp c.2 ∧ IsCoprime (tp c.1) (tp c.2) := by
  intro c
  by_cases h0 : num = 0
  · simp only [c, if_pos h0, CPolynomial.toPoly_zero, CPolynomial.toPoly_one, h0]
    exact ⟨one_ne_zero, by ring, isCoprime_zero_left.2 isUnit_one⟩
  simp only [c, if_neg h0, Risch.Poly.toPoly_div']
  obtain ⟨hg0, ha1, hb1, hcop⟩ := gcd_split num den hden
  refine ⟨fun h => hden (by rw [← hb1, h, mul_zero]), ?_, hcop⟩
  set g := tp (CPolynomial.normXgcd num den).1
  calc tp num / g * tp den = tp num / g * (g * (tp den / g)) := by rw [hb1]
    _ = g * (tp num / g) * (tp den / g) := by ring
    _ = tp num * (tp den / g) := by rw [ha1]

lemma tp_monicP (p : (Poly K)) : tp (monicP p) = Polynomial.C (tp p).leadingCoeff⁻¹ * tp p := by
  rw [monicP, CPolynomial.toPoly_mul, CPolynomial.leadingCoeff_toPoly]
  congr 1
  exact CPolynomial.C_toPoly _

/-- **`lcmP`** is a least common multiple. -/
lemma lcmP_facts (a b : (Poly K)) (ha : tp a ≠ 0) (hb : tp b ≠ 0) :
    tp (lcmP a b) ≠ 0 ∧ tp a ∣ tp (lcmP a b) ∧ tp b ∣ tp (lcmP a b) ∧
      ∀ D, tp a ∣ D → tp b ∣ D → tp (lcmP a b) ∣ D := by
  obtain ⟨hg0, ha1, hb1, hcop⟩ := gcd_split a b hb
  set g := tp (CPolynomial.normXgcd a b).1
  set a1 := tp a / g
  set b1 := tp b / g
  have hL : tp (a * b / (CPolynomial.normXgcd a b).1) = g * a1 * b1 := by
    rw [Risch.Poly.toPoly_div', CPolynomial.toPoly_mul,
      EuclideanDomain.mul_div_assoc _ (⟨b1, hb1.symm⟩ : g ∣ tp b), ← ha1]
  have hL0 : g * a1 * b1 ≠ 0 := by
    intro h
    have : g * a1 * b1 = tp a * b1 := by rw [← ha1]
    rw [this] at h
    rcases mul_eq_zero.1 h with h | h
    · exact ha h
    · exact hb (by rw [← hb1, h, mul_zero])
  rw [lcmP, tp_monicP, hL]
  have hu : IsUnit (Polynomial.C (g * a1 * b1).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hL0)))
  refine ⟨mul_ne_zero hu.ne_zero hL0, ?_, ?_, fun D hD1 hD2 => ?_⟩
  · rw [hu.dvd_mul_left, ← ha1]; exact ⟨b1, by ring⟩
  · rw [hu.dvd_mul_left, ← hb1]; exact ⟨a1, by ring⟩
  · rw [hu.mul_left_dvd]
    obtain ⟨x, rfl⟩ := hD1
    have hbx : b1 ∣ a1 * x := by
      have : g * b1 ∣ g * (a1 * x) := by rw [hb1, ← mul_assoc, ha1]; exact hD2
      exact (mul_dvd_mul_iff_left hg0).1 this
    obtain ⟨y, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left hbx
    exact ⟨y, by rw [← ha1]; ring⟩

/-- **The inner fold**: a common multiple of `acc` and the denominators, nonzero, dividing every common multiple. -/
lemma fold_facts (l : List ((Poly K) × (Poly K))) (acc : (Poly K)) (hacc : tp acc ≠ 0) (hl : ∀ c ∈ l, tp c.2 ≠ 0) :
    tp (l.foldl (fun a c => lcmP a c.2) acc) ≠ 0 ∧ tp acc ∣ tp (l.foldl (fun a c => lcmP a c.2) acc) ∧
      (∀ c ∈ l, tp c.2 ∣ tp (l.foldl (fun a c => lcmP a c.2) acc)) ∧
      ∀ D, tp acc ∣ D → (∀ c ∈ l, tp c.2 ∣ D) → tp (l.foldl (fun a c => lcmP a c.2) acc) ∣ D := by
  induction l generalizing acc with
  | nil => simp [hacc]
  | cons c l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp] at hl ⊢
    obtain ⟨h1, h2, h3, h4⟩ := lcmP_facts acc c.2 hacc hl.1
    obtain ⟨i1, i2, i3, i4⟩ := ih (lcmP acc c.2) h1 hl.2
    exact ⟨i1, h2.trans i2, ⟨h3.trans i2, i3⟩, fun D hD hc => i4 D (h4 D hD hc.1) hc.2⟩

/-- **The outer fold** (over rows). -/
lemma fold2_facts (rows : List (List ((Poly K) × (Poly K)))) (acc : (Poly K)) (hacc : tp acc ≠ 0)
    (hl : ∀ row ∈ rows, ∀ c ∈ row, tp c.2 ≠ 0) :
    tp (rows.foldl (fun a row => row.foldl (fun a c => lcmP a c.2) a) acc) ≠ 0 ∧
      tp acc ∣ tp (rows.foldl (fun a row => row.foldl (fun a c => lcmP a c.2) a) acc) ∧
      (∀ row ∈ rows, ∀ c ∈ row, tp c.2 ∣ tp (rows.foldl (fun a row => row.foldl (fun a c => lcmP a c.2) a) acc)) ∧
      ∀ D, tp acc ∣ D → (∀ row ∈ rows, ∀ c ∈ row, tp c.2 ∣ D) →
        tp (rows.foldl (fun a row => row.foldl (fun a c => lcmP a c.2) a) acc) ∣ D := by
  induction rows generalizing acc with
  | nil => simp [hacc]
  | cons row rows ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp] at hl ⊢
    obtain ⟨h1, h2, h3, h4⟩ := fold_facts row acc hacc hl.1
    obtain ⟨i1, i2, i3, i4⟩ := ih _ h1 hl.2
    exact ⟨i1, h2.trans i2, ⟨fun c hc => (h3 c hc).trans i2, i3⟩, fun D hD hc => i4 D (h4 D hD hc.1) hc.2⟩

end Risch.GK.C3
