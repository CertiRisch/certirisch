import Risch.Jac.Disc.Spec

/-!
# Tiny Abel, part 7 (J2): the specialization lemma for several discs

Base points `Qᵢ = (xᵢ, yᵢ)`, `i ∈ s`, with the `x̄ᵢ` pairwise distinct (the admissibility of §5.2)
and `ȳᵢ ≠ 0`. In each disc, `tᵢ = x - xᵢ` and the branch of `y` is `Yᵢ`. `φ₀ = (A + B y) / D` with
`eᵢ` poles in `Uᵢ`. The divisor facts, per disc (in shifted coordinates `A(xᵢ + t)`, …), as in the
one-disc `SpecHyp`, and `deg(A² - B² f) ≤ 2 ∑ eᵢ` (`φ₀` regular at `∞`).

**Theorem (`spec_lift_multi`).** `B ≡ 0` and `A ≡ c ∏ (x - xᵢ)^{eᵢ}` mod `p`.

Proof: per disc, `(x - x̄ᵢ)^{eᵢ} ∣ Ā, B̄` (the one-disc `dvd_of_branches`, shifted back). Distinct
`x̄ᵢ` make these coprime, so their product `Π` (degree `E = ∑ eᵢ`) divides `Ā` and `B̄`. Then
`deg(A′² - B′² f̄) ≤ 0` and parity, as for one disc.

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/SpecMulti.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

section Field

variable {k : Type*} [Field k]

/-- Shifting back: `Xᵉ ∣ P(X + a)` gives `(X - a)ᵉ ∣ P`. -/
lemma dvd_of_shift {P : k[X]} {a : k} {e : ℕ} (h : X ^ e ∣ P.comp (X + C a)) :
    (X - C a) ^ e ∣ P := by
  obtain ⟨R, hR⟩ := h
  have hP : P = (P.comp (X + C a)).comp (X - C a) := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hP, hR, mul_comp, pow_comp, X_comp]
  exact dvd_mul_right _ _

lemma isCoprime_X_sub_C_pow {a b : k} (hab : a ≠ b) (m n : ℕ) :
    IsCoprime ((X - C a) ^ m) ((X - C b) ^ n) := by
  refine IsCoprime.pow ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, show X - C a - (X - C b) = C (b - a) by
    rw [C_sub]; ring, ← C_mul, inv_mul_cancel₀ hba, C_1]

/-- **The specialization lemma over the residue field, several discs.** -/
theorem spec_field_multi (h2 : (2 : k) ≠ 0) {ι : Type*} (s : Finset ι) (x : ι → k)
    (hx : Set.InjOn x s) (e : ι → ℕ) (Y : ι → PowerSeries k)
    (hY : ∀ i ∈ s, PowerSeries.constantCoeff (Y i) ≠ 0) {A B f : k[X]} (hf : Odd f.natDegree)
    (h₁ : ∀ i ∈ s, PowerSeries.X ^ e i ∣
      ((A.comp (X + C (x i)) : k[X]) : PowerSeries k) + ((B.comp (X + C (x i)) : k[X]) : PowerSeries k) * Y i)
    (h₂ : ∀ i ∈ s, PowerSeries.X ^ e i ∣
      ((A.comp (X + C (x i)) : k[X]) : PowerSeries k) - ((B.comp (X + C (x i)) : k[X]) : PowerSeries k) * Y i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * ∑ i ∈ s, e i) :
    B = 0 ∧ ∃ c : k, A = C c * ∏ i ∈ s, (X - C (x i)) ^ e i := by
  set Pr := ∏ i ∈ s, (X - C (x i)) ^ e i
  have hcop : (s : Set ι).Pairwise (Function.onFun IsCoprime fun i => (X - C (x i)) ^ e i) :=
    fun i hi j hj hij => isCoprime_X_sub_C_pow (fun h => hij (hx hi hj h)) _ _
  have hdv : ∀ i ∈ s, (X - C (x i)) ^ e i ∣ A ∧ (X - C (x i)) ^ e i ∣ B := by
    intro i hi
    obtain ⟨hA, hB⟩ := dvd_of_branches h2 (hY i hi) (h₁ i hi) (h₂ i hi)
    exact ⟨dvd_of_shift hA, dvd_of_shift hB⟩
  obtain ⟨A', rfl⟩ := Finset.prod_dvd_of_coprime hcop (fun i hi => (hdv i hi).1)
  obtain ⟨B', rfl⟩ := Finset.prod_dvd_of_coprime hcop (fun i hi => (hdv i hi).2)
  have hmon : Pr.Monic := monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)
  have hdegPr : Pr.natDegree = ∑ i ∈ s, e i := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow]
  have hfac : (Pr * A') ^ 2 - (Pr * B') ^ 2 * f = Pr ^ 2 * (A' ^ 2 - B' ^ 2 * f) := by ring
  have hdeg : (A' ^ 2 - B' ^ 2 * f).natDegree = 0 := by
    rw [hfac] at hinf
    rcases eq_or_ne (A' ^ 2 - B' ^ 2 * f) 0 with h0 | h0
    · rw [h0, natDegree_zero]
    · rw [natDegree_mul (pow_ne_zero _ hmon.ne_zero) h0, natDegree_pow, hdegPr] at hinf; omega
  have hB' := parity hf hdeg
  subst hB'
  refine ⟨mul_zero _, A'.coeff 0, ?_⟩
  have hA' : A'.natDegree = 0 := by
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, natDegree_pow] at hdeg; omega
  rw [eq_C_of_natDegree_eq_zero hA', mul_comm, coeff_C_zero]

end Field

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The hypotheses of the several-disc specialization lemma. -/
structure SpecHypMulti {ι : Type*} (s : Finset ι) (x : ι → ℤ_[p]) (f A B : ℤ_[p][X])
    (Y : ι → PowerSeries ℤ_[p]) (e : ι → ℕ) : Prop where
  p_odd : p ≠ 2
  f_odd : Odd (f.map red).natDegree
  /-- the `x̄ᵢ` are pairwise distinct (no two base points equal or conjugate mod `p`) -/
  x_inj : Set.InjOn (fun i => red (x i)) s
  /-- `ȳᵢ ≠ 0` -/
  Y_unit : ∀ i ∈ s, red (PowerSeries.constantCoeff (Y i)) ≠ 0
  /-- `eᵢ` zeros of `φ₀ D` in `Uᵢ` -/
  hU : ∀ i ∈ s, ∃ Z : ℤ_[p][X], ∃ u : PowerSeries ℤ_[p], Dist Z ∧ Z.natDegree = e i ∧
    ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) +
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i = (Z : PowerSeries ℤ_[p]) * u
  /-- `eᵢ` zeros of `φ₀ D` in `ιUᵢ` -/
  hι : ∀ i ∈ s, ∃ Z : ℤ_[p][X], ∃ u : PowerSeries ℤ_[p], Dist Z ∧ Z.natDegree = e i ∧
    ((A.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) -
      ((B.comp (X + C (x i)) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * Y i = (Z : PowerSeries ℤ_[p]) * u
  /-- `φ₀` regular at `∞` -/
  hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * ∑ i ∈ s, e i

/-- **The specialization lemma, several discs**: `B ≡ 0`, `A ≡ c ∏ (x - xᵢ)^{eᵢ}` mod `p`. -/
theorem spec_lift_multi {ι : Type*} {s : Finset ι} {x : ι → ℤ_[p]} {f A B : ℤ_[p][X]}
    {Y : ι → PowerSeries ℤ_[p]} {e : ι → ℕ} (h : SpecHypMulti s x f A B Y e) :
    (∃ B₁ : ℤ_[p][X], B = C (p : ℤ_[p]) * B₁) ∧
      ∃ c : ℤ_[p], ∃ A₁ : ℤ_[p][X],
        A = C c * ∏ i ∈ s, (X - C (x i)) ^ e i + C (p : ℤ_[p]) * A₁ := by
  have hcoe : ∀ Q : ℤ_[p][X], PowerSeries.map red (Q : PowerSeries ℤ_[p]) =
      ((Q.map red : (ZMod p)[X]) : PowerSeries (ZMod p)) :=
    fun Q => (Polynomial.polynomial_map_coe).symm
  have hshift : ∀ (Q : ℤ_[p][X]) (a : ℤ_[p]),
      (Q.comp (X + C a)).map red = (Q.map red).comp (X + C (red a)) := by
    intro Q a; rw [map_comp, Polynomial.map_add, map_X, map_C]
  have h₁ : ∀ i ∈ s, PowerSeries.X ^ e i ∣
      (((A.map red).comp (X + C (red (x i))) : (ZMod p)[X]) : PowerSeries (ZMod p)) +
        (((B.map red).comp (X + C (red (x i))) : (ZMod p)[X]) : PowerSeries (ZMod p)) *
          PowerSeries.map red (Y i) := by
    intro i hi
    obtain ⟨Z, u, hZ, he, hZu⟩ := h.hU i hi
    have := map_dvd_of_factor hZ he hZu
    rwa [map_add, map_mul, hcoe, hcoe, hshift, hshift] at this
  have h₂ : ∀ i ∈ s, PowerSeries.X ^ e i ∣
      (((A.map red).comp (X + C (red (x i))) : (ZMod p)[X]) : PowerSeries (ZMod p)) -
        (((B.map red).comp (X + C (red (x i))) : (ZMod p)[X]) : PowerSeries (ZMod p)) *
          PowerSeries.map red (Y i) := by
    intro i hi
    obtain ⟨Z, u, hZ, he, hZu⟩ := h.hι i hi
    have := map_dvd_of_factor hZ he hZu
    rwa [map_sub, map_mul, hcoe, hcoe, hshift, hshift] at this
  have hY : ∀ i ∈ s, PowerSeries.constantCoeff (PowerSeries.map red (Y i)) ≠ 0 := by
    intro i hi
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h.Y_unit i hi
  have hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * ∑ i ∈ s, e i := by
    rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_sub]
    exact (natDegree_map_le).trans h.hinf
  obtain ⟨hB, cb, hA⟩ := spec_field_multi (two_ne_zero_zmod h.p_odd) s (fun i => red (x i))
    h.x_inj e (fun i => PowerSeries.map red (Y i)) hY h.f_odd h₁ h₂ hinf
  refine ⟨eq_p_mul_of_map_red_eq_zero hB, ?_⟩
  set c' : ℤ_[p] := ((cb.val : ℕ) : ℤ_[p])
  have hc' : red c' = cb := by simp [c']
  obtain ⟨A₁, hA₁⟩ := eq_p_mul_of_map_red_eq_zero
    (Q := A - C c' * ∏ i ∈ s, (X - C (x i)) ^ e i) (by
      rw [Polynomial.map_sub, Polynomial.map_mul, map_C, hc', Polynomial.map_prod, hA]
      simp [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C])
  exact ⟨c', A₁, by rw [← hA₁]; ring⟩

end Risch.Jac.Padic
