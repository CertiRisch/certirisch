import Risch.Jac.Disc.SpecMulti
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# ADR 0027 T8, Step 2 (Lemma S), the global algebra (stage K3)

Over a field: if `Π` divides `Ā` and `B̄`, and the norm `Ā² − B̄²f̄` is `γ·Π²` with `deg f̄` odd,
then `B̄ = 0` and `Ā = a·Π` with `a ≠ 0` (when `Ā, B̄` are not both `0`). With `Π` the product
of the per-disc factors `∏(x − c)^{N k_c} ∏(x − r)^{N d_r/2}` (each disc's divisibility from its
branches, pair or Weierstrass), this is Lemma S's conclusion `φ̄′ = a`: the reduction of
`φ′ = (A + B·y)/Π̃` is constant. It generalizes the library's `spec_field_multi` (one branch per
disc) to the full disc pattern; the disc at `∞` needs no divisibility (the norm's degree).
-/

open Polynomial

namespace Risch.JacK

variable {k : Type*} [Field k]

/-- **Lemma S, the global algebra.** -/
theorem spec_global {A B f Pi : k[X]} {γ : k} (hf : Odd f.natDegree) (hPi : Pi ≠ 0)
    (hA : Pi ∣ A) (hB : Pi ∣ B) (hnorm : A ^ 2 - B ^ 2 * f = C γ * Pi ^ 2)
    (hAB : A ≠ 0 ∨ B ≠ 0) : B = 0 ∧ ∃ a : k, a ≠ 0 ∧ A = C a * Pi := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  have hc : A' ^ 2 - B' ^ 2 * f = C γ := by
    have h2 : Pi ^ 2 ≠ 0 := pow_ne_zero 2 hPi
    refine mul_left_cancel₀ h2 ?_
    linear_combination hnorm
  have hB' : B' = 0 := Risch.Jac.Padic.parity hf (by rw [hc, natDegree_C])
  rw [hB', zero_pow two_ne_zero, zero_mul, sub_zero] at hc
  have hdeg : A'.natDegree = 0 := by
    have := congrArg natDegree hc
    rw [natDegree_pow, natDegree_C] at this; omega
  refine ⟨by rw [hB', mul_zero], A'.coeff 0, ?_, ?_⟩
  · intro h0
    have hA0 : A' = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_0]
    rcases hAB with h | h
    · exact h (by rw [hA0, mul_zero])
    · exact h (by rw [hB', mul_zero])
  · rw [mul_comm, ← eq_C_of_natDegree_eq_zero hdeg]

end Risch.JacK

/-! ## Weierstrass discs: divisibility from the even/odd split -/

namespace Risch.JacK

variable {k : Type*} [Field k]

/-- `Xⁿ ∣ F + G` with `F` even and `G` odd (`2 ≠ 0`) gives `Xⁿ ∣ F` and `Xⁿ ∣ G`. -/
lemma X_pow_dvd_even_odd (h2 : (2 : k) ≠ 0) {F G : PowerSeries k} {n : ℕ}
    (hF : PowerSeries.rescale (-1 : k) F = F) (hG : PowerSeries.rescale (-1 : k) G = -G)
    (h : PowerSeries.X ^ n ∣ F + G) : PowerSeries.X ^ n ∣ F ∧ PowerSeries.X ^ n ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  rw [PowerSeries.X_pow_dvd_iff]
  have hcF : ∀ m, Odd m → PowerSeries.coeff m F = 0 := fun m hm => by
    have := congrArg (PowerSeries.coeff m) hF
    rw [PowerSeries.coeff_rescale, hm.neg_one_pow] at this
    have : (2 : k) * PowerSeries.coeff m F = 0 := by linear_combination -this
    exact (mul_eq_zero.1 this).resolve_left h2
  have hcG : ∀ m, Even m → PowerSeries.coeff m G = 0 := fun m hm => by
    have := congrArg (PowerSeries.coeff m) hG
    rw [PowerSeries.coeff_rescale, hm.neg_one_pow, one_mul, map_neg] at this
    have : (2 : k) * PowerSeries.coeff m G = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rcases Nat.even_or_odd m with he | ho
    · have := h m hm; rw [map_add, hcG m he, add_zero] at this; exact this
    · exact hcF m ho
  · rcases Nat.even_or_odd m with he | ho
    · exact hcG m he
    · have := h m hm; rw [map_add, hcF m ho, zero_add] at this; exact this

/-- `Xⁿ ∣ X^j · W` with `W(0) ≠ 0` forces `n ≤ j`. -/
lemma le_of_X_pow_dvd {n j : ℕ} {W : PowerSeries k} (hW : PowerSeries.constantCoeff W ≠ 0)
    (h : PowerSeries.X ^ n ∣ PowerSeries.X ^ j * W) : n ≤ j := by
  by_contra hlt
  rw [PowerSeries.X_pow_dvd_iff] at h
  have := h j (by omega)
  rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff] at this
  exact hW this

/-- **The order of `A(S)` at a Weierstrass centre**: with `S − r = X²·U` (`U(0) ≠ 0`),
`Xⁿ ∣ A(S)` gives `(x − r)^j ∣ A` for `2j ≤ n + 1`. -/
lemma dvd_of_X_pow_dvd_aeval {A : k[X]} {r : k} {S U : PowerSeries k}
    (hS : S - PowerSeries.C r = PowerSeries.X ^ 2 * U) (hU : PowerSeries.constantCoeff U ≠ 0)
    {n j : ℕ} (h : PowerSeries.X ^ n ∣ aeval S A) (hj : 2 * j ≤ n + 1) : (X - C r) ^ j ∣ A := by
  by_cases hA : A = 0
  · rw [hA]; exact dvd_zero _
  obtain ⟨A₁, hA₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA r
  set i := rootMultiplicity r A
  have hev : A₁.eval r ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  have hS0 : PowerSeries.constantCoeff S = r := by
    have := congrArg PowerSeries.constantCoeff hS
    rw [map_sub, PowerSeries.constantCoeff_C, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow two_ne_zero, zero_mul, sub_eq_zero] at this
    exact this
  have hc : PowerSeries.constantCoeff (aeval S A₁) = A₁.eval r := by
    rw [← hS0, aeval_def, hom_eval₂]
    have : (PowerSeries.constantCoeff (R := k)).comp (algebraMap k (PowerSeries k)) =
        RingHom.id k := by
      ext c; simp
    rw [this, eval₂_id]
  have hAS : aeval S A = PowerSeries.X ^ (2 * i) * (U ^ i * aeval S A₁) := by
    rw [hA₁, map_mul, map_pow, map_sub, aeval_X, aeval_C, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, hS, mul_pow, ← pow_mul, mul_assoc]
  have hle : n ≤ 2 * i := le_of_X_pow_dvd (by
    rw [map_mul, map_pow, hc]; exact mul_ne_zero (pow_ne_zero _ hU) hev) (hAS ▸ h)
  rw [hA₁]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

lemma rescale_aeval (S : PowerSeries k) (A : k[X]) :
    PowerSeries.rescale (-1 : k) (aeval S A) = aeval (PowerSeries.rescale (-1 : k) S) A := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  refine RingHom.ext fun c => ?_
  ext n
  rcases n with _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_rescale]

/-- **Weierstrass-disc divisibility.** With `x = S(s)`, `S` even and `S − r = s²·U` (`U(0) ≠ 0`):
`s^{2j} ∣ A(S) + s·B(S)` gives `(x − r)^j ∣ A` and `(x − r)^j ∣ B`. -/
theorem dvd_of_weierstrass (h2 : (2 : k) ≠ 0) {A B : k[X]} {r : k} {S U : PowerSeries k}
    (hSe : PowerSeries.rescale (-1 : k) S = S) (hS : S - PowerSeries.C r = PowerSeries.X ^ 2 * U)
    (hU : PowerSeries.constantCoeff U ≠ 0) {j : ℕ}
    (h : PowerSeries.X ^ (2 * j) ∣ aeval S A + PowerSeries.X * aeval S B) :
    (X - C r) ^ j ∣ A ∧ (X - C r) ^ j ∣ B := by
  have hF : PowerSeries.rescale (-1 : k) (aeval S A) = aeval S A := by rw [rescale_aeval, hSe]
  have hG : PowerSeries.rescale (-1 : k) (PowerSeries.X * aeval S B) = -(PowerSeries.X * aeval S B) := by
    rw [map_mul, rescale_aeval, hSe, PowerSeries.rescale_neg_one_X, neg_mul]
  obtain ⟨h1, h2'⟩ := X_pow_dvd_even_odd h2 hF hG h
  refine ⟨dvd_of_X_pow_dvd_aeval hS hU h1 (by omega), ?_⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · simp [hj]
  · have : PowerSeries.X ^ (2 * j - 1) ∣ aeval S B := by
      have e : (PowerSeries.X : PowerSeries k) ^ (2 * j) =
          PowerSeries.X * PowerSeries.X ^ (2 * j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e] at h2'
      exact (mul_dvd_mul_iff_left PowerSeries.X_ne_zero).1 h2'
    exact dvd_of_X_pow_dvd_aeval hS hU this (by omega)

end Risch.JacK

/-! ## The specialization lemma from per-disc divisibility -/

namespace Risch.JacK

variable {k : Type*} [Field k]

/-- **Lemma S over the residue field, any disc kinds.** If `(x − zᵢ)^{eᵢ}` divides `A` and `B` at
distinct centres (each from its disc: `dvd_of_branches` at pair centres, `dvd_of_weierstrass` at
Weierstrass centres), `deg f` is odd and `deg(A² − B²f) ≤ 2 Σ eᵢ`, then `B = 0` and `A` is a
constant times `∏ (x − zᵢ)^{eᵢ}`. -/
theorem spec_from_dvd {ι : Type*} (s : Finset ι) (z : ι → k) (hz : Set.InjOn z s) (e : ι → ℕ)
    {A B f : k[X]} (hf : Odd f.natDegree)
    (hdv : ∀ i ∈ s, (X - C (z i)) ^ e i ∣ A ∧ (X - C (z i)) ^ e i ∣ B)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * ∑ i ∈ s, e i) :
    B = 0 ∧ ∃ c : k, A = C c * ∏ i ∈ s, (X - C (z i)) ^ e i := by
  set Pr := ∏ i ∈ s, (X - C (z i)) ^ e i
  have hcop : (s : Set ι).Pairwise (Function.onFun IsCoprime fun i => (X - C (z i)) ^ e i) :=
    fun i hi j hj hij => Risch.Jac.Padic.isCoprime_X_sub_C_pow (fun h => hij (hz hi hj h)) _ _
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
  have hB' := Risch.Jac.Padic.parity hf hdeg
  subst hB'
  refine ⟨mul_zero _, A'.coeff 0, ?_⟩
  have hA' : A'.natDegree = 0 := by
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero, natDegree_pow] at hdeg; omega
  rw [eq_C_of_natDegree_eq_zero hA', mul_comm, coeff_C_zero]

/-- Pair centres: both branches give the divisibility at `z` (shifted). -/
lemma dvd_of_pair (h2 : (2 : k) ≠ 0) {A B : k[X]} {z : k} {Y : PowerSeries k}
    (hY : PowerSeries.constantCoeff Y ≠ 0) {e : ℕ}
    (h₁ : PowerSeries.X ^ e ∣
      ((A.comp (X + C z) : k[X]) : PowerSeries k) + ((B.comp (X + C z) : k[X]) : PowerSeries k) * Y)
    (h₂ : PowerSeries.X ^ e ∣
      ((A.comp (X + C z) : k[X]) : PowerSeries k) - ((B.comp (X + C z) : k[X]) : PowerSeries k) * Y) :
    (X - C z) ^ e ∣ A ∧ (X - C z) ^ e ∣ B := by
  obtain ⟨hA, hB⟩ := Risch.Jac.Padic.dvd_of_branches h2 hY h₁ h₂
  exact ⟨Risch.Jac.Padic.dvd_of_shift hA, Risch.Jac.Padic.dvd_of_shift hB⟩

end Risch.JacK

/-! ## The Weierstrass-disc divisibility in the expansion's form -/

namespace Risch.JacK

variable {k : Type*} [Field k]

lemma rescale_expand_two (φ : PowerSeries k) :
    PowerSeries.rescale (-1 : k) (PowerSeries.expand 2 two_ne_zero φ) =
      PowerSeries.expand 2 two_ne_zero φ := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [(even_iff_two_dvd.2 h).neg_one_pow, one_mul]
  · rw [mul_zero]

/-- **Weierstrass-disc divisibility from the expansion** `x = r + S(s²)`, `S = w·U` (`U(0) ≠ 0`;
`exists_wexp` reduced mod `p`). -/
theorem dvd_of_wexp (h2 : (2 : k) ≠ 0) {A B : k[X]} {r : k} {U : PowerSeries k}
    (hU : PowerSeries.constantCoeff U ≠ 0) {j : ℕ}
    (h : PowerSeries.X ^ (2 * j) ∣
      aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U)) A +
        PowerSeries.X *
          aeval (PowerSeries.expand 2 two_ne_zero (PowerSeries.C r + PowerSeries.X * U)) B) :
    (X - C r) ^ j ∣ A ∧ (X - C r) ^ j ∣ B := by
  refine dvd_of_weierstrass h2 (rescale_expand_two _) (U := PowerSeries.expand 2 two_ne_zero U)
    ?_ (by rw [PowerSeries.constantCoeff_expand]; exact hU) h
  rw [map_add, map_mul, PowerSeries.expand_C, PowerSeries.expand_X, add_sub_cancel_left]

end Risch.JacK
