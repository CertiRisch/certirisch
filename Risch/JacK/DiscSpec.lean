import Risch.JacK.SpecGlobal
import Risch.JacK.ResidueAll
import Risch.JacK.DistRoots
import Risch.Jac.Disc.Branch
import Risch.Jac.Disc.KernelMulti

/-!
# ADR 0027 K5 (Step 2): Lemma S, lifted to `ℤ_p`, and the per-disc specialization

`spec_lift`: from the per-centre divisibility mod `p` and the degree bound (`spec_from_dvd`),
`A = a·Den + p·A₁`, `B = p·B₁` with `a` a unit (`Den̄ = ∏ (x − z̄ᵢ)^{eᵢ}`). Each disc's tiny-Abel
datum then satisfies `u·Z = D + p·B′` (the library's `kernel_multi` pattern).
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- Mathlib's distinguished polynomials (at the maximal ideal) are the library's `Dist`. -/
lemma dist_of_isDistinguishedAt {W : ℤ_[p][X]}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) : Dist W := by
  refine ⟨hW.monic, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro n
  rw [Ip, ← PadicInt.maximalIdeal_eq_span_p, coeff_sub, coeff_X_pow]
  rcases lt_trichotomy n W.natDegree with h | h | h
  · rw [if_neg (by omega), sub_zero]; exact hW.mem h
  · rw [if_pos h, h, hW.monic.coeff_natDegree, sub_self]; exact Ideal.zero_mem _
  · rw [if_neg (by omega), sub_zero, coeff_eq_zero_of_natDegree_lt h]; exact Ideal.zero_mem _

/-- **Lemma S, lifted.** -/
theorem spec_lift {ι : Type*} (s : Finset ι) (z : ι → ℤ_[p]) (hz : Set.InjOn (fun i => red (z i)) s)
    (e : ι → ℕ) {A B f Den : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hDen : Den.map red = ∏ i ∈ s, (X - C (red (z i))) ^ e i)
    (hdv : ∀ i ∈ s, (X - C (red (z i))) ^ e i ∣ A.map red ∧ (X - C (red (z i))) ^ e i ∣ B.map red)
    (hinf : ((A.map red) ^ 2 - (B.map red) ^ 2 * f.map red).natDegree ≤ 2 * ∑ i ∈ s, e i)
    (hprim : A.map red ≠ 0 ∨ B.map red ≠ 0) :
    ∃ (a : ℤ_[p]) (A₁ B₁ : ℤ_[p][X]), IsUnit a ∧ A = C a * Den + C (p : ℤ_[p]) * A₁ ∧
      B = C (p : ℤ_[p]) * B₁ := by
  obtain ⟨hB0, c, hc⟩ := spec_from_dvd s (fun i => red (z i)) hz e hf hdv hinf
  have hc0 : c ≠ 0 := by
    rintro rfl
    rcases hprim with h | h
    · exact h (by rw [hc, C_0, zero_mul])
    · exact h hB0
  set a : ℤ_[p] := ((c.val : ℕ) : ℤ_[p])
  have ha : red a = c := by simp only [a, map_natCast, ZMod.natCast_zmod_val]
  have hau : IsUnit a := isUnit_of_red_ne_zero (by rw [ha]; exact hc0)
  obtain ⟨A₁, hA₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := A - C a * Den) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, ha, hc, hDen, sub_self])
  obtain ⟨B₁, hB₁⟩ := eq_p_mul_of_map_red_eq_zero (Q := B) hB0
  exact ⟨a, A₁, B₁, hau, by rw [← hA₁]; ring, hB₁⟩

end Risch.JacK

namespace Risch.JacK

open Polynomial Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The tiny-Abel datum of a disc**, from the disc's numerator `G = Z·h` (`Z` distinguished, `h` a
unit) and its specialization `G = a·D·Wp + p·G₁` (`D` distinguished, `Wp` a unit, `a` a unit). -/
noncomputable def discOf (ω : PowerSeries ℤ_[p]) (Z D : ℤ_[p][X]) (a : ℤ_[p])
    (h hinv Wp Wi G₁ : PowerSeries ℤ_[p]) : Disc p :=
  ⟨toQ ω, integ (toQ ω), Z, D, (a : ℚ_[p])⁻¹ • toQ (h * Wi), (a : ℚ_[p]) • toQ (hinv * Wp),
    (a : ℚ_[p])⁻¹ • toQ (G₁ * Wi)⟩

theorem discOf_hyp {ω : PowerSeries ℤ_[p]} {Z D : ℤ_[p][X]} {a : ℤ_[p]}
    {G h hinv Wp Wi G₁ : PowerSeries ℤ_[p]} (hZ : Dist Z) (hD : Dist D) (ha : IsUnit a)
    (hh : h * hinv = 1) (hW : Wp * Wi = 1) (hG : G = (Z : PowerSeries ℤ_[p]) * h)
    (hspec : G = PowerSeries.C a * (D : PowerSeries ℤ_[p]) * Wp + PowerSeries.C (p : ℤ_[p]) * G₁) :
    (discOf ω Z D a h hinv Wp Wi G₁).Hyp := by
  have han : ‖(a : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe]; exact PadicInt.isUnit_iff.1 ha
  have ha0 : (a : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at han; exact zero_ne_one han
  have hainv : ‖(a : ℚ_[p])⁻¹‖ = 1 := by rw [norm_inv, han, inv_one]
  refine ⟨integral_toQ _, derivative_integ _, hZ, hD, (integral_toQ _).smul hainv.le,
    (integral_toQ _).smul han.le, ?_, (integral_toQ _).smul hainv.le, ?_⟩
  · show (a : ℚ_[p])⁻¹ • toQ (h * Wi) * ((a : ℚ_[p]) • toQ (hinv * Wp)) = 1
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha0, one_smul, ← map_mul,
      show h * Wi * (hinv * Wp) = (h * hinv) * (Wp * Wi) by ring, hh, hW, one_mul, map_one]
  · show (a : ℚ_[p])⁻¹ • toQ (h * Wi) * ps Z = ps D + (p : ℚ_[p]) • ((a : ℚ_[p])⁻¹ • toQ (G₁ * Wi))
    have hQ := congrArg (fun H => toQ (H * Wi)) (hG.symm.trans hspec)
    simp only [map_mul, map_add, toQ_coe, PowerSeries.map_C] at hQ
    have hWq := congrArg toQ hW
    rw [map_mul, map_one] at hWq
    simp only [PowerSeries.smul_eq_C_mul, map_mul]
    rw [show PadicInt.Coe.ringHom a = (a : ℚ_[p]) from rfl,
      show PadicInt.Coe.ringHom (p : ℤ_[p]) = (p : ℚ_[p]) by simp] at hQ
    have hcc : PowerSeries.C (a : ℚ_[p])⁻¹ * PowerSeries.C (a : ℚ_[p]) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    linear_combination PowerSeries.C (a : ℚ_[p])⁻¹ * hQ +
      (ps D * PowerSeries.C (a : ℚ_[p])⁻¹ * PowerSeries.C (a : ℚ_[p])) * hWq + ps D * hcc

end Risch.JacK
