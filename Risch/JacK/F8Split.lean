import Risch.JacK.F8Spec
import Risch.JacK.TheoremK

/-!
# ADR 0027 K6 (F8): splitting off `gcd(A, B)` over `ℚ_p`

A function `A₁ + B₁·y` over `ℚ_p` is `c·h(x)·(A + B·y)` over `ℚ̄_p`, with `h` and the pair `(A, B)`
primitive over `ℤ_p` and `A, B` coprime, so `spec_x` and `spec_pair'` apply to the two factors.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "ι" => algebraMap ℚ_[p] (PadicAlgCl p)
local notation "ιz" => (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma map_psi_eq (Q : ℤ_[p][X]) : Q.map ψ = (Q.map ιz).map ι := by
  rw [Polynomial.map_map, psi_eq_comp]

/-- **The `gcd` split.** -/
theorem exists_split {A₁ B₁ : ℚ_[p][X]} (h : A₁ ≠ 0 ∨ B₁ ≠ 0) :
    ∃ (c : ℚ_[p]) (hz A B : ℤ_[p][X]), c ≠ 0 ∧ hz.map red ≠ 0 ∧
      (A.map red ≠ 0 ∨ B.map red ≠ 0) ∧ IsCoprime (A.map ψ) (B.map ψ) ∧
      A₁.map ι = C (ι c) * hz.map ψ * A.map ψ ∧ B₁.map ι = C (ι c) * hz.map ψ * B.map ψ := by
  classical
  set g := GCDMonoid.gcd A₁ B₁
  have hg : g ≠ 0 := by
    rcases h with h | h
    · exact gcd_ne_zero_of_left h
    · exact gcd_ne_zero_of_right h
  obtain ⟨A', hA'⟩ := GCDMonoid.gcd_dvd_left A₁ B₁
  obtain ⟨B', hB'⟩ := GCDMonoid.gcd_dvd_right A₁ B₁
  have e1 : A₁ / g = A' := by
    rw [show A₁ / g = (g * A') / g by rw [← hA']]; exact mul_div_cancel_left₀ A' hg
  have e2 : B₁ / g = B' := by
    rw [show B₁ / g = (g * B') / g by rw [← hB']]; exact mul_div_cancel_left₀ B' hg
  have hcop' : IsCoprime A' B' := by
    have := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
    rwa [e1, e2] at this
  have hAB' : A' ≠ 0 ∨ B' ≠ 0 := by
    rcases h with h | h
    · exact Or.inl fun h0 => h (by rw [hA', h0, mul_zero])
    · exact Or.inr fun h0 => h (by rw [hB', h0, mul_zero])
  obtain ⟨c₁, hz, z0, hc₁, hhz, hz0, hzr⟩ := Risch.Jac.Padic.exists_primitive g 0 (Or.inl hg)
  have hz0' : z0.map red = 0 := by
    rw [mul_zero] at hz0
    have : z0 = 0 := (Polynomial.map_eq_zero_iff (fun a b h => PadicInt.coe_inj.1 h)).1 hz0
    rw [this, Polynomial.map_zero]
  have hzred : hz.map red ≠ 0 := hzr.resolve_right (by rw [hz0']; exact fun h => h rfl)
  obtain ⟨c₂, A, B, hc₂, hA, hB, hr⟩ := Risch.Jac.Padic.exists_primitive A' B' hAB'
  have hι1 : ι c₁ ≠ 0 := (map_ne_zero ι).2 hc₁
  have hι2 : ι c₂ ≠ 0 := (map_ne_zero ι).2 hc₂
  have hzψ : hz.map ψ = C (ι c₁) * g.map ι := by
    rw [map_psi_eq, hhz, Polynomial.map_mul, Polynomial.map_C]
  have hAψ : A.map ψ = C (ι c₂) * A'.map ι := by
    rw [map_psi_eq, hA, Polynomial.map_mul, Polynomial.map_C]
  have hBψ : B.map ψ = C (ι c₂) * B'.map ι := by
    rw [map_psi_eq, hB, Polynomial.map_mul, Polynomial.map_C]
  have hu : IsUnit (C (ι c₂)) := isUnit_C.2 (Ne.isUnit hι2)
  have hscal : C (ι (c₁ * c₂)⁻¹) * C (ι c₁) * C (ι c₂) = (1 : 𝕂[X]) := by
    rw [← C_mul, ← C_mul, ← C_1]; congr 1
    rw [map_inv₀, map_mul]; field_simp
  refine ⟨(c₁ * c₂)⁻¹, hz, A, B, inv_ne_zero (mul_ne_zero hc₁ hc₂), hzred, hr, ?_, ?_, ?_⟩
  · rw [hAψ, hBψ, isCoprime_mul_unit_left_left hu, isCoprime_mul_unit_left_right hu]
    exact hcop'.map (Polynomial.mapRingHom ι)
  · rw [hzψ, hAψ, hA', Polynomial.map_mul]
    linear_combination (g.map ι * A'.map ι) * hscal.symm
  · rw [hzψ, hBψ, hB', Polynomial.map_mul]
    linear_combination (g.map ι * B'.map ι) * hscal.symm

end Risch.JacK
