import Risch.JacK.Cp.TinyAbel

/-!
# ADR 0027 K1b: the tiny-Abel datum of a disc over `𝒪 = OC p`

The `ℂ_p` copy of `DiscSpec.discOf`/`discOf_hyp`: from a disc numerator `G = Z·h` (`Z` distinguished,
`h` a unit of `𝒪⟦t⟧`) and its specialization `G = a·D·Wp + p·G₁` (`a`, `Wp` units), the datum
`discOf` satisfies `Disc.Hyp`. Used for the conjugate-pair discs (over `𝒪₂ ⊂ 𝒪`).
-/

open Polynomial

namespace Risch.JacK.Cp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `𝒪⟦t⟧ → ℂ_p⟦t⟧`. -/
noncomputable abbrev toC : PowerSeries (OCp p) →+* PowerSeries ℂ_[p] := PowerSeries.map ι

lemma integral_toC (G : PowerSeries (OCp p)) : Integral (toC G) := fun n => by
  rw [PowerSeries.coeff_map]; exact norm_ι_le_one _

lemma toC_coe (Q : (OCp p)[X]) : toC (Q : PowerSeries (OCp p)) = ps Q := by
  ext n; rw [PowerSeries.coeff_map, coeff_ps, Polynomial.coeff_coe]; rfl

/-- The integral of `ω` with `F(0) = 0`. -/
noncomputable def integ (ω : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) ω / n

lemma derivative_integ (ω : PowerSeries ℂ_[p]) : PowerSeries.derivative (integ ω) = ω := by
  ext n
  rw [PowerSeries.coeff_derivative, integ, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]
  have : ((n : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast; field_simp

lemma norm_ι_unit {a : OCp p} (ha : IsUnit a) : ‖ι a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have h := congrArg (fun y : OCp p => ‖ι y‖) u.mul_inv
  simp only [map_mul, map_one, norm_mul, norm_one] at h
  have h1 := norm_ι_le_one (u : OCp p)
  have h2 := norm_ι_le_one (↑u⁻¹ : OCp p)
  nlinarith [norm_nonneg (ι (u : OCp p)), norm_nonneg (ι (↑u⁻¹ : OCp p))]

/-- The datum of a disc. -/
noncomputable def discOf (ω : PowerSeries (OCp p)) (Z D : (OCp p)[X]) (a : OCp p)
    (h hinv Wp Wi G₁ : PowerSeries (OCp p)) : Disc p :=
  ⟨toC ω, integ (toC ω), Z, D, (ι a)⁻¹ • toC (h * Wi), (ι a) • toC (hinv * Wp),
    (ι a)⁻¹ • toC (G₁ * Wi)⟩

theorem discOf_hyp {ω : PowerSeries (OCp p)} {Z D : (OCp p)[X]} {a : OCp p}
    {G h hinv Wp Wi G₁ : PowerSeries (OCp p)} (hZ : Dist Z) (hD : Dist D) (ha : IsUnit a)
    (hh : h * hinv = 1) (hW : Wp * Wi = 1) (hG : G = (Z : PowerSeries (OCp p)) * h)
    (hspec : G = PowerSeries.C a * (D : PowerSeries (OCp p)) * Wp +
      PowerSeries.C (p : OCp p) * G₁) :
    (discOf ω Z D a h hinv Wp Wi G₁).Hyp := by
  have han : ‖ι a‖ = 1 := norm_ι_unit ha
  have ha0 : ι a ≠ 0 := by intro h0; rw [h0, norm_zero] at han; exact zero_ne_one han
  have hainv : ‖(ι a)⁻¹‖ = 1 := by rw [norm_inv, han, inv_one]
  refine ⟨integral_toC _, derivative_integ _, hZ, hD, (integral_toC _).smul hainv.le,
    (integral_toC _).smul han.le, ?_, (integral_toC _).smul hainv.le, ?_⟩
  · show (ι a)⁻¹ • toC (h * Wi) * ((ι a) • toC (hinv * Wp)) = 1
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha0, one_smul, ← map_mul,
      show h * Wi * (hinv * Wp) = (h * hinv) * (Wp * Wi) by ring, hh, hW, one_mul, map_one]
  · show (ι a)⁻¹ • toC (h * Wi) * ps Z = ps D + (p : ℂ_[p]) • ((ι a)⁻¹ • toC (G₁ * Wi))
    have hQ := congrArg (fun H => toC (H * Wi)) (hG.symm.trans hspec)
    simp only [map_mul, map_add, toC_coe, PowerSeries.map_C, map_natCast] at hQ
    have hWq := congrArg toC hW
    rw [map_mul, map_one] at hWq
    simp only [PowerSeries.smul_eq_C_mul, map_mul]
    have hcc : PowerSeries.C (ι a)⁻¹ * PowerSeries.C (ι a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    have hpC : ((p : ℕ) : PowerSeries ℂ_[p]) = PowerSeries.C (p : ℂ_[p]) := (map_natCast _ _).symm
    linear_combination PowerSeries.C (ι a)⁻¹ * hQ +
      (PowerSeries.C (ι a)⁻¹ * toC Wi * toC G₁) * hpC +
      (ps D * PowerSeries.C (ι a)⁻¹ * PowerSeries.C (ι a)) * hWq + ps D * hcc

end Risch.JacK.Cp
