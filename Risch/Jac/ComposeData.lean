import Risch.Jac.CantorValid

/-!
# The relations of one Cantor composition, in Mathlib's terms (ADR 0023 stage J5a, for V3)

For valid `D₁`, `D₂` and `D₃ = compose P D₁ D₂`: with `d = gcd`-part, `uᵢ = d·eᵢ`, `e₁e₂ = c·u₃`
(`c ≠ 0`), `v₁ + v₂ = d·g`, `d·w = N`, `v₃ = w − u₃·r`, `d·(w − vᵢ) = uᵢ·Xᵢ`, and the Bézout form
`d = s₁u₁ + s₂u₂ + s₃(v₁ + v₂)`.
-/

open Polynomial

namespace Risch.Jac

open CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

/-- The data of a composition, with its `gcd`-part `d`. -/
structure ComposeData {K : Type} [Field K] (P u₁ v₁ u₂ v₂ u₃ v₃ d : K[X]) : Prop where
  ex : ∃ (e₁ e₂ g w r X₁ X₂ s₁ s₂ s₃ : K[X]) (c : K), c ≠ 0 ∧ d ≠ 0 ∧
    u₁ = d * e₁ ∧ u₂ = d * e₂ ∧ e₁ * e₂ = Polynomial.C c * u₃ ∧ v₁ + v₂ = d * g ∧
    v₃ = w - u₃ * r ∧ d * (w - v₁) = u₁ * X₁ ∧ d * (w - v₂) = u₂ * X₂ ∧
    d = s₁ * u₁ + s₂ * u₂ + s₃ * (v₁ + v₂) ∧
    d * w = s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + P)

variable {K : Type} [Field K] [DecidableEq K]

/-- The `gcd`-part `d` of `compose` (as computed there). -/
def composeD (D₁ D₂ : MP K) : Poly K :=
  (CPolynomial.xgcd (CPolynomial.xgcd D₁.u D₂.u).1 (D₁.v + D₂.v)).1

/-- **The relations of `compose`.** -/
lemma compose_data {P : Poly K} {D₁ D₂ : MP K} (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :
    ComposeData (tp P) (tp D₁.u) (tp D₁.v) (tp D₂.u) (tp D₂.v) (tp (compose P D₁ D₂).u)
      (tp (compose P D₁ D₂).v) (tp (composeD D₁ D₂)) := by
  rw [valid_iff] at h₁ h₂
  obtain ⟨hm₁, -, hd₁⟩ := h₁
  obtain ⟨hm₂, -, hd₂⟩ := h₂
  have hb1 := CPolynomial.xgcd_bezout D₁.u D₂.u 0
  have hg1 := CPolynomial.xgcd_toPoly_eq_gcd D₁.u D₂.u
  rcases hR1 : CPolynomial.xgcd D₁.u D₂.u with ⟨g₁, a₁, b₁⟩
  rw [hR1] at hb1 hg1
  have hb2 := CPolynomial.xgcd_bezout g₁ (D₁.v + D₂.v) 0
  have hg2 := CPolynomial.xgcd_toPoly_eq_gcd g₁ (D₁.v + D₂.v)
  rcases hR2 : CPolynomial.xgcd g₁ (D₁.v + D₂.v) with ⟨g₂, a₂, b₂⟩
  rw [hR2] at hb2 hg2
  change g₁ = a₁ * D₁.u + b₁ * D₂.u at hb1
  change g₂ = a₂ * g₁ + b₂ * (D₁.v + D₂.v) at hb2
  simp only at hg1 hg2
  have hc : compose P D₁ D₂ = ⟨monicize ((D₁.u * D₂.u) / (g₂ * g₂)),
      ((a₂ * a₁ * D₁.u * D₂.v + a₂ * b₁ * D₂.u * D₁.v + b₂ * (D₁.v * D₂.v + P)) / g₂) %
        monicize ((D₁.u * D₂.u) / (g₂ * g₂))⟩ := by
    simp only [compose, hR1, hR2]
  rw [hc]
  set s₁ := tp (a₂ * a₁); set s₂ := tp (a₂ * b₁); set s₃ := tp b₂
  have hd : tp g₂ = s₁ * tp D₁.u + s₂ * tp D₂.u + s₃ * (tp D₁.v + tp D₂.v) := by
    rw [← CPolynomial.toPoly_add, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul,
      ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, ← CPolynomial.toPoly_add]
    congr 1; rw [hb2, hb1]; ring
  have hdg1 : tp g₂ ∣ tp g₁ := by rw [hg2]; exact EuclideanDomain.gcd_dvd_left _ _
  have hdv : tp g₂ ∣ tp D₁.v + tp D₂.v := by
    rw [hg2, ← CPolynomial.toPoly_add]; exact EuclideanDomain.gcd_dvd_right _ _
  have hdu1 : tp g₂ ∣ tp D₁.u := hdg1.trans (by rw [hg1]; exact EuclideanDomain.gcd_dvd_left _ _)
  have hdu2 : tp g₂ ∣ tp D₂.u := hdg1.trans (by rw [hg1]; exact EuclideanDomain.gcd_dvd_right _ _)
  have hu1 : tp D₁.u ≠ 0 := hm₁.ne_zero
  have hu2 : tp D₂.u ≠ 0 := hm₂.ne_zero
  have hd0 : tp g₂ ≠ 0 := fun h0 => hu1 (zero_dvd_iff.1 (h0 ▸ hdu1))
  obtain ⟨e₁, he₁⟩ := hdu1
  obtain ⟨e₂, he₂⟩ := hdu2
  obtain ⟨g, hg⟩ := hdv
  obtain ⟨a₁', ha₁⟩ := hd₁
  obtain ⟨a₂', ha₂⟩ := hd₂
  set N := s₁ * tp D₁.u * tp D₂.v + s₂ * tp D₂.u * tp D₁.v + s₃ * (tp D₁.v * tp D₂.v + tp P)
    with hN
  have hdN : tp g₂ ∣ N := (CantorCore.compose_core hd ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hd0 ⟨a₁', ha₁⟩
    ⟨a₂', ha₂⟩).1
  obtain ⟨w, hw⟩ := hdN
  have hq : tp D₁.u * tp D₂.u / (tp g₂ * tp g₂) = e₁ * e₂ := by
    rw [he₁, he₂, show tp g₂ * e₁ * (tp g₂ * e₂) = (tp g₂ * tp g₂) * (e₁ * e₂) by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero hd0 hd0)]
  have hq0 : e₁ * e₂ ≠ 0 := by
    intro h0; apply mul_ne_zero hu1 hu2; rw [he₁, he₂]
    calc tp g₂ * e₁ * (tp g₂ * e₂) = (tp g₂ * tp g₂) * (e₁ * e₂) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hlc : (e₁ * e₂).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have hU : tp (monicize ((D₁.u * D₂.u) / (g₂ * g₂))) =
      Polynomial.C (e₁ * e₂).leadingCoeff⁻¹ * (e₁ * e₂) := by
    rw [tp_monicize, tp_div, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, hq]
  have hUm : (Polynomial.C (e₁ * e₂).leadingCoeff⁻¹ * (e₁ * e₂)).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hNtp : tp ((a₂ * a₁ * D₁.u * D₂.v + a₂ * b₁ * D₂.u * D₁.v + b₂ * (D₁.v * D₂.v + P)) / g₂) =
      w := by
    rw [tp_div]
    have : tp (a₂ * a₁ * D₁.u * D₂.v + a₂ * b₁ * D₂.u * D₁.v + b₂ * (D₁.v * D₂.v + P)) = N := by
      simp only [hN, s₁, s₂, s₃, CPolynomial.toPoly_add, CPolynomial.toPoly_mul]
    rw [this, hw, mul_div_cancel_left₀ _ hd0]
  have hcd : composeD D₁ D₂ = g₂ := by simp only [composeD, hR1, hR2]
  rw [hcd]
  refine ⟨e₁, e₂, g, w, w / (Polynomial.C (e₁ * e₂).leadingCoeff⁻¹ * (e₁ * e₂)),
    s₁ * (tp D₂.v - tp D₁.v) + s₃ * a₁', s₂ * (tp D₁.v - tp D₂.v) + s₃ * a₂', s₁, s₂, s₃,
    (e₁ * e₂).leadingCoeff, hlc, hd0, he₁, he₂, ?_, hg, ?_, ?_, ?_, hd, ?_⟩
  · rw [hU, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc, Polynomial.C_1, one_mul]
  · rw [tp_mod_monic _ _ (hU ▸ hUm), hU, hNtp, EuclideanDomain.mod_eq_sub_mul_div]
  · rw [mul_sub, ← hw, hN, hd]; linear_combination s₃ * ha₁
  · rw [mul_sub, ← hw, hN, hd]; linear_combination s₃ * ha₂
  · rw [← hw]

end Risch.Jac
