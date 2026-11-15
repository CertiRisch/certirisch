import Risch.JacK.MumCompose
import Risch.Jac.ComposeData

/-!
# ADR 0027 K6 (F5): the divisor identity of one Cantor composition, at every point

Over a field `k` (`2 ≠ 0`), `y² = P` with `P` separable of odd degree: for the data of a
composition (`Risch.Jac.ComposeData`, as `compose_data` gives) with valid `(uᵢ, vᵢ)`
(`uᵢ ∣ P − vᵢ²`), at every point `(a, b)`:
`mpDivK u₁ v₁ + mpDivK u₂ v₂ = ord(d) + mpDivK u₃ v₃` (`compose_pt`; ADR 0023's V3 at the Mumford
level).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type} [Field k]

lemma ofAB_zero (P A : k[X]) : ofAB P A 0 = AdjoinRoot.of _ A := by simp [ofAB]

lemma ofAB_y_sub (P v : k[X]) : ofAB P (-v) 1 = AdjoinRoot.root _ - AdjoinRoot.of _ v := by
  simp [ofAB]; ring

lemma root_sq (P : k[X]) :
    (AdjoinRoot.root (X ^ 2 - C P : (k[X])[X])) ^ 2 = AdjoinRoot.of _ P := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C P : (k[X])[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

lemma odd_ne_sq {P v : k[X]} (hP : Odd P.natDegree) : P - v ^ 2 ≠ 0 := by
  intro h0
  have := congrArg natDegree (sub_eq_zero.1 h0)
  rw [natDegree_pow] at this
  obtain ⟨j, hj⟩ := hP; omega

lemma ordAt_x_ne_top {P A : k[X]} (hA : A ≠ 0) {a b : k} : ordAt P A 0 a b ≠ ⊤ := by
  unfold ordAt
  split_ifs
  · rw [nrm, zero_pow two_ne_zero, zero_mul, sub_zero, order_sh_eq _ (pow_ne_zero 2 hA) a]
    exact ENat.coe_ne_top _
  · simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← sh, order_sh_eq A hA a]; exact ENat.coe_ne_top _

lemma ordAt_C {P : k[X]} {c : k} (hc : c ≠ 0) {a b : k} : ordAt P (C c) 0 a b = 0 := by
  unfold ordAt
  split_ifs
  · rw [nrm, zero_pow two_ne_zero, zero_mul, sub_zero, ← C_pow,
      order_sh_eq _ (C_ne_zero.2 (pow_ne_zero 2 hc)) a, rootMultiplicity_C]; rfl
  · simp only [sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
    rw [← sh, order_sh_eq _ (C_ne_zero.2 hc) a, rootMultiplicity_C]; rfl

/-- **One composition, at a point.** -/
theorem compose_pt (h2 : (2 : k) ≠ 0) {P u1 v1 u2 v2 u3 v3 d : k[X]} (hsep : P.Separable)
    (hPodd : Odd P.natDegree) (hdata : Risch.Jac.ComposeData P u1 v1 u2 v2 u3 v3 d)
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0)
    (hd1 : u1 ∣ P - v1 ^ 2) (hd2 : u2 ∣ P - v2 ^ 2) (hd3 : u3 ∣ P - v3 ^ 2)
    {a b : k} (hab : b ^ 2 = P.eval a) :
    (mpDivK u1 v1 a b : ℕ∞) + mpDivK u2 v2 a b = ordAt P d 0 a b + mpDivK u3 v3 a b := by
  obtain ⟨e1, e2, g, w, r, X1, X2, s1, s2, s3, cc, hcc, hd0, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ :=
    hdata.ex
  obtain ⟨a1, HA1⟩ := hd1
  obtain ⟨a2, HA2⟩ := hd2
  obtain ⟨h, hh⟩ := exists_ptHom h2 hsep hab
  set φ := AdjoinRoot.of (X ^ 2 - C P : (k[X])[X])
  set Y := AdjoinRoot.root (X ^ 2 - C P : (k[X])[X])
  have hY : Y ^ 2 = φ P := root_sq P
  -- the identities in `k[X]`, then in `CR P`
  have hQd : d * ((v1 + v2) * w - v1 * v2 - P) = -(u1 * u2) * (s1 * a2 + s2 * a1) := by
    linear_combination (v1 + v2) * H9 - (v1 * v2 + P) * H8 - s1 * u1 * HA2 - s2 * u2 * HA1
  have hp1 : u1 * u2 = d * (d * C cc * u3) := by
    linear_combination u2 * H1 + d * e1 * H2 + d * d * H3
  have hQ' : (v1 + v2) * w - v1 * v2 - P = -(d * C cc * u3) * (s1 * a2 + s2 * a1) := by
    apply mul_left_cancel₀ hd0; rw [hQd, hp1]; ring
  have L1 : φ u1 = φ d * φ e1 := by have := congrArg φ H1; simpa using this
  have L2 : φ u2 = φ d * φ e2 := by have := congrArg φ H2; simpa using this
  have L3 : φ e1 * φ e2 = φ (C cc) * φ u3 := by have := congrArg φ H3; simpa using this
  have L4 : φ v1 + φ v2 = φ d * φ g := by have := congrArg φ H4; simpa using this
  have L5 : φ v3 = φ w - φ u3 * φ r := by have := congrArg φ H5; simpa using this
  have L6 : φ d * (φ w - φ v1) = φ u1 * φ X1 := by have := congrArg φ H6; simpa using this
  have L7 : φ d * (φ w - φ v2) = φ u2 * φ X2 := by have := congrArg φ H7; simpa using this
  have L8 : φ d = φ s1 * φ u1 + φ s2 * φ u2 + φ s3 * (φ v1 + φ v2) := by
    have := congrArg φ H8; simpa using this
  have L9 : φ d * φ w = φ s1 * φ u1 * φ v2 + φ s2 * φ u2 * φ v1 + φ s3 * (φ v1 * φ v2 + φ P) := by
    have := congrArg φ H9; simpa using this
  have LQ : (φ v1 + φ v2) * φ w - φ v1 * φ v2 - φ P =
      -(φ d * φ (C cc) * φ u3) * (φ s1 * φ a2 + φ s2 * φ a1) := by
    have := congrArg φ hQ'; simpa using this
  have I1 : φ u1 * φ u2 = φ d * (φ d * φ (C cc) * φ u3) := by
    linear_combination φ u2 * L1 + φ d * φ e1 * L2 + φ d * φ d * L3
  have I2 : φ u1 * (Y - φ v2) =
      φ d * (φ e1 * (Y - φ v3) + φ u3 * (φ (C cc) * φ X2 - φ e1 * φ r)) := by
    linear_combination (Y - φ v2) * L1 + φ d * φ e1 * L5 + φ e1 * L7 + φ e1 * φ X2 * L2 +
      φ d * φ X2 * L3
  have I3 : φ u2 * (Y - φ v1) =
      φ d * (φ e2 * (Y - φ v3) + φ u3 * (φ (C cc) * φ X1 - φ e2 * φ r)) := by
    linear_combination (Y - φ v1) * L2 + φ d * φ e2 * L5 + φ e2 * L6 + φ e2 * φ X1 * L1 +
      φ d * φ X1 * L3
  have I4 : (Y - φ v1) * (Y - φ v2) =
      φ d * (-φ g * (Y - φ v3) + φ u3 * (φ (C cc) * (φ s1 * φ a2 + φ s2 * φ a1) + φ g * φ r)) := by
    linear_combination hY - Y * L4 - φ d * φ g * L5 + φ w * L4 - LQ
  have IB : φ d * (Y - φ w) = φ s1 * φ u1 * (Y - φ v2) + φ s2 * φ u2 * (Y - φ v1) -
      φ s3 * ((Y - φ v1) * (Y - φ v2)) := by
    linear_combination Y * L8 - L9 + φ s3 * hY
  -- the valuation facts
  have hνof : ∀ A : k[X], ν h (φ A) = ordAt P A 0 a b := fun A => by
    rw [hh, ofAB_zero]; rfl
  have hνy : ∀ v : k[X], ν h (Y - φ v) = ordAt P (-v) 1 a b := fun v => by
    rw [hh, ofAB_y_sub]; rfl
  have hfin : ∀ A : k[X], A ≠ 0 → h (φ A) ≠ 0 := by
    intro A hA h0
    have htop : ordAt P A 0 a b = ⊤ := by rw [← hνof, ν, h0, PowerSeries.order_zero]
    exact ordAt_x_ne_top hA htop
  have n_cc : ν h (φ (C cc)) = 0 := by rw [hνof]; exact ordAt_C hcc
  have hm : ∀ {u v : k[X]}, u ≠ 0 → u ∣ P - v ^ 2 →
      ((mpDivK u v a b : ℕ) : ℕ∞) = min (ν h (φ u)) (ν h (Y - φ v)) := fun hu hdv => by
    rw [hνof, hνy]; exact mu_eq h2 hsep hu hdv (odd_ne_sq hPodd) hab
  have hspec : 0 < ((mpDivK u1 v1 a b : ℕ) : ℕ∞) → 0 < ((mpDivK u2 v2 a b : ℕ) : ℕ∞) →
      ν h (φ d) + (mpDivK u1 v1 a b : ℕ) + (mpDivK u2 v2 a b : ℕ) ≤ ν h (φ u1) + ν h (φ u2) := by
    intro hp1 hp2
    have hm1 := hm hu1 ⟨a1, HA1⟩
    have hm2 := hm hu2 ⟨a2, HA2⟩
    have hle1 : ((mpDivK u1 v1 a b : ℕ) : ℕ∞) ≤ ν h (φ u1) := hm1 ▸ min_le_left _ _
    have hle2 : ((mpDivK u2 v2 a b : ℕ) : ℕ∞) ≤ ν h (φ u2) := hm2 ▸ min_le_left _ _
    have hpos : ∀ {u v : k[X]}, 0 < ((mpDivK u v a b : ℕ) : ℕ∞) → u.eval a = 0 ∧ v.eval a = b := by
      intro u v hp
      by_contra hc
      have : mpDivK u v a b = 0 := by unfold mpDivK; rw [if_neg hc]
      rw [this] at hp; exact lt_irrefl _ hp
    obtain ⟨hu1a, hv1a⟩ := hpos hp1
    obtain ⟨hu2a, hv2a⟩ := hpos hp2
    by_cases hb : b = 0
    · subst hb
      have ha : P.eval a = 0 := by rw [← hab]; ring
      have hy : ∀ v : k[X], ν h (Y - φ v) ≤ 1 := fun v => by
        rw [hνy]
        simp only [ordAt, ↓reduceIte, nrm, neg_sq, one_pow, one_mul]
        rw [show v ^ 2 - P = -(P - v ^ 2) by ring, sh, Polynomial.neg_comp, Polynomial.coe_neg,
          PowerSeries.order_neg, ← sh, order_sh_eq _ (odd_ne_sq hPodd) a, mult_wei' hsep ha
          (odd_ne_sq hPodd)]
        split_ifs <;> simp
      have hm1le : ((mpDivK u1 v1 a 0 : ℕ) : ℕ∞) ≤ 1 := (hm1 ▸ min_le_right _ _).trans (hy v1)
      have hm2le : ((mpDivK u2 v2 a 0 : ℕ) : ℕ∞) ≤ 1 := (hm2 ▸ min_le_right _ _).trans (hy v2)
      have hu2two : (2 : ℕ∞) ≤ ν h (φ u2) := by
        rw [hνof]
        simp only [ordAt, ↓reduceIte, nrm, zero_pow two_ne_zero, zero_mul, sub_zero, sh_pow,
          PowerSeries.order_pow, order_sh_eq u2 hu2 a]
        have : 1 ≤ rootMultiplicity a u2 := by
          rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, rootMultiplicity_pos hu2]; exact hu2a
        rw [two_nsmul]; exact_mod_cast (by omega : 2 ≤ rootMultiplicity a u2 + rootMultiplicity a u2)
      have hdu1 : ν h (φ d) ≤ ν h (φ u1) := by rw [L1, ν_mul]; exact le_self_add
      calc ν h (φ d) + (mpDivK u1 v1 a 0 : ℕ) + (mpDivK u2 v2 a 0 : ℕ)
          ≤ ν h (φ u1) + (1 + 1) := by rw [add_assoc]; exact add_le_add hdu1 (add_le_add hm1le hm2le)
        _ ≤ ν h (φ u1) + ν h (φ u2) := add_le_add le_rfl (by simpa [one_add_one_eq_two] using hu2two)
    · -- `d(a) ≠ 0`: `v₁(a) + v₂(a) = 2b`
      have hda : d.eval a ≠ 0 := by
        intro h0
        have := congrArg (eval a) H4
        rw [eval_add, eval_mul, h0, zero_mul, hv1a, hv2a, ← two_mul] at this
        exact hb ((mul_eq_zero.1 this).resolve_left h2)
      have hν0 : ν h (φ d) = 0 := by
        rw [hνof]
        simp only [ordAt, hb, ↓reduceIte, sh, Polynomial.coe_zero, zero_comp, zero_mul, add_zero]
        rw [← sh, order_sh_eq d hd0 a, rootMultiplicity_eq_zero hda]; rfl
      rw [hν0, zero_add]
      exact add_le_add hle1 hle2
  have hcore := compose_core h I1 I2 I3 I4 IB L5 L1 L2 n_cc (hfin d hd0) (hfin u1 hu1)
    (hfin u2 hu2) (hfin u3 hu3) (hm hu1 ⟨a1, HA1⟩) (hm hu2 ⟨a2, HA2⟩) (hm hu3 hd3) hspec
  rw [hνof] at hcore
  rw [← hcore]

end Risch.JacK.Mum
