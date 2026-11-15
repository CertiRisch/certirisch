import Risch.JacK.MumMu

/-!
# ADR 0027 K6 (F5): the valuation core of one Cantor composition

ADR 0023's `ComposeDiv.finite_core`, ported to a valuation `ν = order ∘ h` with `h : R →+* k⟦t⟧`
(F1's orders at a point of `y² = P`, through `MumRing`'s point homs; all values in `ℕ∞`): from the
composition's generator identities and `hspec`, `ν(d) + m₃ = m₁ + m₂` (`compose_core`), where
`mᵢ = min(ν uᵢ, ν(y − vᵢ))` are the multiplicities (`mu_eq`).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type*} [Field k]

lemma le_min_add_min' {X a b c d : ℕ∞} (h1 : X ≤ a + c) (h2 : X ≤ a + d) (h3 : X ≤ b + c)
    (h4 : X ≤ b + d) : X ≤ min a b + min c d := by
  rcases min_choice a b with ha | ha <;> rcases min_choice c d with hc | hc <;> rw [ha, hc] <;>
    assumption

section Core

variable {R : Type*} [CommRing R] (h : R →+* PowerSeries k)

/-- The valuation `order ∘ h`. -/
noncomputable def ν (z : R) : ℕ∞ := (h z).order

lemma ν_mul (x y : R) : ν h (x * y) = ν h x + ν h y := by
  simp only [ν, map_mul, PowerSeries.order_mul]

lemma ν_add (x y : R) : min (ν h x) (ν h y) ≤ ν h (x + y) := by
  simp only [ν, map_add]; exact PowerSeries.min_order_le_order_add _ _

lemma ν_neg (x : R) : ν h (-x) = ν h x := by simp only [ν, map_neg, PowerSeries.order_neg]

lemma ν_sub (x y : R) : min (ν h x) (ν h y) ≤ ν h (x - y) := by
  rw [sub_eq_add_neg, ← ν_neg h y]; exact ν_add h x (-y)

lemma ν_ne_top {x : R} (hx : h x ≠ 0) : ∃ n : ℕ, ν h x = n :=
  ENat.ne_top_iff_exists.1 (by rw [ν, Ne, PowerSeries.order_eq_top]; exact hx) |>.imp
    fun _ h' => h'.symm

/-- **The valuation core of one composition** (`ComposeDiv.finite_core` at the Mumford level). -/
theorem compose_core {Y u1 u2 u3 v1 v2 v3 dL e1 e2 g w r X1 X2 s1 s2 s3 ccL a1 a2 : R}
    (I1 : u1 * u2 = dL * (dL * ccL * u3))
    (I2 : u1 * (Y - v2) = dL * (e1 * (Y - v3) + u3 * (ccL * X2 - e1 * r)))
    (I3 : u2 * (Y - v1) = dL * (e2 * (Y - v3) + u3 * (ccL * X1 - e2 * r)))
    (I4 : (Y - v1) * (Y - v2) = dL * (-g * (Y - v3) + u3 * (ccL * (s1 * a2 + s2 * a1) + g * r)))
    (IB : dL * (Y - w) = s1 * u1 * (Y - v2) + s2 * u2 * (Y - v1) - s3 * ((Y - v1) * (Y - v2)))
    (H5 : v3 = w - u3 * r) (H1 : u1 = dL * e1) (H2 : u2 = dL * e2)
    (n_cc : ν h ccL = 0) (hdL : h dL ≠ 0) (hu1 : h u1 ≠ 0) (hu2 : h u2 ≠ 0) (hu3 : h u3 ≠ 0)
    {m1 m2 m3 : ℕ∞}
    (hm1 : m1 = min (ν h u1) (ν h (Y - v1))) (hm2 : m2 = min (ν h u2) (ν h (Y - v2)))
    (hm3 : m3 = min (ν h u3) (ν h (Y - v3)))
    (hspec : 0 < m1 → 0 < m2 → ν h dL + m1 + m2 ≤ ν h u1 + ν h u2) :
    ν h dL + m3 = m1 + m2 := by
  obtain ⟨od, hod⟩ := ν_ne_top h hdL
  obtain ⟨o1, ho1⟩ := ν_ne_top h hu1
  obtain ⟨o2, ho2⟩ := ν_ne_top h hu2
  obtain ⟨o3, ho3⟩ := ν_ne_top h hu3
  have k1 : ν h u1 + ν h u2 = ν h dL + ν h dL + ν h u3 := by
    rw [← ν_mul, I1, ν_mul, ν_mul, ν_mul, n_cc, add_zero, add_assoc]
  have kd1 : ν h dL ≤ ν h u1 := by rw [H1, ν_mul]; exact le_self_add
  have kd2 : ν h dL ≤ ν h u2 := by rw [H2, ν_mul]; exact le_self_add
  have hm1u : m1 ≤ ν h u1 := hm1 ▸ min_le_left _ _
  have hm1y : m1 ≤ ν h (Y - v1) := hm1 ▸ min_le_right _ _
  have hm2u : m2 ≤ ν h u2 := hm2 ▸ min_le_left _ _
  have hm2y : m2 ≤ ν h (Y - v2) := hm2 ▸ min_le_right _ _
  have hm3u : m3 ≤ ν h u3 := hm3 ▸ min_le_left _ _
  have hm3y : m3 ≤ ν h (Y - v3) := hm3 ▸ min_le_right _ _
  have gen : ∀ a b : R, m3 ≤ ν h (a * (Y - v3) + u3 * b) := by
    intro a b
    refine le_trans (le_min ?_ ?_) (ν_add h _ _)
    · rw [ν_mul]; exact hm3y.trans le_add_self
    · rw [ν_mul]; exact hm3u.trans le_self_add
  set X := ν h dL + m3 with hX
  have hA1 : X ≤ ν h u1 + ν h u2 := by
    rw [← ν_mul, I1, ν_mul, ν_mul, ν_mul]
    exact add_le_add le_rfl (hm3u.trans le_add_self)
  have hA2 : X ≤ ν h u1 + ν h (Y - v2) := by
    rw [← ν_mul, I2, ν_mul]; exact add_le_add le_rfl (gen _ _)
  have hA3 : X ≤ ν h (Y - v1) + ν h u2 := by
    rw [← ν_mul, mul_comm, I3, ν_mul]; exact add_le_add le_rfl (gen _ _)
  have hA4 : X ≤ ν h (Y - v1) + ν h (Y - v2) := by
    rw [← ν_mul, I4, ν_mul]; exact add_le_add le_rfl (gen _ _)
  have hA : X ≤ m1 + m2 := by rw [hm1, hm2]; exact le_min_add_min' hA1 hA2 hA3 hA4
  -- `m₁ + m₂ ≤ ν d + ν u₃`
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, m1 = n :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by rw [ho1]; exact ENat.coe_ne_top _) hm1u)
      |>.imp fun _ h' => h'.symm
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, m2 = n :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by rw [ho2]; exact ENat.coe_ne_top _) hm2u)
      |>.imp fun _ h' => h'.symm
  have hB1 : m1 + m2 ≤ ν h dL + ν h u3 := by
    simp only [hod, ho1, ho2, ho3] at k1 kd1 kd2
    rw [hn1, hn2, hod, ho3]
    have hm1u' := hm1u; have hm2u' := hm2u
    rw [hn1, ho1] at hm1u'; rw [hn2, ho2] at hm2u'
    norm_cast at k1 kd1 kd2 hm1u' hm2u' ⊢
    rcases Nat.eq_zero_or_pos n1 with h1 | h1
    · omega
    rcases Nat.eq_zero_or_pos n2 with h2 | h2
    · omega
    have h3 := hspec (by rw [hn1]; exact_mod_cast h1) (by rw [hn2]; exact_mod_cast h2)
    simp only [hod, hn1, hn2, ho1, ho2] at h3
    norm_cast at h3
    omega
  have hB2 : m1 + m2 ≤ ν h dL + ν h (Y - v3) := by
    rw [← ν_mul, show dL * (Y - v3) = dL * (Y - w) + dL * u3 * r by rw [H5]; ring, IB]
    refine le_trans (le_min ?_ ?_) (ν_add h _ _)
    · refine le_trans (le_min (le_trans (le_min ?_ ?_) (ν_add h _ _)) ?_) (ν_sub h _ _)
      · rw [ν_mul, ν_mul, add_assoc]
        exact (add_le_add hm1u hm2y).trans le_add_self
      · rw [ν_mul, ν_mul, add_assoc, add_comm m1]
        exact (add_le_add hm2u hm1y).trans le_add_self
      · rw [ν_mul, ν_mul]
        exact (add_le_add hm1y hm2y).trans le_add_self
    · rw [ν_mul, ν_mul]
      exact hB1.trans le_self_add
  have hB : m1 + m2 ≤ X := by
    rw [hX, hm3, ← min_add_add_left]; exact le_min hB1 hB2
  exact le_antisymm hA hB

end Core

/-- **Every point of `y² = P` (`P` separable) has a point hom computing F1's orders.** -/
theorem exists_ptHom (h2 : (2 : k) ≠ 0) {P : k[X]} (hsep : P.Separable) {a b : k}
    (hab : b ^ 2 = P.eval a) :
    ∃ h : CR P →+* PowerSeries k, ∀ A B : k[X], ordAt P A B a b = (h (ofAB P A B)).order := by
  by_cases hb : b = 0
  · subst hb
    have ha : P.eval a = 0 := by rw [← hab]; ring
    have hd : P.derivative.eval a ≠ 0 := by
      have := hsep.aeval_derivative_ne_zero (x := a) (by simpa [aeval_def] using ha)
      simpa [aeval_def] using this
    obtain ⟨x, hx, hx0⟩ := exists_wpar ha hd
    exact ⟨homW P x hx, fun A B => ordAt_eq_homW ha hd hx hx0 A B⟩
  · exact ⟨homPt P a b (br_spec h2 P hb hab).1, fun A B => ordAt_eq_homPt h2 P A B hb hab⟩

end Risch.JacK.Mum
