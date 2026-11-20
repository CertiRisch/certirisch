import Risch.G5.RiemTors
import Risch.G5.RedNormNe

/-!
# G5c milestone 4 (C5a-1′, ADR 0038 amendment F, review L-4): `LinEqK` subtraction

On `yⁿ = F` over an algebraically closed field (`n ≠ 0`, `F` with a simple root): the difference of
two principal divisors is principal (`prinK_sub`), so linear equivalence subtracts (`linEqK_sub`).
`div(b₁/q₁) − div(b₂/q₂) = div(b₁·c·q₂ / (q₁·N(b₂)))` with `b₂·c = N(b₂)` (`exists_invRep`).
E-S5's proof inlined this step; it is factored out here.
-/

namespace Risch.G5

open Polynomial

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- `b ≠ 0` in a principal relation (`ordK q` is finite at `∞`). -/
lemma prinK_b_ne_zero' (n : ℕ) (hn : 0 < n) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X])
    (q : K[X]) (h : PrinK n F D b q) : b ≠ 0 := by
  rintro rfl
  have h1 := h.2.2 none trivial
  rw [ordK_cstK_inf n F q h.1] at h1
  have : ordK n F (0 : Fin n → K[X]) none = ⊤ := by
    simp only [ordK, nrmK_zero n hn, ite_true]
  rw [this, ← WithTop.coe_add] at h1
  exact WithTop.top_ne_coe h1

/-- **The difference of two principal divisors is principal.** -/
theorem prinK_sub (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0) (a : K)
    (ha : X - Polynomial.C a ∣ F) (ha2 : ¬ (X - Polynomial.C a) ^ 2 ∣ F)
    {D₁ D₂ : PtK K →₀ ℤ} {b₁ b₂ : Fin n → K[X]} {q₁ q₂ : K[X]}
    (h₁ : PrinK n F D₁ b₁ q₁) (h₂ : PrinK n F D₂ b₂ q₂) :
    ∃ (b : Fin n → K[X]) (q : K[X]), PrinK n F (D₁ - D₂) b q := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  obtain ⟨hq₁, hs₁, he₁⟩ := h₁
  obtain ⟨hq₂, hs₂, he₂⟩ := h₂
  have hb₁ := prinK_b_ne_zero' n hn0 F D₁ b₁ q₁ ⟨hq₁, hs₁, he₁⟩
  have hb₂ := prinK_b_ne_zero' n hn0 F D₂ b₂ q₂ ⟨hq₂, hs₂, he₂⟩
  have hN₁ := nrmK_ne_zero n hn0 F a ha ha2 b₁ hb₁
  have hN₂ := nrmK_ne_zero n hn0 F a ha ha2 b₂ hb₂
  obtain ⟨c, hc⟩ := exists_invRep n hn0 F b₂
  obtain ⟨e, he⟩ := exists_prodRep n hn0 F b₁ c
  obtain ⟨b, hb⟩ := exists_prodRep n hn0 F e (cstK n q₂)
  refine ⟨b, q₁ * nrmK n F b₂, mul_ne_zero hq₁ hN₂, fun P hP => ?_, fun P hP => ?_⟩
  · by_contra hc'
    have : D₁ P ≠ 0 ∨ D₂ P ≠ 0 := by
      by_contra h0; push Not at h0; exact hP (by simp [h0.1, h0.2])
    rcases this with h | h
    · exact hc' (hs₁ P h)
    · exact hc' (hs₂ P h)
  -- orders: all finite on the curve
  have hfin : ∀ (v : Fin n → K[X]), nrmK n F v ≠ 0 → ordK n F v P ≠ ⊤ := by
    intro v hv
    rcases P with _ | ⟨ξ, η⟩
    · simp only [ordK, hv, ite_false]; exact WithTop.coe_ne_top
    · exact ordK_ne_top_aff n hn F v hv ξ η hP
  have hNc : nrmK n F (cstK n (nrmK n F b₂)) ≠ 0 := by
    rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ hN₂
  have hNc' : nrmK n F c ≠ 0 := by
    intro h0
    have := nrmK_mul n hn F hF0 _ _ _ hc
    rw [h0, mul_zero] at this; exact hNc this
  have o1 := ordK_mul n hn F hF0 _ _ _ hb P hP
  have o2 := ordK_mul n hn F hF0 _ _ _ he P hP
  have o3 := ordK_mul n hn F hF0 _ _ _ hc P hP
  have o4 := ordK_mul n hn F hF0 _ _ _ (isProdRep_cstK n hn0 F q₁ (nrmK n F b₂)) P hP
  rw [o1, o2, o4]
  have e1 := he₁ P hP
  have e2 := he₂ P hP
  rw [Finsupp.coe_sub, Pi.sub_apply]
  -- reduce to `ℤ`
  have f1 := hfin b₁ hN₁
  have f2 := hfin b₂ hN₂
  have f3 := hfin c hNc'
  have fq₁ := hfin (cstK n q₁) (by rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ hq₁)
  have fq₂ := hfin (cstK n q₂) (by rw [cstK_eq_polyB, nrmK_polyB]; exact pow_ne_zero _ hq₂)
  rw [o3] at *
  generalize ordK n F b₁ P = x₁ at *
  generalize ordK n F b₂ P = x₂ at *
  generalize ordK n F c P = x₃ at *
  generalize ordK n F (cstK n q₁) P = y₁ at *
  generalize ordK n F (cstK n q₂) P = y₂ at *
  induction x₁ using WithTop.recTopCoe with
  | top => exact absurd rfl f1
  | coe x₁ =>
  induction x₂ using WithTop.recTopCoe with
  | top => exact absurd rfl f2
  | coe x₂ =>
  induction x₃ using WithTop.recTopCoe with
  | top => exact absurd rfl f3
  | coe x₃ =>
  induction y₁ using WithTop.recTopCoe with
  | top => exact absurd rfl fq₁
  | coe y₁ =>
  induction y₂ using WithTop.recTopCoe with
  | top => exact absurd rfl fq₂
  | coe y₂ =>
  simp only [← WithTop.coe_add] at e1 e2 ⊢
  have e1' := WithTop.coe_injective e1
  have e2' := WithTop.coe_injective e2
  have key : x₁ + x₃ + y₂ = y₁ + (x₂ + x₃) + (D₁ P - D₂ P) := by linarith
  rw [key]

/-- **Linear equivalence subtracts.** -/
theorem linEqK_sub (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0) (a : K)
    (ha : X - Polynomial.C a ∣ F) (ha2 : ¬ (X - Polynomial.C a) ^ 2 ∣ F)
    {D E D' E' : PtK K →₀ ℤ} (h : LinEqK n F D E) (h' : LinEqK n F D' E') :
    LinEqK n F (D - D') (E - E') := by
  obtain ⟨b, q, hp⟩ := h
  obtain ⟨b', q', hp'⟩ := h'
  obtain ⟨b'', q'', hp''⟩ := prinK_sub n hn F hF0 a ha ha2 hp hp'
  refine ⟨b'', q'', ?_⟩
  have : D - D' - (E - E') = D - E - (D' - E') := by abel
  rw [this]; exact hp''

end AlgClosed

end Risch.G5
