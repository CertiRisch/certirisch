import Risch.JacK.F8Split
import Risch.JacK.MumPattern

/-!
# ADR 0027 K6 (F8): the reduced function of a char-0 function

A function `A₁ + B₁·y` over `ℚ_p` whose finite orders over `ℚ̄_p` are the counts of `Z` has a
reduction `R₁ + R₂·y` over `𝓀[𝕂]` whose orders are the counts of `Z`'s specialization `specMS Z`
(the integral points, reduced). This is F7 (`spec_x`, `spec_pair'`) applied to `exists_split`'s
factors; Gauss's lemma is not needed, since `R₁ + R₂·y := h̄·(Ā + B̄·y)`.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "ι" => algebraMap ℚ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The specialization of a multiset of points: the integral ones, reduced. -/
noncomputable def specMS (Z : Multiset (𝕂 × 𝕂)) : Multiset (𝓀[𝕂] × 𝓀[𝕂]) :=
  (Z.filter fun s => ‖s.1‖ ≤ 1).map fun s => (rd s.1, rd s.2)

lemma specMS_add (Z₁ Z₂ : Multiset (𝕂 × 𝕂)) : specMS (Z₁ + Z₂) = specMS Z₁ + specMS Z₂ := by
  simp [specMS, Multiset.filter_add]

open Classical in
lemma specCount_eq_count (Z : Multiset (𝕂 × 𝕂)) (ξ η : 𝓀[𝕂]) :
    specCount Z ξ η = (specMS Z).count (ξ, η) := by
  rw [specCount, specMS, Multiset.count_map, Multiset.filter_filter]
  congr 1
  refine Multiset.filter_congr fun s _ => ?_
  rw [Prod.ext_iff]
  exact ⟨fun h => ⟨⟨h.2.1.symm, h.2.2.symm⟩, h.1⟩, fun h => ⟨h.2, h.1.1.symm, h.1.2.symm⟩⟩

lemma specMS_card_le (Z : Multiset (𝕂 × 𝕂)) : (specMS Z).card ≤ Z.card := by
  rw [specMS, Multiset.card_map]; exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- The specialization of points on the curve lies on the reduced curve. -/
lemma specMS_on_curve {f : ℤ_[p][X]} {Z : Multiset (𝕂 × 𝕂)}
    (hZ : ∀ s ∈ Z, s.2 ^ 2 = (f.map ψ).eval s.1) :
    ∀ s ∈ specMS Z, s.2 ^ 2 = (redK f).eval s.1 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hs
  obtain ⟨ht1, ht2⟩ := Multiset.mem_filter.1 ht
  exact (rd_sq_of_curve ht2 (hZ t ht1)).2

lemma zeroMS_on_curve {k : Type} [Field k] {P A B : k[X]} (hcop : IsCoprime A B)
    (hN : Mum.nrm P A B ≠ 0) : ∀ s ∈ Mum.zeroMS P A B, s.2 ^ 2 = P.eval s.1 := by
  intro s hs
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hs
  have h := (mem_roots hN).1 hα
  rw [IsRoot, Mum.nrm, eval_sub, eval_mul, eval_pow, eval_pow, sub_eq_zero] at h
  have hB : B.eval α ≠ 0 := by
    intro hB
    rw [hB] at h
    have hA : A.eval α = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [h]; ring)
    exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' (dvd_iff_isRoot.2 hA) (dvd_iff_isRoot.2 hB))
  simp only
  rw [Mum.yAt, div_pow, neg_sq, h]; field_simp

lemma zeroMSx_on_curve {k : Type} [Field k] [IsAlgClosed k] (P h : k[X]) :
    ∀ s ∈ Mum.zeroMSx P h, s.2 ^ 2 = P.eval s.1 := by
  intro s hs
  obtain ⟨γ, -, hγ⟩ := Multiset.mem_bind.1 hs
  rcases Multiset.mem_cons.1 hγ with rfl | hγ
  · exact Mum.sqrtP_sq P γ
  · rw [Multiset.mem_singleton.1 hγ]; simp only [neg_sq]; exact Mum.sqrtP_sq P γ

open Classical in
/-- **The reduced function** (F7 + the `gcd` split). -/
theorem exists_spec_fn (hp2 : p ≠ 2) {f : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    {A₁ B₁ : ℚ_[p][X]} (h : A₁ ≠ 0 ∨ B₁ ≠ 0) {Z : Multiset (𝕂 × 𝕂)}
    (hZ : ∀ s ∈ Z, s.2 ^ 2 = (f.map ψ).eval s.1)
    (hord : ∀ x y : 𝕂, y ^ 2 = (f.map ψ).eval x →
      Mum.ordAt (f.map ψ) (A₁.map ι) (B₁.map ι) x y = (Z.count (x, y) : ℕ∞)) :
    ∃ R₁ R₂ : 𝓀[𝕂][X], ∀ ξ η : 𝓀[𝕂], η ^ 2 = (redK f).eval ξ →
      Mum.ordAt (redK f) R₁ R₂ ξ η = ((specMS Z).count (ξ, η) : ℕ∞) := by
  have h2 : (2 : 𝕂) ≠ 0 := two_ne_zero
  have h2k : (2 : 𝓀[𝕂]) ≠ 0 := Unram.two_ne_zero_res hp2
  obtain ⟨c, hz, A, B, hc, hzr, hAB, hcop, hA₁, hB₁⟩ := exists_split h
  have hz0 : hz.map ψ ≠ 0 := by
    intro h0
    have : hz = 0 := (Polynomial.map_eq_zero_iff psi_injective).1 h0
    exact hzr (by rw [this, Polynomial.map_zero])
  have hNr := norm_red_ne_zero hf hAB
  have hNψ : Mum.nrm (f.map ψ) (A.map ψ) (B.map ψ) ≠ 0 := by
    rw [← map_psi_nrm]
    refine (Polynomial.map_ne_zero_iff psi_injective).2 fun h0 => hNr ?_
    rw [h0, Polynomial.map_zero]
  -- `Z` is the zero multiset of `h·(A + B·y)`
  have hZeq : Z = Mum.zeroMSx (f.map ψ) (hz.map ψ) + Mum.zeroMS (f.map ψ) (A.map ψ) (B.map ψ) := by
    ext s
    obtain ⟨x, y⟩ := s
    by_cases hxy : y ^ 2 = (f.map ψ).eval x
    · have e := hord x y hxy
      have hsplit : Mum.ordAt (f.map ψ) (A₁.map ι) (B₁.map ι) x y =
          Mum.ordAt (f.map ψ) (hz.map ψ) 0 x y + Mum.ordAt (f.map ψ) (A.map ψ) (B.map ψ) x y := by
        have e2 := Mum.ordAt_mul h2 (f.map ψ) (C (ι c) * hz.map ψ) 0 (A.map ψ) (B.map ψ) x y
          (fun _ => hxy)
        rw [Mum.ordAt_mul_x h2 _ _ hxy, Mum.ordAt_C ((map_ne_zero ι).2 hc), zero_add] at e2
        rw [hA₁, hB₁, ← e2]
        congr 1 <;> simp [Mum.mulA, Mum.mulB]
      rw [hsplit, Mum.ordAt_eq_count_zeroMSx h2 hz0 hxy, Mum.ordAt_eq_count_zeroMS h2 hcop hNψ hxy]
        at e
      rw [Multiset.count_add]
      exact_mod_cast e.symm
    · have hnot : ∀ M : Multiset (𝕂 × 𝕂), (∀ s ∈ M, s.2 ^ 2 = (f.map ψ).eval s.1) →
          M.count (x, y) = 0 := fun M hM =>
        Multiset.count_eq_zero.2 fun hm => hxy (hM _ hm)
      rw [Multiset.count_add, hnot Z hZ, hnot _ (zeroMSx_on_curve _ _),
        hnot _ (zeroMS_on_curve hcop hNψ)]
  refine ⟨redK hz * redK A, redK hz * redK B, fun ξ η hξη => ?_⟩
  have e1 : Mum.ordAt (redK f) (redK hz * redK A) (redK hz * redK B) ξ η =
      Mum.ordAt (redK f) (redK hz) 0 ξ η + Mum.ordAt (redK f) (redK A) (redK B) ξ η := by
    rw [← Mum.ordAt_mul h2k _ _ _ _ _ ξ η (fun _ => hξη)]
    congr 1 <;> simp [Mum.mulA, Mum.mulB]
  rw [e1, spec_x hp2 hzr hξη, spec_pair' hp2 hf hAB hcop hξη, specCount_eq_count,
    specCount_eq_count, hZeq, specMS_add, Multiset.count_add]
  push_cast; rfl

end Risch.JacK
