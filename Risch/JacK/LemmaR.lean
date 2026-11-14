import Risch.JacK.RankSurj
import Risch.JacK.Triangular

/-!
# ADR 0027 K5 (Step 7): Lemma R over `ℤ_p`

Column functionals in standard form (`colF`: `h ↦ coeff n (h(c + wU)·u)` at finite discs;
`colInf`: through `reflect (g − 1) h` at `∞`), compatible with reduction mod `p`. With T5
(`lemmaR_surj` over `F_p`), the lift (`hsurj_of_red`) and `hrank_of_surj`: `hrank_std`, T6's rank
hypothesis for distinct centres mod `p`, unit constant terms and `Σ mᵢ + t ≤ g`.
-/

open Polynomial

namespace Risch.JacK

variable {R : Type*} [CommRing R]

/-- A column functional in standard form: `h ↦ coeff n (h(c + w U)·u)`. -/
noncomputable def colF (c : R) (U u : PowerSeries R) (n : ℕ) : R[X] →ₗ[R] R where
  toFun h := PowerSeries.coeff n (aeval (PowerSeries.X * U) (h.comp (X + C c)) * u)
  map_add' h h' := by simp [add_comp, add_mul]
  map_smul' a h := by
    simp only [smul_comp, map_smul, smul_mul_assoc, RingHom.id_apply]

/-- The column functional at `∞`: `h ↦ coeff n ((reflect N h)(w U)·u)`. -/
noncomputable def colInf (N : ℕ) (U u : PowerSeries R) (n : ℕ) : R[X] →ₗ[R] R where
  toFun h := PowerSeries.coeff n (aeval (PowerSeries.X * U) (h.reflect N) * u)
  map_add' h h' := by simp [reflect_add, add_mul]
  map_smul' a h := by
    rw [← C_mul', reflect_C_mul, C_mul', map_smul, smul_mul_assoc, PowerSeries.coeff_smul]; rfl

lemma map_aeval_X_mul {S : Type*} [CommRing S] (f : R →+* S) (U : PowerSeries R) (q : R[X]) :
    PowerSeries.map f (aeval (PowerSeries.X * U) q) =
      aeval (PowerSeries.X * PowerSeries.map f U) (q.map f) := by
  induction q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, map_mul, map_pow, map_mul,
      PowerSeries.map_X]
    congr 1
    show PowerSeries.map f (PowerSeries.C a) = PowerSeries.C (f a)
    rw [PowerSeries.map_C]

lemma colF_map {S : Type*} [CommRing S] (f : R →+* S) (c : R) (U u : PowerSeries R) (n : ℕ)
    (h : R[X]) :
    f (colF c U u n h) = colF (f c) (PowerSeries.map f U) (PowerSeries.map f u) n (h.map f) := by
  simp only [colF, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← PowerSeries.coeff_map, map_mul, map_aeval_X_mul, map_comp, Polynomial.map_add, map_X,
    map_C]

lemma colInf_map {S : Type*} [CommRing S] (f : R →+* S) (N : ℕ) (U u : PowerSeries R) (n : ℕ)
    (h : R[X]) :
    f (colInf N U u n h) = colInf N (PowerSeries.map f U) (PowerSeries.map f u) n (h.map f) := by
  simp only [colInf, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← PowerSeries.coeff_map, map_mul, map_aeval_X_mul, reflect_map]

end Risch.JacK

namespace Risch.JacK

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- The columns: `m i` at each finite disc, `t` at `∞`. -/
noncomputable def stdCol {r : ℕ} (g : ℕ) (c : Fin r → ℤ_[p]) (m : Fin r → ℕ)
    (U u : Fin r → PowerSeries ℤ_[p]) {t : ℕ} (Uinf uinf : PowerSeries ℤ_[p]) :
    ((Σ i : Fin r, Fin (m i)) ⊕ Fin t) → ℤ_[p][X] →ₗ[ℤ_[p]] ℤ_[p]
  | Sum.inl ⟨i, l⟩ => colF (c i) (U i) (u i) l
  | Sum.inr l => colInf (g - 1) Uinf uinf l

/-- **Lemma R over `ℤ_p`, in T6's form.** Distinct centres mod `p`, unit constant terms, `Σ m i + t ≤ g`,
`g ≥ 1`: every integral `x` with a unit entry has a row `j` with `‖Σ_col κ c x‖ = 1`. -/
theorem hrank_std {r g t : ℕ} (hg : 1 ≤ g) (c : Fin r → ℤ_[p])
    (hc : Function.Injective fun i => red (c i)) (m : Fin r → ℕ) (hsum : ∑ i, m i + t ≤ g)
    (U u : Fin r → PowerSeries ℤ_[p])
    (hU : ∀ i, IsUnit (PowerSeries.constantCoeff (U i))) (hu : ∀ i, IsUnit (PowerSeries.constantCoeff (u i)))
    (Uinf uinf : PowerSeries ℤ_[p]) (hUinf : IsUnit (PowerSeries.constantCoeff Uinf))
    (huinf : IsUnit (PowerSeries.constantCoeff uinf))
    (κ : ((Σ i : Fin r, Fin (m i)) ⊕ Fin t) → ℚ_[p]) (hκ : ∀ col, ‖κ col‖ = 1) :
    ∀ x : ((Σ i : Fin r, Fin (m i)) ⊕ Fin t) → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j : Fin g, ‖∑ col, κ col *
        ((stdCol (t := t) g c m U u Uinf uinf col (X ^ (j : ℕ)) : ℤ_[p]) : ℚ_[p]) * x col‖ = 1 := by
  classical
  have hne : ∀ z : ℤ_[p], IsUnit z → red z ≠ 0 := fun z hz h0 => by
    have := hz.map red; rw [h0] at this; exact not_isUnit_zero this
  have hcc : ∀ {S : PowerSeries ℤ_[p]}, IsUnit (PowerSeries.constantCoeff S) →
      PowerSeries.constantCoeff (PowerSeries.map red S) ≠ 0 := fun hS => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hne _ hS
  refine hrank_of_surj κ hκ _ (fun col j => by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _)
    (hsurj_of_red (stdCol g c m U u Uinf uinf)
      (fun col hb => match col with
        | Sum.inl ⟨i, l⟩ => colF (red (c i)) (PowerSeries.map red (U i)) (PowerSeries.map red (u i)) l hb
        | Sum.inr l => colInf (g - 1) (PowerSeries.map red Uinf) (PowerSeries.map red uinf) l hb)
      (fun col h => by
        rcases col with ⟨i, l⟩ | l
        · exact colF_map red _ _ _ _ h
        · exact colInf_map red _ _ _ _ h)
      (fun v => ?_))
  obtain ⟨hb, hdeg, hfin, hinf⟩ := lemmaR_surj hg (fun i => red (c i)) hc m hsum
    (fun i => PowerSeries.map red (U i)) (fun i => PowerSeries.map red (u i))
    (fun i => hcc (hU i)) (fun i => hcc (hu i)) (PowerSeries.map red Uinf) (PowerSeries.map red uinf)
    (hcc hUinf) (hcc huinf) (fun i l => v (Sum.inl ⟨i, l⟩)) (fun l => v (Sum.inr l))
  refine ⟨hb, hdeg, fun col => ?_⟩
  rcases col with ⟨i, l⟩ | l
  · exact hfin i l
  · exact hinf l

/-- **Re-indexing T6's rank hypothesis.** -/
theorem hrank_transfer {C C' : Type*} [Fintype C] [Fintype C'] {g : ℕ} (e : C ≃ C')
    (a : C → Fin g → ℚ_[p]) (a' : C' → Fin g → ℚ_[p]) (hae : ∀ col j, a col j = a' (e col) j)
    (h' : ∀ x : C' → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, a' col j * x col‖ = 1) :
    ∀ x : C → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, a col j * x col‖ = 1 := by
  intro x hx ⟨col₀, h0⟩
  obtain ⟨j, hj⟩ := h' (x ∘ e.symm) (fun col => hx _) ⟨e col₀, by simpa using h0⟩
  refine ⟨j, ?_⟩
  rw [← hj, ← Equiv.sum_comp e]
  simp [hae]

end Risch.JacK
