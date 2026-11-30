import Risch.AlgC.M2.RB.PsiSound
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# ADR 0058 part B, stage B2: `π_ρ` as an average over a Galois group

For a splitting field `Ω ⊆ Ck` of `f ∈ ℚ[X]` (`omega f`: finite, Galois over ℚ) and `ρ, x ∈ Ω`,
`π_ρ(x)` is the average of `h x` over the stabilizer `H` of `ρ` in `Gal(Ω/ℚ)` (`avgOver_galois`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField

/-- The average of `x`'s conjugates over `F` is `Tr_{E/F}(x)/[E : F]`. -/
theorem avg_eq_trace_top {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    [FiniteDimensional F E] (x : E) :
    algebraMap F E (-(minpoly F x).nextCoeff) / ((minpoly F x).natDegree : E) =
      algebraMap F E (Algebra.trace F E x) / (finrank F E : E) := by
  have hint : IsIntegral F x := .of_finite F x
  have htr := trace_eq_finrank_mul_minpoly_nextCoeff (K := F) (L := E) x
  have hfr : finrank F E = finrank F F⟮x⟯ * finrank F⟮x⟯ E := (finrank_mul_finrank F F⟮x⟯ E).symm
  rw [adjoin.finrank hint] at hfr
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 : (finrank F⟮x⟯ E : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h2 : ((minpoly F x).natDegree : E) ≠ 0 := Nat.cast_ne_zero.2 (minpoly.natDegree_pos hint).ne'
  rw [htr, hfr, map_mul, map_natCast, Nat.cast_mul]
  field_simp

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- The splitting field of `f` inside `Ck`. -/
noncomputable def omega (f : ℚ[X]) : IntermediateField ℚ Ck := IntermediateField.adjoin ℚ (f.rootSet Ck)

instance omega_isSplittingField (f : ℚ[X]) : IsSplittingField ℚ (omega (Ck := Ck) f) f :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance omega_finite (f : ℚ[X]) : FiniteDimensional ℚ (omega (Ck := Ck) f) :=
  IsSplittingField.finiteDimensional _ f

instance omega_isGalois (f : ℚ[X]) : IsGalois ℚ (omega (Ck := Ck) f) :=
  isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField f⟩


section Fix

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

/-- The automorphisms fixing `ℚ(ρ)` are those fixing `ρ`. -/
lemma mem_fixingSubgroup_adjoin (ρ : Ω) (g : Ω ≃ₐ[ℚ] Ω) :
    g ∈ (IntermediateField.adjoin ℚ {ρ}).fixingSubgroup ↔ g ρ = ρ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h; exact h ρ (IntermediateField.subset_adjoin ℚ {ρ} rfl)
  · intro h y hy
    have hinv : g⁻¹ ρ = ρ := by rw [AlgEquiv.aut_inv]; exact (AlgEquiv.symm_apply_eq g).2 h.symm
    have hpow : ∀ k : ℤ, (g ^ k) ρ = ρ := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
    have hle : IntermediateField.adjoin ℚ {ρ} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
      exact hpow k
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) g (Subgroup.mem_zpowers g)

end Fix


section FactA

variable (Ω : IntermediateField ℚ Ck) [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]

/-- `ℚ(ρ)` inside `Ω`, seen inside `Ck`. -/
lemma adjoin_map_val (ρ : Ω) :
    (IntermediateField.adjoin ℚ {ρ}).map Ω.val = IntermediateField.adjoin ℚ {(ρ : Ck)} := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl

lemma adjoin_val_mem (ρ : Ω) (a : IntermediateField.adjoin ℚ {ρ}) :
    ((a : Ω) : Ck) ∈ IntermediateField.adjoin ℚ {(ρ : Ck)} := by
  rw [← adjoin_map_val Ω ρ]; exact (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩

/-- `ℚ(ρ)_Ω → ℚ(ρ)_Ck`. -/
noncomputable def adjHom (ρ : Ω) :
    IntermediateField.adjoin ℚ {ρ} →+* IntermediateField.adjoin ℚ {(ρ : Ck)} :=
  ((Ω.val : Ω →+* Ck).comp (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ω)).codRestrict
    (IntermediateField.adjoin ℚ {(ρ : Ck)}) (adjoin_val_mem Ω ρ)

/-- The isomorphism `ℚ(ρ)_Ω ≃ ℚ(ρ)_Ck`. -/
noncomputable def adjEquiv (ρ : Ω) :
    IntermediateField.adjoin ℚ {ρ} ≃+* IntermediateField.adjoin ℚ {(ρ : Ck)} :=
  RingEquiv.ofBijective (adjHom Ω ρ) ⟨(adjHom Ω ρ).injective, by
    rintro ⟨w, hw⟩
    rw [← adjoin_map_val Ω ρ] at hw
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 hw
    exact ⟨⟨a, ha⟩, rfl⟩⟩

lemma adjEquiv_coe (ρ : Ω) (a : IntermediateField.adjoin ℚ {ρ}) :
    ((adjEquiv Ω ρ a : IntermediateField.adjoin ℚ {(ρ : Ck)}) : Ck) = ((a : Ω) : Ck) := rfl

/-- `Gal(Ω/ℚ(ρ))`. -/
abbrev GalAt (ρ : Ω) := Ω ≃ₐ[IntermediateField.adjoin ℚ {ρ}] Ω

/-- **Fact A.** `π_ρ(x)` is the average of `x`'s images under `Gal(Ω/ℚ(ρ))`. -/
theorem avgOver_galois (ρ x : Ω) :
    avgOver (ρ : Ck) (x : Ck) =
      (((Fintype.card (GalAt Ω ρ) : ℚ)⁻¹ : ℚ) : Ck) * ∑ σ : GalAt Ω ρ, ((σ x : Ω) : Ck) := by
  set K := IntermediateField.adjoin ℚ {ρ}
  have : IsGalois K Ω := IsGalois.tower_top_of_isGalois ℚ K Ω
  have : FiniteDimensional K Ω := FiniteDimensional.right ℚ K Ω
  have h1 := avg_eq_trace_top (F := K) (E := Ω) x
  rw [trace_eq_sum_automorphisms, ← IsGalois.card_aut_eq_finrank] at h1
  -- the minimal polynomial over `ℚ(ρ)_Ck`
  set e := adjEquiv Ω ρ
  have hint : IsIntegral K x := .of_finite K x
  have hmin : minpoly (IntermediateField.adjoin ℚ {(ρ : Ck)}) (x : Ck) = (minpoly K x).map e.toRingHom := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hint).map _)).symm
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).2 (minpoly.irreducible hint)
      simpa using this
    · have hc : (algebraMap (IntermediateField.adjoin ℚ {(ρ : Ck)}) Ck).comp e.toRingHom =
          (Ω.val : Ω →+* Ck).comp (algebraMap K Ω) := RingHom.ext fun a => rfl
      rw [aeval_def, eval₂_map, hc]
      show eval₂ _ ((Ω.val : Ω →+* Ck) x) _ = 0
      rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  rw [avgOver, hmin, natDegree_map, nextCoeff_map (f := e.toRingHom) e.injective]
  have hcoe : ((e.toRingHom (minpoly K x).nextCoeff : IntermediateField.adjoin ℚ {(ρ : Ck)}) : Ck) =
      (Ω.val : Ω →+* Ck) (algebraMap K Ω (minpoly K x).nextCoeff) := rfl
  rw [hcoe]
  rw [show -((Ω.val : Ω →+* Ck) ((algebraMap K Ω) (minpoly K x).nextCoeff)) /
      ((minpoly K x).natDegree : Ck) = (Ω.val : Ω →+* Ck) ((algebraMap K Ω) (-(minpoly K x).nextCoeff) /
        ((minpoly K x).natDegree : Ω)) by rw [map_div₀, map_natCast, map_neg, map_neg], h1, map_div₀, map_sum,
    map_natCast, Nat.card_eq_fintype_card, div_eq_inv_mul]
  push_cast
  rfl

end FactA

end Risch.AlgC.M2
