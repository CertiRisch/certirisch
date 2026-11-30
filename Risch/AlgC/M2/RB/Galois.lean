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

open Polynomial Module IntermediateField CompPoly Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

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


/-! ### A positive-definite form invariant under `Gal(Ω/ℚ)` -/

section Form

variable (Ω : IntermediateField ℚ Ck) [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]

/-- The coordinate dot product of `Ω`'s standard basis. -/
noncomputable def form0 (x y : Ω) : ℚ :=
  ∑ i, (Module.finBasis ℚ Ω).repr x i * (Module.finBasis ℚ Ω).repr y i

/-- Its average over `Gal(Ω/ℚ)`. -/
noncomputable def formG (x y : Ω) : ℚ := ∑ g : Ω ≃ₐ[ℚ] Ω, form0 Ω (g x) (g y)

lemma form0_add_left (x x' y : Ω) : form0 Ω (x + x') y = form0 Ω x y + form0 Ω x' y := by
  simp only [form0, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

lemma form0_smul_left (q : ℚ) (x y : Ω) : form0 Ω (q • x) y = q * form0 Ω x y := by
  simp only [form0, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma form0_comm (x y : Ω) : form0 Ω x y = form0 Ω y x := by
  simp only [form0, mul_comm]

lemma formG_add_left (x x' y : Ω) : formG Ω (x + x') y = formG Ω x y + formG Ω x' y := by
  simp only [formG, map_add, form0_add_left, Finset.sum_add_distrib]

lemma formG_smul_left (q : ℚ) (x y : Ω) : formG Ω (q • x) y = q * formG Ω x y := by
  simp only [formG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show g (q • x) = q • g x from g.toLinearEquiv.map_smul q x, form0_smul_left]

lemma formG_comm (x y : Ω) : formG Ω x y = formG Ω y x := by
  simp only [formG, form0_comm]

lemma formG_sum_left {ι : Type*} (s : Finset ι) (f : ι → Ω) (y : Ω) :
    formG Ω (∑ i ∈ s, f i) y = ∑ i ∈ s, formG Ω (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formG, form0]
  | insert a s ha ih => rw [Finset.sum_insert ha, formG_add_left, ih, Finset.sum_insert ha]

/-- Invariance under `Gal(Ω/ℚ)`. -/
lemma formG_inv (h : Ω ≃ₐ[ℚ] Ω) (x y : Ω) : formG Ω (h x) (h y) = formG Ω x y := by
  unfold formG
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

lemma formG_self_eq_zero (x : Ω) (h : formG Ω x x = 0) : x = 0 := by
  have hnn : ∀ g : Ω ≃ₐ[ℚ] Ω, 0 ≤ form0 Ω (g x) (g x) := fun g =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hnn g)).1 h 1 (Finset.mem_univ _)
  simp only [AlgEquiv.one_apply, form0] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).1 h1
  have hrepr : (Module.finBasis ℚ Ω).repr x = 0 := by
    ext i; simpa using h2 i (Finset.mem_univ _)
  simpa using congrArg (Module.finBasis ℚ Ω).repr.symm hrepr

end Form


/-! ### The averaging projection and separation -/

section Avg

variable (Ω : IntermediateField ℚ Ck) [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]

/-- `P_ρ`: the average over `Gal(Ω/ℚ(ρ))`. -/
noncomputable def avgP (ρ x : Ω) : Ω :=
  ((Fintype.card (GalAt Ω ρ) : ℚ)⁻¹) • ∑ σ : GalAt Ω ρ, σ x

lemma avgOver_eq_avgP (ρ x : Ω) : avgOver (ρ : Ck) (x : Ck) = ((avgP Ω ρ x : Ω) : Ck) := by
  rw [avgOver_galois, avgP, IntermediateField.coe_smul, IntermediateField.coe_sum, Rat.smul_def]

lemma galAt_fix (ρ : Ω) (σ : GalAt Ω ρ) : σ ρ = ρ := by
  have := σ.commutes ⟨ρ, IntermediateField.subset_adjoin ℚ {ρ} rfl⟩
  exact this

lemma card_galAt_pos (ρ : Ω) : 0 < Fintype.card (GalAt Ω ρ) := Fintype.card_pos

lemma avgP_self (ρ : Ω) : avgP Ω ρ ρ = ρ := by
  rw [avgP, Finset.sum_congr rfl (fun σ _ => galAt_fix Ω ρ σ), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (card_galAt_pos Ω ρ).ne'),
    one_smul]

/-- `P_ρ` is self-adjoint for `formG`. -/
lemma formG_avgP (ρ x y : Ω) : formG Ω (avgP Ω ρ x) y = formG Ω x (avgP Ω ρ y) := by
  rw [avgP, formG_smul_left, formG_sum_left, formG_comm Ω x, avgP, formG_smul_left, formG_sum_left]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply]
  rw [formG_comm Ω _ x, ← formG_inv Ω (σ.restrictScalars ℚ) x (σ⁻¹ y)]
  simp only [AlgEquiv.coe_restrictScalars]
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma formG_zero_left (y : Ω) : formG Ω 0 y = 0 := by
  have := formG_smul_left Ω 0 0 y; simpa using this

/-- **Separation in `Ω`.** -/
lemma sep_omega (S : Set Ω) (v : Ω) (hv : v ∈ Submodule.span ℚ S) (h : ∀ ρ ∈ S, avgP Ω ρ v = 0) : v = 0 := by
  have hρ : ∀ ρ ∈ S, formG Ω v ρ = 0 := fun ρ hρS => by
    rw [← avgP_self Ω ρ, formG_comm, formG_avgP, h ρ hρS, formG_comm, formG_zero_left]
  have hspan : ∀ w ∈ Submodule.span ℚ S, formG Ω v w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hρ x hx
    | zero => rw [formG_comm, formG_zero_left]
    | add x y _ _ hx hy => rw [formG_comm, formG_add_left, formG_comm, hx, formG_comm, hy, add_zero]
    | smul q x _ hx => rw [formG_comm, formG_smul_left, formG_comm, hx, mul_zero]
  exact formG_self_eq_zero Ω v (hspan v hv)

end Avg

/-- **M2-S11 (v1 text; proof by L-7's averaging).** The maps `π_ρ` separate the span `V` of the
roots: let `E` be a `G`-equivariant projection onto `N = ∩ ker π_ρ` (Maschke: average a projection
over `G = Gal(Ω/ℚ)`); `E(ρ) ∈ N` is `H_ρ`-fixed, so `E(ρ) = π_ρ(E(ρ)) = 0`; the roots span `V`. -/
theorem avgOver_separates (Rs : List PQ) (hRs : ∀ R ∈ Rs, CPolynomial.toPoly R ≠ 0) (v : Ck)
    (hv : v ∈ Submodule.span ℚ (⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)))
    (h0 : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, avgOver ρ v = 0) : v = 0 := by
  classical
  set f : ℚ[X] := (Rs.map fun R => CPolynomial.toPoly R).prod
  have hf : f ≠ 0 := List.prod_ne_zero fun h0' => by
    obtain ⟨R, hR, h⟩ := List.mem_map.1 h0'; exact hRs R hR h
  set Ω := omega (Ck := Ck) f
  have hroot : ∀ R ∈ Rs, ∀ ρ ∈ rootsZ Ck R, ρ ∈ Ω := by
    intro R hR ρ hρ
    have hR0 : R ≠ 0 := fun h => hRs R hR (by rw [h, CPolynomial.toPoly_zero])
    refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Polynomial.mem_rootSet_of_ne hf, aeval_def, eval₂_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.2 ⟨tp R, List.mem_map.2 ⟨R, hR, rfl⟩, (mem_rootsZ hR0 ρ).1 hρ⟩
  set S : Set Ω := {x | (x : Ck) ∈ ⋃ R ∈ Rs, (rootsZ Ck R : Set Ck)}
  have himg : (Ω.val : Ω → Ck) '' S = ⋃ R ∈ Rs, (rootsZ Ck R : Set Ck) := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      simp only [Set.mem_iUnion, Finset.mem_coe] at hw
      obtain ⟨R, hR, hwR⟩ := hw
      exact ⟨⟨w, hroot R hR w hwR⟩, by simpa [S] using ⟨R, hR, hwR⟩, rfl⟩
  rw [← himg] at hv
  have hv2 : v ∈ (Submodule.span ℚ S).map Ω.val.toLinearMap := by rw [Submodule.map_span]; exact hv
  obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.1 hv2
  have hz : v' = 0 := by
    refine sep_omega Ω S v' hv' fun ρ hρ => ?_
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe] at hρ
    obtain ⟨R, hR, hρR⟩ := hρ
    have := h0 R hR _ hρR
    rw [show (Ω.val.toLinearMap v' : Ck) = (v' : Ck) from rfl, avgOver_eq_avgP] at this
    exact Subtype.ext (by simpa using this)
  rw [hz, map_zero]

end Risch.AlgC.M2
