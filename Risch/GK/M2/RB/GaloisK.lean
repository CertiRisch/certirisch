import Risch.GK.M2.RB.AvgK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): `π_ρ` as an average over `Gal(Ω/K(ρ))`

Port of `Risch/AlgC/M2/RB/Galois.lean` relative to `K` (decision 6): for a splitting field `Ω ⊆ Ck` over `K` of
`f ∈ K[X]` (`omegaK f`: finite and Galois over `K`) and `ρ, x ∈ Ω`, `π_ρ(x)` (relative to `K`) is the average of
`σ x` over `Gal(Ω/K(ρ))` (`avgOverK_galois`). The positive-definite form stays ℚ-valued (`K` need not be ordered):
the coordinate dot product of a ℚ-basis of `Ω` (`Ω` finite over ℚ when `K` is), averaged over `Gal(Ω/K)`
(`formG`); `P_ρ` is self-adjoint for it.

**Separation over `K`-spans** (`sep_omegaK`): `P_ρ v = 0` for every `ρ ∈ S` and `v` in the `K`-span of `S` give
`v = 0`. ℚ's induction on the span does not carry over (`formG` is only ℚ-bilinear); instead every `K`-multiple of
`s ∈ S` is fixed by `s`'s stabilizer, so `formG v (k·s) = formG (P_s v) (k·s) = 0`, and the `K`-span of `S` lies in
the ℚ-span of those elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial Module IntermediateField

variable {K : Type} [Field K] [CharZero K] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

/-- The splitting field over `K` of `f` inside `Ck`. -/
noncomputable def omegaK (f : K[X]) : IntermediateField K Ck := IntermediateField.adjoin K (f.rootSet Ck)

instance omegaK_isSplittingField (f : K[X]) : IsSplittingField K (omegaK (Ck := Ck) f) f :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance omegaK_finite (f : K[X]) : FiniteDimensional K (omegaK (Ck := Ck) f) :=
  IsSplittingField.finiteDimensional _ f

instance omegaK_isGalois (f : K[X]) : IsGalois K (omegaK (Ck := Ck) f) :=
  isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField f⟩

/-- `Ω` is finite over ℚ when `K` is. -/
lemma omegaK_finite_rat [FiniteDimensional ℚ K] (f : K[X]) : FiniteDimensional ℚ (omegaK (Ck := Ck) f) :=
  Module.Finite.trans K _

section Fix

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The automorphisms fixing `K(ρ)` are those fixing `ρ`. -/
lemma mem_fixingSubgroup_adjoinK (ρ : Ω) (g : Ω ≃ₐ[K] Ω) :
    g ∈ (IntermediateField.adjoin K {ρ}).fixingSubgroup ↔ g ρ = ρ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h; exact h ρ (IntermediateField.subset_adjoin K {ρ} rfl)
  · intro h y hy
    have hinv : g⁻¹ ρ = ρ := by rw [AlgEquiv.aut_inv]; exact (AlgEquiv.symm_apply_eq g).2 h.symm
    have hpow : ∀ k : ℤ, (g ^ k) ρ = ρ := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
    have hle : IntermediateField.adjoin K {ρ} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
      exact hpow k
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) g (Subgroup.mem_zpowers g)

end Fix

section FactA

variable (Ω : IntermediateField K Ck) [FiniteDimensional K Ω] [IsGalois K Ω]

lemma adjoin_map_valK (ρ : Ω) :
    (IntermediateField.adjoin K {ρ}).map Ω.val = IntermediateField.adjoin K {(ρ : Ck)} := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl

lemma adjoin_val_memK (ρ : Ω) (a : IntermediateField.adjoin K {ρ}) :
    ((a : Ω) : Ck) ∈ IntermediateField.adjoin K {(ρ : Ck)} := by
  rw [← adjoin_map_valK Ω ρ]; exact (IntermediateField.mem_map _).2 ⟨a, a.2, rfl⟩

/-- `K(ρ)_Ω → K(ρ)_Ck`. -/
noncomputable def adjHomK (ρ : Ω) :
    IntermediateField.adjoin K {ρ} →+* IntermediateField.adjoin K {(ρ : Ck)} :=
  ((Ω.val : Ω →+* Ck).comp (algebraMap (IntermediateField.adjoin K {ρ}) Ω)).codRestrict
    (IntermediateField.adjoin K {(ρ : Ck)}) (adjoin_val_memK Ω ρ)

/-- The isomorphism `K(ρ)_Ω ≃ K(ρ)_Ck`. -/
noncomputable def adjEquivK (ρ : Ω) :
    IntermediateField.adjoin K {ρ} ≃+* IntermediateField.adjoin K {(ρ : Ck)} :=
  RingEquiv.ofBijective (adjHomK Ω ρ) ⟨(adjHomK Ω ρ).injective, by
    rintro ⟨w, hw⟩
    rw [← adjoin_map_valK Ω ρ] at hw
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 hw
    exact ⟨⟨a, ha⟩, rfl⟩⟩

/-- `Gal(Ω/K(ρ))`. -/
abbrev GalAtK (ρ : Ω) := Ω ≃ₐ[IntermediateField.adjoin K {ρ}] Ω

/-- **Fact A over `K`.** `π_ρ(x)` (relative to `K`) is the average of `x`'s images under `Gal(Ω/K(ρ))`. -/
theorem avgOverK_galois (ρ x : Ω) :
    avgOverF K (ρ : Ck) (x : Ck) =
      (((Fintype.card (GalAtK Ω ρ) : ℚ)⁻¹ : ℚ) : Ck) * ∑ σ : GalAtK Ω ρ, ((σ x : Ω) : Ck) := by
  set E := IntermediateField.adjoin K {ρ}
  have : IsGalois E Ω := IsGalois.tower_top_of_isGalois K E Ω
  have : FiniteDimensional E Ω := FiniteDimensional.right K E Ω
  have h1 := Risch.AlgC.M2.avg_eq_trace_top (F := E) (E := Ω) x
  rw [trace_eq_sum_automorphisms, ← IsGalois.card_aut_eq_finrank] at h1
  set e := adjEquivK Ω ρ
  have hint : IsIntegral E x := .of_finite E x
  have hmin : minpoly (IntermediateField.adjoin K {(ρ : Ck)}) (x : Ck) = (minpoly E x).map e.toRingHom := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hint).map _)).symm
    · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).2 (minpoly.irreducible hint)
      simpa using this
    · have hc : (algebraMap (IntermediateField.adjoin K {(ρ : Ck)}) Ck).comp e.toRingHom =
          (Ω.val : Ω →+* Ck).comp (algebraMap E Ω) := RingHom.ext fun a => rfl
      rw [aeval_def, eval₂_map, hc]
      show eval₂ _ ((Ω.val : Ω →+* Ck) x) _ = 0
      rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  rw [avgOverF, hmin, natDegree_map, nextCoeff_map (f := e.toRingHom) e.injective]
  have hcoe : ((e.toRingHom (minpoly E x).nextCoeff : IntermediateField.adjoin K {(ρ : Ck)}) : Ck) =
      (Ω.val : Ω →+* Ck) (algebraMap E Ω (minpoly E x).nextCoeff) := rfl
  rw [hcoe]
  rw [show -((Ω.val : Ω →+* Ck) ((algebraMap E Ω) (minpoly E x).nextCoeff)) /
      ((minpoly E x).natDegree : Ck) = (Ω.val : Ω →+* Ck) ((algebraMap E Ω) (-(minpoly E x).nextCoeff) /
        ((minpoly E x).natDegree : Ω)) by rw [map_div₀, map_natCast, map_neg, map_neg], h1, map_div₀, map_sum,
    map_natCast, Nat.card_eq_fintype_card, div_eq_inv_mul]
  push_cast
  rfl

end FactA

/-! ### A ℚ-valued positive-definite form invariant under `Gal(Ω/K)` -/

section Form

variable (Ω : IntermediateField K Ck) [FiniteDimensional K Ω] [IsGalois K Ω] [FiniteDimensional ℚ Ω]

/-- The coordinate dot product of a ℚ-basis of `Ω`. -/
noncomputable def form0K (x y : Ω) : ℚ :=
  ∑ i, (Module.finBasis ℚ Ω).repr x i * (Module.finBasis ℚ Ω).repr y i

/-- Its average over `Gal(Ω/K)`. -/
noncomputable def formGK (x y : Ω) : ℚ := ∑ g : Ω ≃ₐ[K] Ω, form0K Ω (g x) (g y)

lemma form0K_add_left (x x' y : Ω) : form0K Ω (x + x') y = form0K Ω x y + form0K Ω x' y := by
  simp only [form0K, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

lemma form0K_smul_left (q : ℚ) (x y : Ω) : form0K Ω (q • x) y = q * form0K Ω x y := by
  simp only [form0K, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma form0K_comm (x y : Ω) : form0K Ω x y = form0K Ω y x := by
  simp only [form0K, mul_comm]

lemma formGK_add_left (x x' y : Ω) : formGK Ω (x + x') y = formGK Ω x y + formGK Ω x' y := by
  simp only [formGK, map_add, form0K_add_left, Finset.sum_add_distrib]

lemma formGK_smul_left (q : ℚ) (x y : Ω) : formGK Ω (q • x) y = q * formGK Ω x y := by
  simp only [formGK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_rat_smul g q x, form0K_smul_left]

lemma formGK_comm (x y : Ω) : formGK Ω x y = formGK Ω y x := by
  simp only [formGK, form0K_comm]

lemma formGK_sum_left {ι : Type*} (s : Finset ι) (f : ι → Ω) (y : Ω) :
    formGK Ω (∑ i ∈ s, f i) y = ∑ i ∈ s, formGK Ω (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formGK, form0K]
  | insert a s ha ih => rw [Finset.sum_insert ha, formGK_add_left, ih, Finset.sum_insert ha]

/-- Invariance under `Gal(Ω/K)`. -/
lemma formGK_inv (h : Ω ≃ₐ[K] Ω) (x y : Ω) : formGK Ω (h x) (h y) = formGK Ω x y := by
  unfold formGK
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

lemma formGK_self_nonneg (x : Ω) : 0 ≤ formGK Ω x x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma formGK_self_eq_zero (x : Ω) (h : formGK Ω x x = 0) : x = 0 := by
  have hnn : ∀ g : Ω ≃ₐ[K] Ω, 0 ≤ form0K Ω (g x) (g x) := fun g =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hnn g)).1 h 1 (Finset.mem_univ _)
  simp only [AlgEquiv.one_apply, form0K] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).1 h1
  have hrepr : (Module.finBasis ℚ Ω).repr x = 0 := by
    ext i; simpa using h2 i (Finset.mem_univ _)
  simpa using congrArg (Module.finBasis ℚ Ω).repr.symm hrepr

lemma formGK_zero_left (y : Ω) : formGK Ω 0 y = 0 := by
  have := formGK_smul_left Ω 0 0 y; simpa using this

end Form

/-! ### The averaging projection and separation -/

section Avg

variable (Ω : IntermediateField K Ck) [FiniteDimensional K Ω] [IsGalois K Ω]

/-- `P_ρ`: the average over `Gal(Ω/K(ρ))`. -/
noncomputable def avgPK (ρ x : Ω) : Ω :=
  ((Fintype.card (GalAtK Ω ρ) : ℚ)⁻¹) • ∑ σ : GalAtK Ω ρ, σ x

lemma avgOverK_eq_avgPK (ρ x : Ω) : avgOverF K (ρ : Ck) (x : Ck) = ((avgPK Ω ρ x : Ω) : Ck) := by
  rw [avgOverK_galois, avgPK, IntermediateField.coe_smul, IntermediateField.coe_sum, Rat.smul_def]

lemma galAtK_fix (ρ : Ω) (σ : GalAtK Ω ρ) : σ ρ = ρ :=
  σ.commutes ⟨ρ, IntermediateField.subset_adjoin K {ρ} rfl⟩

lemma card_galAtK_pos (ρ : Ω) : 0 < Fintype.card (GalAtK Ω ρ) := Fintype.card_pos

/-- `P_ρ` fixes `K(ρ)`: every element fixed by `Gal(Ω/K(ρ))`. -/
lemma avgPK_of_fixed (ρ y : Ω) (hy : ∀ σ : GalAtK Ω ρ, σ y = y) : avgPK Ω ρ y = y := by
  rw [avgPK, Finset.sum_congr rfl (fun σ _ => hy σ), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (card_galAtK_pos Ω ρ).ne'),
    one_smul]

lemma avgPK_self (ρ : Ω) : avgPK Ω ρ ρ = ρ := avgPK_of_fixed Ω ρ ρ (galAtK_fix Ω ρ)

/-- `P_ρ` fixes `K`-multiples of `ρ`. -/
lemma avgPK_smul_self (ρ : Ω) (k : K) : avgPK Ω ρ (k • ρ) = k • ρ :=
  avgPK_of_fixed Ω ρ _ fun σ => by
    rw [show σ (k • ρ) = k • σ ρ from by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      exact σ.commutes (algebraMap K (IntermediateField.adjoin K {ρ}) k), galAtK_fix Ω ρ σ]

variable [FiniteDimensional ℚ Ω]

/-- `P_ρ` is self-adjoint for `formGK`. -/
lemma formGK_avgPK (ρ x y : Ω) : formGK Ω (avgPK Ω ρ x) y = formGK Ω x (avgPK Ω ρ y) := by
  rw [avgPK, formGK_smul_left, formGK_sum_left, formGK_comm Ω x, avgPK, formGK_smul_left, formGK_sum_left]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply]
  rw [formGK_comm Ω _ x, ← formGK_inv Ω (σ.restrictScalars K) x (σ⁻¹ y)]
  simp only [AlgEquiv.coe_restrictScalars]
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- **Separation over `K`-spans.** -/
lemma sep_omegaK (S : Set Ω) (v : Ω) (hv : v ∈ Submodule.span K S) (h : ∀ ρ ∈ S, avgPK Ω ρ v = 0) : v = 0 := by
  -- the elements fixed by the stabilizer of some `s ∈ S`
  set T : Set Ω := {y | ∃ s ∈ S, ∀ σ : GalAtK Ω s, σ y = y}
  have hT : ∀ y ∈ T, formGK Ω v y = 0 := by
    rintro y ⟨s, hs, hy⟩
    rw [← avgPK_of_fixed Ω s y hy, formGK_comm, formGK_avgPK, h s hs, formGK_comm, formGK_zero_left]
  have hspanT : ∀ w ∈ Submodule.span ℚ T, formGK Ω v w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hT x hx
    | zero => rw [formGK_comm, formGK_zero_left]
    | add x y _ _ hx hy => rw [formGK_comm, formGK_add_left, formGK_comm, hx, formGK_comm, hy, add_zero]
    | smul q x _ hx => rw [formGK_comm, formGK_smul_left, formGK_comm, hx, mul_zero]
  -- `K`-multiples of `T` stay in `T`
  have hTsmul : ∀ (c : K), ∀ y ∈ T, c • y ∈ T := by
    rintro c y ⟨s, hs, hy⟩
    refine ⟨s, hs, fun σ => ?_⟩
    rw [Algebra.smul_def, map_mul, hy σ]
    congr 1
    exact σ.commutes (algebraMap K (IntermediateField.adjoin K {s}) c)
  have hsmulspan : ∀ (c : K), ∀ y ∈ Submodule.span ℚ T, c • y ∈ Submodule.span ℚ T := by
    intro c y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hTsmul c x hx)
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx =>
      rw [smul_comm c q x]
      exact Submodule.smul_mem _ q hx
  have hsub : ∀ w ∈ Submodule.span K S, w ∈ Submodule.span ℚ T := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, galAtK_fix Ω x⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact hsmulspan c x hx
  exact formGK_self_eq_zero Ω v (hspanT v (hsub v hv))

end Avg

end Risch.GK.M2
