import Risch.AlgC.M2.RB.Galois

/-!
# ADR 0058 part B, stage B2: M2-S12's existence (the reconstruction maps exist)

The averaging projections `P_ρ` (`avgP`) inside the splitting field `Ω`, as averages over the stabilizer
`H_ρ ⊆ Gal(Ω/ℚ)` (`avgP_eq_stab`): ℚ-linear, idempotent, `g P_ρ g⁻¹ = P_{gρ}`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField CompPoly Risch.GC Risch.GCInt

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (Ω : IntermediateField ℚ Ck) [FiniteDimensional ℚ Ω] [IsGalois ℚ Ω]

/-- The stabilizer of `ρ` in `Gal(Ω/ℚ)`, as a finset. -/
noncomputable def stab (ρ : Ω) : Finset (Ω ≃ₐ[ℚ] Ω) := by
  classical exact Finset.univ.filter fun h => h ρ = ρ

lemma mem_stab (ρ : Ω) (h : Ω ≃ₐ[ℚ] Ω) : h ∈ stab Ω ρ ↔ h ρ = ρ := by
  classical simp [stab]

/-- `Gal(Ω/ℚ(ρ))` is the stabilizer. -/
noncomputable def galAtEquiv (ρ : Ω) : GalAt Ω ρ ≃ stab Ω ρ :=
  ((IntermediateField.adjoin ℚ {ρ}).fixingSubgroupEquiv.toEquiv.symm).trans
    { toFun := fun h => ⟨h.1, (mem_stab Ω ρ h.1).2 ((mem_fixingSubgroup_adjoin ρ h.1).1 h.2)⟩
      invFun := fun h => ⟨h.1, (mem_fixingSubgroup_adjoin ρ h.1).2 ((mem_stab Ω ρ h.1).1 h.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma galAtEquiv_apply (ρ : Ω) (σ : GalAt Ω ρ) (x : Ω) : ((galAtEquiv Ω ρ σ : stab Ω ρ) : Ω ≃ₐ[ℚ] Ω) x = σ x := by
  simp [galAtEquiv, IntermediateField.fixingSubgroupEquiv]

/-- `P_ρ` as the average over the stabilizer. -/
lemma avgP_eq_stab (ρ x : Ω) :
    avgP Ω ρ x = ((stab Ω ρ).card : ℚ)⁻¹ • ∑ h ∈ stab Ω ρ, h x := by
  rw [avgP]
  have hc : Fintype.card (GalAt Ω ρ) = (stab Ω ρ).card := by
    rw [Fintype.card_congr (galAtEquiv Ω ρ), Fintype.card_coe]
  rw [hc]
  congr 1
  rw [← Finset.sum_coe_sort (stab Ω ρ)]
  exact Fintype.sum_equiv (galAtEquiv Ω ρ) _ _ fun σ => (galAtEquiv_apply Ω ρ σ x).symm


lemma avgP_add (ρ x y : Ω) : avgP Ω ρ (x + y) = avgP Ω ρ x + avgP Ω ρ y := by
  simp only [avgP_eq_stab, map_add, Finset.sum_add_distrib, smul_add]

lemma avgP_smul (ρ : Ω) (q : ℚ) (x : Ω) : avgP Ω ρ (q • x) = q • avgP Ω ρ x := by
  simp only [avgP_eq_stab]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ => h.toLinearEquiv.map_smul q x

/-- A stabilizer element fixes `P_ρ x`. -/
lemma stab_avgP (ρ : Ω) (g : Ω ≃ₐ[ℚ] Ω) (hg : g ∈ stab Ω ρ) (x : Ω) : g (avgP Ω ρ x) = avgP Ω ρ x := by
  rw [avgP_eq_stab, show g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from g.toLinearEquiv.map_smul _ _, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun h => g * h) (fun h => g⁻¹ * h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [mem_stab] at hh ⊢
    rw [AlgEquiv.mul_apply, hh, (mem_stab Ω ρ g).1 hg]
  · intro h hh
    rw [mem_stab] at hh ⊢
    rw [AlgEquiv.mul_apply, hh, ← (mem_stab Ω ρ g).1 hg, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply, (mem_stab Ω ρ g).1 hg]
  · intro h _; simp
  · intro h _; simp
  · intro h _; rfl

lemma avgP_idem (ρ x : Ω) : avgP Ω ρ (avgP Ω ρ x) = avgP Ω ρ x := by
  rw [avgP_eq_stab Ω ρ (avgP Ω ρ x), Finset.sum_congr rfl (fun h hh => stab_avgP Ω ρ h hh x),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]
  have : 0 < (stab Ω ρ).card := Finset.card_pos.2 ⟨1, (mem_stab Ω ρ 1).2 rfl⟩
  exact_mod_cast this.ne'

/-- **Conjugation.** `g P_ρ = P_{gρ} g`. -/
lemma avgP_conj (g : Ω ≃ₐ[ℚ] Ω) (ρ x : Ω) : g (avgP Ω ρ x) = avgP Ω (g ρ) (g x) := by
  have hbij : ∀ h, h ∈ stab Ω ρ ↔ g * h * g⁻¹ ∈ stab Ω (g ρ) := fun h => by
    rw [mem_stab, mem_stab, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g⁻¹,
      inv_mul_cancel, AlgEquiv.one_apply]
    constructor
    · intro hh; rw [hh]
    · intro hh; simpa using congrArg g.symm hh
  have hcard : (stab Ω ρ).card = (stab Ω (g ρ)).card := by
    refine Finset.card_nbij' (fun h => g * h * g⁻¹) (fun h => g⁻¹ * h * g) ?_ ?_ ?_ ?_
    · intro h hh; exact (hbij h).1 hh
    · intro h hh
      have := (hbij (g⁻¹ * h * g)).2
      simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
      exact this hh
    · intro h _; simp [mul_assoc]
    · intro h _; simp [mul_assoc]
  rw [avgP_eq_stab, avgP_eq_stab, show g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from g.toLinearEquiv.map_smul _ _, map_sum, hcard]
  congr 1
  refine Finset.sum_nbij' (fun h => g * h * g⁻¹) (fun h => g⁻¹ * h * g) ?_ ?_ ?_ ?_ ?_
  · intro h hh; exact (hbij h).1 hh
  · intro h hh
    have := (hbij (g⁻¹ * h * g)).2
    simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
    exact this hh
  · intro h _; simp [mul_assoc]
  · intro h _; simp [mul_assoc]
  · intro h _
    simp only [AlgEquiv.mul_apply]
    rw [← AlgEquiv.mul_apply g⁻¹, inv_mul_cancel, AlgEquiv.one_apply]


/-! ### `Q = Σ_{ρ nonlinear} P_ρ` is invertible on `V` -/

section Q

variable (S : Set Ω) (NL : Finset Ω)

/-- `Q x = Σ_{ρ ∈ NL} P_ρ x`. -/
noncomputable def opQ (x : Ω) : Ω := ∑ ρ ∈ NL, avgP Ω ρ x

lemma formG_avgP_self (ρ x : Ω) : formG Ω (avgP Ω ρ x) x = formG Ω (avgP Ω ρ x) (avgP Ω ρ x) := by
  conv_lhs => rw [← avgP_idem Ω ρ x]
  rw [formG_avgP]

lemma formG_self_nonneg (x : Ω) : 0 ≤ formG Ω x x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The `Gal(Ω/ℚ)`-average absorbs a `P_ρ`. -/
lemma sum_univ_avgP (ρ x : Ω) :
    ∑ g : Ω ≃ₐ[ℚ] Ω, g (avgP Ω ρ x) = ∑ g : Ω ≃ₐ[ℚ] Ω, g x := by
  rw [avgP_eq_stab]
  simp only [show ∀ g : Ω ≃ₐ[ℚ] Ω, g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from fun g => g.toLinearEquiv.map_smul _ _,
    map_sum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have : ∀ h ∈ stab Ω ρ, ∑ g : Ω ≃ₐ[ℚ] Ω, g (h x) = ∑ g : Ω ≃ₐ[ℚ] Ω, g x := fun h _ =>
    Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.2 ⟨1, (mem_stab Ω ρ 1).2 rfl⟩).ne'), one_smul]

/-- **`Q` is injective on `V`.** -/
lemma opQ_inj (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[ℚ] Ω, g s = s)
    (hne : NL.Nonempty) (x : Ω) (hx : x ∈ Submodule.span ℚ S) (hQ : opQ Ω NL x = 0) : x = 0 := by
  classical
  -- `P_ρ x = 0` for nonlinear `ρ`
  have hsum : ∑ ρ ∈ NL, formG Ω (avgP Ω ρ x) (avgP Ω ρ x) = 0 := by
    rw [← Finset.sum_congr rfl (fun ρ _ => formG_avgP_self Ω ρ x), ← formG_sum_left, ← opQ, hQ,
      formG_zero_left]
  have hNL : ∀ ρ ∈ NL, avgP Ω ρ x = 0 := fun ρ hρ =>
    formG_self_eq_zero Ω _ ((Finset.sum_eq_zero_iff_of_nonneg (fun ρ _ => formG_self_nonneg Ω _)).1 hsum ρ hρ)
  -- and for the rational roots
  obtain ⟨ρ₀, hρ₀⟩ := hne
  have hall : ∀ s ∈ S, avgP Ω s x = 0 := by
    intro s hs
    by_cases hsN : s ∈ NL
    · exact hNL s hsN
    · have hstab : stab Ω s = Finset.univ := by
        ext g; simp [mem_stab, hrat s hs hsN g]
      have h1 := sum_univ_avgP Ω ρ₀ x
      rw [hNL ρ₀ hρ₀] at h1
      simp only [map_zero, Finset.sum_const_zero] at h1
      rw [avgP_eq_stab, hstab, ← h1, smul_zero]
  exact sep_omega Ω S x hx hall

end Q


section QInv

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)

include hGS in
lemma galois_mem_span (g : Ω ≃ₐ[ℚ] Ω) (x : Ω) (hx : x ∈ Submodule.span ℚ S) : g x ∈ Submodule.span ℚ S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hGS g y hy)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    rw [show g (q • a) = q • g a from g.toLinearEquiv.map_smul q a]; exact Submodule.smul_mem _ q ha

include hGS in
lemma avgP_mem_span (ρ x : Ω) (hx : x ∈ Submodule.span ℚ S) : avgP Ω ρ x ∈ Submodule.span ℚ S := by
  rw [avgP_eq_stab]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun h _ => galois_mem_span Ω S hGS h x hx)

include hGS in
lemma opQ_mem_span (x : Ω) (hx : x ∈ Submodule.span ℚ S) : opQ Ω NL x ∈ Submodule.span ℚ S :=
  Submodule.sum_mem _ fun ρ _ => avgP_mem_span Ω S hGS ρ x hx

include hGNL in
/-- `Q` commutes with `Gal(Ω/ℚ)`. -/
lemma opQ_conj (g : Ω ≃ₐ[ℚ] Ω) (x : Ω) : g (opQ Ω NL x) = opQ Ω NL (g x) := by
  rw [opQ, map_sum, opQ]
  refine Finset.sum_nbij' (fun ρ => g ρ) (fun ρ => g⁻¹ ρ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ; exact hGNL g ρ hρ
  · intro ρ hρ; exact hGNL g⁻¹ ρ hρ
  · intro ρ _; rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · intro ρ _; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · intro ρ _; exact avgP_conj Ω g ρ x

/-- `Q` on `V`. -/
noncomputable def opQV : Submodule.span ℚ S →ₗ[ℚ] Submodule.span ℚ S where
  toFun v := ⟨opQ Ω NL v, opQ_mem_span Ω S NL hGS v v.2⟩
  map_add' a b := Subtype.ext (by
    simp only [Submodule.coe_add, opQ, ← Finset.sum_add_distrib, avgP_add])
  map_smul' q a := Subtype.ext (by
    simp only [Submodule.coe_smul, opQ, Finset.smul_sum, avgP_smul, RingHom.id_apply])

end QInv


section AInv

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[ℚ] Ω, g s = s) (hne : NL.Nonempty)

include hrat hne in
lemma opQV_bij : Function.Bijective (opQV Ω S NL hGS) := by
  have hinj : Function.Injective (opQV Ω S NL hGS) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (opQ_inj Ω S NL hrat hne v v.2 (congrArg Subtype.val hv))
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- `A = Q⁻¹` on `V` (`0` off `V`). -/
noncomputable def opA (v : Ω) : Ω := by
  classical
  exact if hv : v ∈ Submodule.span ℚ S then
    ((LinearEquiv.ofBijective (opQV Ω S NL hGS) (opQV_bij Ω S NL hGS hrat hne)).symm ⟨v, hv⟩ : Ω) else 0

lemma opA_spec (v : Ω) (hv : v ∈ Submodule.span ℚ S) :
    opA Ω S NL hGS hrat hne v ∈ Submodule.span ℚ S ∧ opQ Ω NL (opA Ω S NL hGS hrat hne v) = v := by
  classical
  unfold opA
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  set e := LinearEquiv.ofBijective (opQV Ω S NL hGS) (opQV_bij Ω S NL hGS hrat hne)
  refine ⟨(e.symm ⟨v, hv⟩).2, ?_⟩
  have := e.apply_symm_apply ⟨v, hv⟩
  exact congrArg Subtype.val this

/-- `A` is determined by `Q(A v) = v` on `V`. -/
lemma opA_unique (v w : Ω) (hv : v ∈ Submodule.span ℚ S) (hw : w ∈ Submodule.span ℚ S)
    (h : opQ Ω NL w = v) : opA Ω S NL hGS hrat hne v = w := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne v hv
  have hsub : opA Ω S NL hGS hrat hne v - w ∈ Submodule.span ℚ S := Submodule.sub_mem _ h1 hw
  have hQ : opQ Ω NL (opA Ω S NL hGS hrat hne v - w) = 0 := by
    simp only [opQ]
    rw [show (fun ρ => avgP Ω ρ (opA Ω S NL hGS hrat hne v - w)) =
        fun ρ => avgP Ω ρ (opA Ω S NL hGS hrat hne v) - avgP Ω ρ w from funext fun ρ => by
          rw [sub_eq_add_neg, avgP_add, ← neg_one_smul ℚ w, avgP_smul, neg_one_smul, ← sub_eq_add_neg]]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (h2.trans h.symm)
  exact sub_eq_zero.1 (opQ_inj Ω S NL hrat hne _ hsub hQ)

/-- `A` is additive on `V`. -/
lemma opA_add (a b : Ω) (ha : a ∈ Submodule.span ℚ S) (hb : b ∈ Submodule.span ℚ S) :
    opA Ω S NL hGS hrat hne (a + b) = opA Ω S NL hGS hrat hne a + opA Ω S NL hGS hrat hne b := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne a ha
  obtain ⟨h3, h4⟩ := opA_spec Ω S NL hGS hrat hne b hb
  refine opA_unique Ω S NL hGS hrat hne _ _ (Submodule.add_mem _ ha hb) (Submodule.add_mem _ h1 h3) ?_
  simp only [opQ, avgP_add, Finset.sum_add_distrib] at h2 h4 ⊢
  rw [h2, h4]

lemma opA_zero : opA Ω S NL hGS hrat hne 0 = 0 :=
  opA_unique Ω S NL hGS hrat hne 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    (by
      simp only [opQ]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      have := avgP_smul Ω ρ 0 0
      rwa [zero_smul, zero_smul] at this)

lemma opA_sum {ι : Type} (T : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ T, f i ∈ Submodule.span ℚ S) :
    opA Ω S NL hGS hrat hne (∑ i ∈ T, f i) = ∑ i ∈ T, opA Ω S NL hGS hrat hne (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using opA_zero Ω S NL hGS hrat hne
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      opA_add Ω S NL hGS hrat hne _ _ (hf i (Finset.mem_insert_self _ _))
        (Submodule.sum_mem _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

include hGNL in
/-- `A` commutes with `Gal(Ω/ℚ)`. -/
lemma opA_conj (g : Ω ≃ₐ[ℚ] Ω) (v : Ω) (hv : v ∈ Submodule.span ℚ S) :
    g (opA Ω S NL hGS hrat hne v) = opA Ω S NL hGS hrat hne (g v) := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne v hv
  refine (opA_unique Ω S NL hGS hrat hne (g v) _ (galois_mem_span Ω S hGS g v hv)
    (galois_mem_span Ω S hGS g _ h1) ?_).symm
  rw [← opQ_conj Ω NL hGNL, h2]

/-- **`Σ_{ρ ∈ NL} A(P_ρ v) = v` on `V`.** -/
lemma sum_opA_avgP (v : Ω) (hv : v ∈ Submodule.span ℚ S) :
    ∑ ρ ∈ NL, opA Ω S NL hGS hrat hne (avgP Ω ρ v) = v := by
  rw [← opA_sum Ω S NL hGS hrat hne NL (fun ρ => avgP Ω ρ v) fun ρ _ => avgP_mem_span Ω S hGS ρ v hv]
  exact opA_unique Ω S NL hGS hrat hne _ v (opQ_mem_span Ω S NL hGS v hv) hv rfl

end AInv


section PsiMap

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[ℚ] Ω, g s = s) (hne : NL.Nonempty)
variable (p : Ω →ₗ[ℚ] Ω) (hp1 : ∀ y, p y ∈ Submodule.span ℚ S) (hp2 : ∀ v ∈ Submodule.span ℚ S, p v = v)

/-- `P_ρ` as a linear map. -/
noncomputable def avgPL (ρ : Ω) : Ω →ₗ[ℚ] Ω where
  toFun := avgP Ω ρ
  map_add' := avgP_add Ω ρ
  map_smul' := avgP_smul Ω ρ

lemma opA_smul (q : ℚ) (a : Ω) (ha : a ∈ Submodule.span ℚ S) :
    opA Ω S NL hGS hrat hne (q • a) = q • opA Ω S NL hGS hrat hne a := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne a ha
  refine opA_unique Ω S NL hGS hrat hne _ _ (Submodule.smul_mem _ q ha) (Submodule.smul_mem _ q h1) ?_
  simp only [opQ, avgP_smul, ← Finset.smul_sum] at h2 ⊢
  rw [h2]

/-- `φ_ρ = A ∘ P_ρ ∘ p`: `ψ` at the chosen root, on all of `Ω`. -/
noncomputable def phiMap (ρ y : Ω) : Ω := opA Ω S NL hGS hrat hne (avgP Ω ρ (p y))

include hp1 in
lemma phiMap_sum (ρ : Ω) {ι : Type} (T : Finset ι) (b : ι → ℚ) (y : ι → Ω) :
    phiMap Ω S NL hGS hrat hne p ρ (∑ i ∈ T, b i • y i) = ∑ i ∈ T, b i • phiMap Ω S NL hGS hrat hne p ρ (y i) := by
  unfold phiMap
  have h := map_sum (avgPL Ω ρ ∘ₗ p) (fun i => b i • y i) T
  simp only [LinearMap.comp_apply, map_smul] at h
  change opA Ω S NL hGS hrat hne (avgPL Ω ρ (p _)) = _
  rw [h]
  change opA Ω S NL hGS hrat hne (∑ x ∈ T, b x • avgP Ω ρ (p (y x))) = _
  rw [opA_sum Ω S NL hGS hrat hne T (fun i => b i • avgP Ω ρ (p (y i))) fun i _ =>
    Submodule.smul_mem _ _ (avgP_mem_span Ω S hGS ρ _ (hp1 (y i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact opA_smul Ω S NL hGS hrat hne (b i) _ (avgP_mem_span Ω S hGS ρ _ (hp1 (y i)))

include hGNL hp1 in
/-- `φ_ρ`'s values are fixed by the stabilizer of `ρ`. -/
lemma phiMap_fix (ρ y : Ω) (h : Ω ≃ₐ[ℚ] Ω) (hh : h ∈ stab Ω ρ) :
    h (phiMap Ω S NL hGS hrat hne p ρ y) = phiMap Ω S NL hGS hrat hne p ρ y := by
  unfold phiMap
  rw [opA_conj Ω S NL hGS hGNL hrat hne h _ (avgP_mem_span Ω S hGS ρ _ (hp1 y)), stab_avgP Ω ρ h hh]

include hGNL hp2 in
/-- **`g φ_ρ (P_ρ (g⁻¹ v)) = A (P_{gρ} v)`** on `V`. -/
lemma phiMap_conj (ρ : Ω) (g : Ω ≃ₐ[ℚ] Ω) (v : Ω) (hv : v ∈ Submodule.span ℚ S) :
    g (phiMap Ω S NL hGS hrat hne p ρ (avgP Ω ρ (g⁻¹ v))) = opA Ω S NL hGS hrat hne (avgP Ω (g ρ) v) := by
  have hv' : g⁻¹ v ∈ Submodule.span ℚ S := galois_mem_span Ω S hGS g⁻¹ v hv
  unfold phiMap
  rw [hp2 _ (avgP_mem_span Ω S hGS ρ _ hv'), avgP_idem,
    opA_conj Ω S NL hGS hGNL hrat hne g _ (avgP_mem_span Ω S hGS ρ _ hv'), avgP_conj,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end PsiMap

/-- An element of `Ω` fixed by the stabilizer of `ρ` lies in `ℚ(ρ)` (Galois correspondence). -/
lemma fixed_mem_adjoin (ρ x : Ω) (hx : ∀ h ∈ stab Ω ρ, h x = x) :
    (x : Ck) ∈ IntermediateField.adjoin ℚ {(ρ : Ck)} := by
  have hmem : x ∈ IntermediateField.adjoin ℚ {ρ} := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {ρ}),
      IntermediateField.mem_fixedField_iff]
    intro g hg
    exact hx g ((mem_stab Ω ρ g).2 ((mem_fixingSubgroup_adjoin ρ g).1 hg))
  exact adjoin_val_mem Ω ρ ⟨x, hmem⟩


section CkSide

open Risch.AlgC Risch.AlgC.M1

lemma eval_val (x : Ω) (P : ℚ[X]) : P.eval₂ (algebraMap ℚ Ck) (x : Ck) = ((aeval x P : Ω) : Ck) := by
  rw [← aeval_def]; exact aeval_algHom_apply Ω.val x P

lemma cval_val (x : Ω) (c : PQ) : cval (x : Ck) c = ((aeval x (CPolynomial.toPoly c) : Ω) : Ck) :=
  eval_val Ω x _

lemma root_conj (R : PQ) (hR0 : R ≠ 0) (x : Ω) (hx : (x : Ck) ∈ rootsZ Ck R) (g : Ω ≃ₐ[ℚ] Ω) :
    ((g x : Ω) : Ck) ∈ rootsZ Ck R := by
  rw [mem_rootsZ hR0, eval_val] at hx ⊢
  rw [show aeval (g x) (CPolynomial.toPoly R) = g (aeval x (CPolynomial.toPoly R)) from
    aeval_algHom_apply g.toAlgHom x _]
  have : aeval x (CPolynomial.toPoly R) = 0 := Subtype.ext hx
  rw [this, map_zero]; rfl

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[ℚ] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[ℚ] Ω, g s = s) (hne : NL.Nonempty)
variable (p : Ω →ₗ[ℚ] Ω) (hp1 : ∀ y, p y ∈ Submodule.span ℚ S) (hp2 : ∀ v ∈ Submodule.span ℚ S, p v = v)
variable (R : PQ) (hm : (CPolynomial.toPoly R).Monic) (hirr : Irreducible (CPolynomial.toPoly R))
variable (ρi : Ω) (hρi : (ρi : Ck) ∈ rootsZ Ck R)

include hGNL hp1 hm hirr hρi in
/-- The coefficient lists `c_k ∈ ℚ[z]` with `c_k(ρᵢ) = φ(ρᵢ^k)`. -/
lemma exists_coeffs : ∃ c : List PQ, c.length = R.natDegree ∧
    ∀ k < R.natDegree, cval (ρi : Ck) (c.getD k 0) = (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck) := by
  have hA : ∀ k : ℕ, ∃ a : Fin R.natDegree → ℚ,
      (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck) = ∑ j, (a j : Ck) * (ρi : Ck) ^ (j : ℕ) := fun k =>
    adjoin_rep R hm hirr _ hρi _ (fixed_mem_adjoin Ω ρi _ fun h hh =>
      phiMap_fix Ω S NL hGS hGNL hrat hne p hp1 ρi _ h hh)
  choose A hA using hA
  refine ⟨(List.range R.natDegree).map fun k => ∑ j : Fin R.natDegree, pC (A k j) * pX ^ (j : ℕ),
    by simp, fun k hk => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, hA k, cval, CPolynomial.toPoly_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, toPoly_pX, pC, CPolynomial.C_toPoly, eval₂_mul,
    eval₂_C, eval₂_X_pow, eq_ratCast]

include hGNL hp1 hp2 hm hirr hρi in
/-- **At every conjugate root `gρᵢ`, `psiAt c` reads `A ∘ P_{gρᵢ}`.** -/
lemma psiAt_conj (c : List PQ)
    (hc : ∀ k < R.natDegree, cval (ρi : Ck) (c.getD k 0) = (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck))
    (g : Ω ≃ₐ[ℚ] Ω) (v : Ω) (hv : v ∈ Submodule.span ℚ S) :
    psiAt c R.natDegree ((g ρi : Ω) : Ck) (avgOver ((g ρi : Ω) : Ck) (v : Ck)) =
      (opA Ω S NL hGS hrat hne (avgP Ω (g ρi) v) : Ck) := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  set u := avgP Ω ρi (g⁻¹ v) with hu_def
  have hu : avgP Ω (g ρi) v = g u := by
    rw [hu_def, avgP_conj, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hfix : ∀ h ∈ stab Ω ρi, h u = u := fun h hh => stab_avgP Ω ρi h hh _
  obtain ⟨b, hb⟩ := adjoin_rep R hm hirr _ hρi _ (fixed_mem_adjoin Ω ρi u hfix)
  have hbΩ : u = ∑ j, (b j : ℚ) • ρi ^ (j : ℕ) := Subtype.ext (by
    rw [hb]; simp [Algebra.smul_def])
  have hgu : ((g u : Ω) : Ck) = ∑ j, (b j : Ck) * ((g ρi : Ω) : Ck) ^ (j : ℕ) := by
    rw [hbΩ, map_sum]; simp [Algebra.smul_def]
  have hgρ := root_conj Ω R hR0 ρi hρi g
  rw [avgOver_eq_avgP, ← phiMap_conj Ω S NL hGS hGNL hrat hne p hp2 ρi g v hv, hu, hgu,
    psiAt_rep R hm hirr _ hgρ c b, ← hu_def, hbΩ,
    phiMap_sum Ω S NL hGS hrat hne p hp1 ρi Finset.univ b, map_sum, Finset.sum_range]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true j.2), cval_val, mul_comm]
  have hcj : aeval ρi (CPolynomial.toPoly (c.getD j 0)) = phiMap Ω S NL hGS hrat hne p ρi (ρi ^ (j : ℕ)) :=
    Subtype.ext (by rw [← cval_val]; exact hc j j.2)
  rw [show aeval (g ρi) (CPolynomial.toPoly (c.getD j 0)) = g (aeval ρi (CPolynomial.toPoly (c.getD j 0))) from
    aeval_algHom_apply g.toAlgHom ρi _, hcj,
    show g (b j • phiMap Ω S NL hGS hrat hne p ρi (ρi ^ (j : ℕ))) =
      b j • g (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ (j : ℕ))) from g.toLinearEquiv.map_smul _ _]
  simp [Algebra.smul_def]

end CkSide

end Risch.AlgC.M2
