import Risch.GK.M2.RB.GaloisK
import Risch.GK.M2.RB.PsiLinK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): M2-S12 over `K` (the reconstruction maps exist)

Port of `Risch/AlgC/M2/RB/Recon.lean` relative to `K` (decision 6, lead 2026-12-22: "linear" means linear over `K`,
the averaging map is relative to `K`). Inside the splitting field `Ω` of `Π Rᵢ` over `K`: the projections `P_ρ`
(`avgPK`, averages over the stabilizer of `ρ` in `Gal(Ω/K)`) are `K`-linear, idempotent, `g P_ρ g⁻¹ = P_{gρ}`;
`Q = Σ_{ρ nonlinear} P_ρ` is injective on the `K`-span `V` of the roots (`opQ_inj`: the ℚ-valued `Gal(Ω/K)`-invariant
form, then `sep_omegaK`; the roots of the linear factors lie in `K` and are fixed by `Gal(Ω/K)`, so their
projections vanish once the nonlinear ones do), `A = Q⁻¹` on `V`, and `ψᵢ = A ∘ P_{ρᵢ} ∘ p` (`p` a `K`-linear
projection onto `V`) has coefficients `c_k ∈ K[z]` reading `A ∘ P_ρ` at every root `ρ` of `Rᵢ` (`psiAt_conj`).

**`exists_recon` (M2-S12 over `K`)**: for distinct monic irreducible `Rᵢ` over `K`, one of degree `≥ 2`, there are
`ψᵢ` with linear factors' maps `0` making `E` the identity on the `K`-span of all roots, in particular on every
residue in `K∖ℚ` of a linear factor (decision 6: the `K`-residues are folded into the root-block run). Extra
hypothesis `[FiniteDimensional ℚ K]` (for the ℚ-valued form; `ClassCBase K` gives it).
-/

set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open Polynomial Module IntermediateField CompPoly Risch.AlgCK Risch.GC

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]
variable (Ω : IntermediateField K Ck) [FiniteDimensional K Ω] [IsGalois K Ω] [FiniteDimensional ℚ Ω]

/-- The stabilizer of `ρ` in `Gal(Ω/ℚ)`, as a finset. -/
noncomputable def stab (ρ : Ω) : Finset (Ω ≃ₐ[K] Ω) := by
  classical exact Finset.univ.filter fun h => h ρ = ρ

lemma mem_stab (ρ : Ω) (h : Ω ≃ₐ[K] Ω) : h ∈ stab Ω ρ ↔ h ρ = ρ := by
  classical simp [stab]

/-- `Gal(Ω/ℚ(ρ))` is the stabilizer. -/
noncomputable def galAtEquiv (ρ : Ω) : GalAtK Ω ρ ≃ stab Ω ρ :=
  ((IntermediateField.adjoin K {ρ}).fixingSubgroupEquiv.toEquiv.symm).trans
    { toFun := fun h => ⟨h.1, (mem_stab Ω ρ h.1).2 ((mem_fixingSubgroup_adjoinK ρ h.1).1 h.2)⟩
      invFun := fun h => ⟨h.1, (mem_fixingSubgroup_adjoinK ρ h.1).2 ((mem_stab Ω ρ h.1).1 h.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma galAtEquiv_apply (ρ : Ω) (σ : GalAtK Ω ρ) (x : Ω) : ((galAtEquiv Ω ρ σ : stab Ω ρ) : Ω ≃ₐ[K] Ω) x = σ x := by
  simp [galAtEquiv, IntermediateField.fixingSubgroupEquiv]

/-- `P_ρ` as the average over the stabilizer. -/
lemma avgP_eq_stab (ρ x : Ω) :
    avgPK Ω ρ x = ((stab Ω ρ).card : ℚ)⁻¹ • ∑ h ∈ stab Ω ρ, h x := by
  rw [avgPK]
  have hc : Fintype.card (GalAtK Ω ρ) = (stab Ω ρ).card := by
    rw [Fintype.card_congr (galAtEquiv Ω ρ), Fintype.card_coe]
  rw [hc]
  congr 1
  rw [← Finset.sum_coe_sort (stab Ω ρ)]
  exact Fintype.sum_equiv (galAtEquiv Ω ρ) _ _ fun σ => (galAtEquiv_apply Ω ρ σ x).symm


lemma avgP_add (ρ x y : Ω) : avgPK Ω ρ (x + y) = avgPK Ω ρ x + avgPK Ω ρ y := by
  simp only [avgP_eq_stab, map_add, Finset.sum_add_distrib, smul_add]

lemma avgP_smul (ρ : Ω) (q : K) (x : Ω) : avgPK Ω ρ (q • x) = q • avgPK Ω ρ x := by
  simp only [avgP_eq_stab]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ => h.toLinearEquiv.map_smul q x

/-- A stabilizer element fixes `P_ρ x`. -/
lemma stab_avgP (ρ : Ω) (g : Ω ≃ₐ[K] Ω) (hg : g ∈ stab Ω ρ) (x : Ω) : g (avgPK Ω ρ x) = avgPK Ω ρ x := by
  rw [avgP_eq_stab, show g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from map_rat_smul g _ _, map_sum]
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

lemma avgP_idem (ρ x : Ω) : avgPK Ω ρ (avgPK Ω ρ x) = avgPK Ω ρ x := by
  rw [avgP_eq_stab Ω ρ (avgPK Ω ρ x), Finset.sum_congr rfl (fun h hh => stab_avgP Ω ρ h hh x),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]
  have : 0 < (stab Ω ρ).card := Finset.card_pos.2 ⟨1, (mem_stab Ω ρ 1).2 rfl⟩
  exact_mod_cast this.ne'

/-- **Conjugation.** `g P_ρ = P_{gρ} g`. -/
lemma avgP_conj (g : Ω ≃ₐ[K] Ω) (ρ x : Ω) : g (avgPK Ω ρ x) = avgPK Ω (g ρ) (g x) := by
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
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from map_rat_smul g _ _, map_sum, hcard]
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
noncomputable def opQ (x : Ω) : Ω := ∑ ρ ∈ NL, avgPK Ω ρ x

lemma formG_avgP_self (ρ x : Ω) : formGK Ω (avgPK Ω ρ x) x = formGK Ω (avgPK Ω ρ x) (avgPK Ω ρ x) := by
  conv_lhs => rw [← avgP_idem Ω ρ x]
  rw [formGK_avgPK]

lemma formG_self_nonneg (x : Ω) : 0 ≤ formGK Ω x x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The `Gal(Ω/ℚ)`-average absorbs a `P_ρ`. -/
lemma sum_univ_avgP (ρ x : Ω) :
    ∑ g : Ω ≃ₐ[K] Ω, g (avgPK Ω ρ x) = ∑ g : Ω ≃ₐ[K] Ω, g x := by
  rw [avgP_eq_stab]
  simp only [show ∀ g : Ω ≃ₐ[K] Ω, g ((((stab Ω ρ).card : ℚ)⁻¹) • ∑ h ∈ stab Ω ρ, h x) =
      (((stab Ω ρ).card : ℚ)⁻¹) • g (∑ h ∈ stab Ω ρ, h x) from fun g => map_rat_smul g _ _,
    map_sum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have : ∀ h ∈ stab Ω ρ, ∑ g : Ω ≃ₐ[K] Ω, g (h x) = ∑ g : Ω ≃ₐ[K] Ω, g x := fun h _ =>
    Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.2 ⟨1, (mem_stab Ω ρ 1).2 rfl⟩).ne'), one_smul]

/-- **`Q` is injective on `V`.** -/
lemma opQ_inj (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[K] Ω, g s = s)
    (hne : NL.Nonempty) (x : Ω) (hx : x ∈ Submodule.span K S) (hQ : opQ Ω NL x = 0) : x = 0 := by
  classical
  -- `P_ρ x = 0` for nonlinear `ρ`
  have hsum : ∑ ρ ∈ NL, formGK Ω (avgPK Ω ρ x) (avgPK Ω ρ x) = 0 := by
    rw [← Finset.sum_congr rfl (fun ρ _ => formG_avgP_self Ω ρ x), ← formGK_sum_left, ← opQ, hQ,
      formGK_zero_left]
  have hNL : ∀ ρ ∈ NL, avgPK Ω ρ x = 0 := fun ρ hρ =>
    formGK_self_eq_zero Ω _ ((Finset.sum_eq_zero_iff_of_nonneg (fun ρ _ => formG_self_nonneg Ω _)).1 hsum ρ hρ)
  -- and for the rational roots
  obtain ⟨ρ₀, hρ₀⟩ := hne
  have hall : ∀ s ∈ S, avgPK Ω s x = 0 := by
    intro s hs
    by_cases hsN : s ∈ NL
    · exact hNL s hsN
    · have hstab : stab Ω s = Finset.univ := by
        ext g; simp [mem_stab, hrat s hs hsN g]
      have h1 := sum_univ_avgP Ω ρ₀ x
      rw [hNL ρ₀ hρ₀] at h1
      simp only [map_zero, Finset.sum_const_zero] at h1
      rw [avgP_eq_stab, hstab, ← h1, smul_zero]
  exact sep_omegaK Ω S x hx hall

end Q


section QInv

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[K] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[K] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)

include hGS in
omit hGNL in
lemma galois_mem_span (g : Ω ≃ₐ[K] Ω) (x : Ω) (hx : x ∈ Submodule.span K S) : g x ∈ Submodule.span K S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hGS g y hy)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    rw [show g (q • a) = q • g a from g.toLinearEquiv.map_smul q a]; exact Submodule.smul_mem _ q ha

include hGS in
omit hGNL in
lemma avgP_mem_span (ρ x : Ω) (hx : x ∈ Submodule.span K S) : avgPK Ω ρ x ∈ Submodule.span K S := by
  rw [avgP_eq_stab]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun h _ => galois_mem_span Ω S hGS h x hx)

include hGS in
omit hGNL in
lemma opQ_mem_span (x : Ω) (hx : x ∈ Submodule.span K S) : opQ Ω NL x ∈ Submodule.span K S :=
  Submodule.sum_mem _ fun ρ _ => avgP_mem_span Ω S hGS ρ x hx

include hGNL in
omit hGS in
/-- `Q` commutes with `Gal(Ω/ℚ)`. -/
lemma opQ_conj (g : Ω ≃ₐ[K] Ω) (x : Ω) : g (opQ Ω NL x) = opQ Ω NL (g x) := by
  rw [opQ, map_sum, opQ]
  refine Finset.sum_nbij' (fun ρ => g ρ) (fun ρ => g⁻¹ ρ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ; exact hGNL g ρ hρ
  · intro ρ hρ; exact hGNL g⁻¹ ρ hρ
  · intro ρ _; rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · intro ρ _; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · intro ρ _; exact avgP_conj Ω g ρ x

/-- `Q` on `V`. -/
noncomputable def opQV : Submodule.span K S →ₗ[K] Submodule.span K S where
  toFun v := ⟨opQ Ω NL v, opQ_mem_span Ω S NL hGS v v.2⟩
  map_add' a b := Subtype.ext (by
    simp only [Submodule.coe_add, opQ, ← Finset.sum_add_distrib, avgP_add])
  map_smul' q a := Subtype.ext (by
    simp only [Submodule.coe_smul, opQ, Finset.smul_sum, avgP_smul, RingHom.id_apply])

end QInv


section AInv

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[K] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[K] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[K] Ω, g s = s) (hne : NL.Nonempty)

include hrat hne in
omit hGNL in
lemma opQV_bij : Function.Bijective (opQV Ω S NL hGS) := by
  have hinj : Function.Injective (opQV Ω S NL hGS) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (opQ_inj Ω S NL hrat hne v v.2 (congrArg Subtype.val hv))
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- `A = Q⁻¹` on `V` (`0` off `V`). -/
noncomputable def opA (v : Ω) : Ω := by
  classical
  exact if hv : v ∈ Submodule.span K S then
    ((LinearEquiv.ofBijective (opQV Ω S NL hGS) (opQV_bij Ω S NL hGS hrat hne)).symm ⟨v, hv⟩ : Ω) else 0

omit hGNL in
lemma opA_spec (v : Ω) (hv : v ∈ Submodule.span K S) :
    opA Ω S NL hGS hrat hne v ∈ Submodule.span K S ∧ opQ Ω NL (opA Ω S NL hGS hrat hne v) = v := by
  classical
  unfold opA
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  set e := LinearEquiv.ofBijective (opQV Ω S NL hGS) (opQV_bij Ω S NL hGS hrat hne)
  refine ⟨(e.symm ⟨v, hv⟩).2, ?_⟩
  have := e.apply_symm_apply ⟨v, hv⟩
  exact congrArg Subtype.val this

omit hGNL in
/-- `A` is determined by `Q(A v) = v` on `V`. -/
lemma opA_unique (v w : Ω) (hv : v ∈ Submodule.span K S) (hw : w ∈ Submodule.span K S)
    (h : opQ Ω NL w = v) : opA Ω S NL hGS hrat hne v = w := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne v hv
  have hsub : opA Ω S NL hGS hrat hne v - w ∈ Submodule.span K S := Submodule.sub_mem _ h1 hw
  have hQ : opQ Ω NL (opA Ω S NL hGS hrat hne v - w) = 0 := by
    simp only [opQ]
    rw [show (fun ρ => avgPK Ω ρ (opA Ω S NL hGS hrat hne v - w)) =
        fun ρ => avgPK Ω ρ (opA Ω S NL hGS hrat hne v) - avgPK Ω ρ w from funext fun ρ => by
          rw [sub_eq_add_neg, avgP_add, ← neg_one_smul K w, avgP_smul, neg_one_smul, ← sub_eq_add_neg]]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (h2.trans h.symm)
  exact sub_eq_zero.1 (opQ_inj Ω S NL hrat hne _ hsub hQ)

omit hGNL in
/-- `A` is additive on `V`. -/
lemma opA_add (a b : Ω) (ha : a ∈ Submodule.span K S) (hb : b ∈ Submodule.span K S) :
    opA Ω S NL hGS hrat hne (a + b) = opA Ω S NL hGS hrat hne a + opA Ω S NL hGS hrat hne b := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne a ha
  obtain ⟨h3, h4⟩ := opA_spec Ω S NL hGS hrat hne b hb
  refine opA_unique Ω S NL hGS hrat hne _ _ (Submodule.add_mem _ ha hb) (Submodule.add_mem _ h1 h3) ?_
  simp only [opQ, avgP_add, Finset.sum_add_distrib] at h2 h4 ⊢
  rw [h2, h4]

omit hGNL in
lemma opA_zero : opA Ω S NL hGS hrat hne 0 = 0 :=
  opA_unique Ω S NL hGS hrat hne 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    (by
      simp only [opQ]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      have := avgP_smul Ω ρ 0 0
      rwa [zero_smul, zero_smul] at this)

omit hGNL in
lemma opA_sum {ι : Type} (T : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ T, f i ∈ Submodule.span K S) :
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
lemma opA_conj (g : Ω ≃ₐ[K] Ω) (v : Ω) (hv : v ∈ Submodule.span K S) :
    g (opA Ω S NL hGS hrat hne v) = opA Ω S NL hGS hrat hne (g v) := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne v hv
  refine (opA_unique Ω S NL hGS hrat hne (g v) _ (galois_mem_span Ω S hGS g v hv)
    (galois_mem_span Ω S hGS g _ h1) ?_).symm
  rw [← opQ_conj Ω NL hGNL, h2]

omit hGNL in
/-- **`Σ_{ρ ∈ NL} A(P_ρ v) = v` on `V`.** -/
lemma sum_opA_avgP (v : Ω) (hv : v ∈ Submodule.span K S) :
    ∑ ρ ∈ NL, opA Ω S NL hGS hrat hne (avgPK Ω ρ v) = v := by
  rw [← opA_sum Ω S NL hGS hrat hne NL (fun ρ => avgPK Ω ρ v) fun ρ _ => avgP_mem_span Ω S hGS ρ v hv]
  exact opA_unique Ω S NL hGS hrat hne _ v (opQ_mem_span Ω S NL hGS v hv) hv rfl

end AInv


section PsiMap

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[K] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[K] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[K] Ω, g s = s) (hne : NL.Nonempty)
variable (p : Ω →ₗ[K] Ω) (hp1 : ∀ y, p y ∈ Submodule.span K S) (hp2 : ∀ v ∈ Submodule.span K S, p v = v)

/-- `P_ρ` as a linear map. -/
noncomputable def avgPL (ρ : Ω) : Ω →ₗ[K] Ω where
  toFun := avgPK Ω ρ
  map_add' := avgP_add Ω ρ
  map_smul' := avgP_smul Ω ρ

omit hGNL hp1 hp2 in
lemma opA_smul (q : K) (a : Ω) (ha : a ∈ Submodule.span K S) :
    opA Ω S NL hGS hrat hne (q • a) = q • opA Ω S NL hGS hrat hne a := by
  obtain ⟨h1, h2⟩ := opA_spec Ω S NL hGS hrat hne a ha
  refine opA_unique Ω S NL hGS hrat hne _ _ (Submodule.smul_mem _ q ha) (Submodule.smul_mem _ q h1) ?_
  simp only [opQ, avgP_smul, ← Finset.smul_sum] at h2 ⊢
  rw [h2]

/-- `φ_ρ = A ∘ P_ρ ∘ p`: `ψ` at the chosen root, on all of `Ω`. -/
noncomputable def phiMap (ρ y : Ω) : Ω := opA Ω S NL hGS hrat hne (avgPK Ω ρ (p y))

include hp1 in
omit hGNL hp2 in
lemma phiMap_sum (ρ : Ω) {ι : Type} (T : Finset ι) (b : ι → K) (y : ι → Ω) :
    phiMap Ω S NL hGS hrat hne p ρ (∑ i ∈ T, b i • y i) = ∑ i ∈ T, b i • phiMap Ω S NL hGS hrat hne p ρ (y i) := by
  unfold phiMap
  have h := map_sum (avgPL Ω ρ ∘ₗ p) (fun i => b i • y i) T
  simp only [LinearMap.comp_apply, map_smul] at h
  change opA Ω S NL hGS hrat hne (avgPL Ω ρ (p _)) = _
  rw [h]
  change opA Ω S NL hGS hrat hne (∑ x ∈ T, b x • avgPK Ω ρ (p (y x))) = _
  rw [opA_sum Ω S NL hGS hrat hne T (fun i => b i • avgPK Ω ρ (p (y i))) fun i _ =>
    Submodule.smul_mem _ _ (avgP_mem_span Ω S hGS ρ _ (hp1 (y i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact opA_smul Ω S NL hGS hrat hne (b i) _ (avgP_mem_span Ω S hGS ρ _ (hp1 (y i)))

include hGNL hp1 in
omit hp2 in
/-- `φ_ρ`'s values are fixed by the stabilizer of `ρ`. -/
lemma phiMap_fix (ρ y : Ω) (h : Ω ≃ₐ[K] Ω) (hh : h ∈ stab Ω ρ) :
    h (phiMap Ω S NL hGS hrat hne p ρ y) = phiMap Ω S NL hGS hrat hne p ρ y := by
  unfold phiMap
  rw [opA_conj Ω S NL hGS hGNL hrat hne h _ (avgP_mem_span Ω S hGS ρ _ (hp1 y)), stab_avgP Ω ρ h hh]

include hGNL hp2 in
omit hp1 in
/-- **`g φ_ρ (P_ρ (g⁻¹ v)) = A (P_{gρ} v)`** on `V`. -/
lemma phiMap_conj (ρ : Ω) (g : Ω ≃ₐ[K] Ω) (v : Ω) (hv : v ∈ Submodule.span K S) :
    g (phiMap Ω S NL hGS hrat hne p ρ (avgPK Ω ρ (g⁻¹ v))) = opA Ω S NL hGS hrat hne (avgPK Ω (g ρ) v) := by
  have hv' : g⁻¹ v ∈ Submodule.span K S := galois_mem_span Ω S hGS g⁻¹ v hv
  unfold phiMap
  rw [hp2 _ (avgP_mem_span Ω S hGS ρ _ hv'), avgP_idem,
    opA_conj Ω S NL hGS hGNL hrat hne g _ (avgP_mem_span Ω S hGS ρ _ hv'), avgP_conj,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end PsiMap

/-- An element of `Ω` fixed by the stabilizer of `ρ` lies in `ℚ(ρ)` (Galois correspondence). -/
lemma fixed_mem_adjoin (ρ x : Ω) (hx : ∀ h ∈ stab Ω ρ, h x = x) :
    (x : Ck) ∈ IntermediateField.adjoin K {(ρ : Ck)} := by
  have hmem : x ∈ IntermediateField.adjoin K {ρ} := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K {ρ}),
      IntermediateField.mem_fixedField_iff]
    intro g hg
    exact hx g ((mem_stab Ω ρ g).2 ((mem_fixingSubgroup_adjoinK ρ g).1 hg))
  exact adjoin_val_memK Ω ρ ⟨x, hmem⟩


section CkSide

open Risch.AlgC Risch.AlgC.M1

lemma eval_val (x : Ω) (P : K[X]) : P.eval₂ (algebraMap K Ck) (x : Ck) = ((aeval x P : Ω) : Ck) := by
  rw [← aeval_def]; exact aeval_algHom_apply Ω.val x P

lemma cval_val (x : Ω) (c : (Poly K)) : cvalK (x : Ck) c = ((aeval x (CPolynomial.toPoly c) : Ω) : Ck) :=
  eval_val Ω x _

lemma root_conj (R : (Poly K)) (hR0 : R ≠ 0) (x : Ω) (hx : (x : Ck) ∈ rootsZK Ck R) (g : Ω ≃ₐ[K] Ω) :
    ((g x : Ω) : Ck) ∈ rootsZK Ck R := by
  rw [mem_rootsZK hR0, eval_val] at hx ⊢
  rw [show aeval (g x) (CPolynomial.toPoly R) = g (aeval x (CPolynomial.toPoly R)) from
    aeval_algHom_apply g.toAlgHom x _]
  have : aeval x (CPolynomial.toPoly R) = 0 := Subtype.ext hx
  rw [this, map_zero]; rfl

variable (S : Set Ω) (NL : Finset Ω)
variable (hGS : ∀ g : Ω ≃ₐ[K] Ω, ∀ s ∈ S, g s ∈ S) (hGNL : ∀ g : Ω ≃ₐ[K] Ω, ∀ ρ ∈ NL, g ρ ∈ NL)
variable (hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Ω ≃ₐ[K] Ω, g s = s) (hne : NL.Nonempty)
variable (p : Ω →ₗ[K] Ω) (hp1 : ∀ y, p y ∈ Submodule.span K S) (hp2 : ∀ v ∈ Submodule.span K S, p v = v)
variable (R : (Poly K)) (hm : (CPolynomial.toPoly R).Monic) (hirr : Irreducible (CPolynomial.toPoly R))
variable (ρi : Ω) (hρi : (ρi : Ck) ∈ rootsZK Ck R)

include hGNL hp1 hm hirr hρi in
omit hp2 in
/-- The coefficient lists `c_k ∈ K[z]` with `c_k(ρᵢ) = φ(ρᵢ^k)`. -/
lemma exists_coeffs : ∃ c : List (Poly K), c.length = R.natDegree ∧
    ∀ k < R.natDegree, cvalK (ρi : Ck) (c.getD k 0) = (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck) := by
  have hA : ∀ k : ℕ, ∃ a : Fin R.natDegree → K,
      (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck) = ∑ j, algebraMap K Ck (a j) * (ρi : Ck) ^ (j : ℕ) := fun k =>
    adjoin_repK R hm hirr _ hρi _ (fixed_mem_adjoin Ω ρi _ fun h hh =>
      phiMap_fix Ω S NL hGS hGNL hrat hne p hp1 ρi _ h hh)
  choose A hA using hA
  refine ⟨(List.range R.natDegree).map fun k => ∑ j : Fin R.natDegree, pCK (A k j) * pXK ^ (j : ℕ),
    by simp, fun k hk => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, hA k, cvalK, CPolynomial.toPoly_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK, CPolynomial.X_toPoly, CPolynomial.C_toPoly, eval₂_mul,
    eval₂_C, eval₂_X_pow]

include hGNL hp1 hp2 hm hirr hρi in
/-- **At every conjugate root `gρᵢ`, `psiAtK c` reads `A ∘ P_{gρᵢ}`.** -/
lemma psiAt_conj (c : List (Poly K))
    (hc : ∀ k < R.natDegree, cvalK (ρi : Ck) (c.getD k 0) = (phiMap Ω S NL hGS hrat hne p ρi (ρi ^ k) : Ck))
    (g : Ω ≃ₐ[K] Ω) (v : Ω) (hv : v ∈ Submodule.span K S) :
    psiAtK c R.natDegree ((g ρi : Ω) : Ck) (avgOverF K ((g ρi : Ω) : Ck) (v : Ck)) =
      (opA Ω S NL hGS hrat hne (avgPK Ω (g ρi) v) : Ck) := by
  have hR0 : R ≠ 0 := fun h => by rw [h, CPolynomial.toPoly_zero] at hirr; exact not_irreducible_zero hirr
  set u := avgPK Ω ρi (g⁻¹ v) with hu_def
  have hu : avgPK Ω (g ρi) v = g u := by
    rw [hu_def, avgP_conj, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hfix : ∀ h ∈ stab Ω ρi, h u = u := fun h hh => stab_avgP Ω ρi h hh _
  obtain ⟨b, hb⟩ := adjoin_repK R hm hirr _ hρi _ (fixed_mem_adjoin Ω ρi u hfix)
  have hbΩ : u = ∑ j, (b j : K) • ρi ^ (j : ℕ) := Subtype.ext (by
    rw [hb]; simp [Algebra.smul_def])
  have hgu : ((g u : Ω) : Ck) = ∑ j, algebraMap K Ck (b j) * ((g ρi : Ω) : Ck) ^ (j : ℕ) := by
    rw [hbΩ, map_sum]; simp [Algebra.smul_def]
  have hgρ := root_conj Ω R hR0 ρi hρi g
  rw [avgOverK_eq_avgPK, ← phiMap_conj Ω S NL hGS hGNL hrat hne p hp2 ρi g v hv, hu, hgu,
    psiAtK_rep R hm hirr _ hgρ c b, ← hu_def, hbΩ,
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


section Assemble

open Risch.AlgC Risch.AlgC.M1

/-- **M2-S12 (v3; the reconstruction exists; L-7's averaging; review 2's L-1 and H-1).** For
distinct monic irreducible `Rᵢ`, at least one of degree `≥ 2`, some `ψᵢ` make `E` the identity on
the span `V` of the roots, with every linear factor's map `0`. Proof (moved here from `Psi.lean`, signed
text unchanged): inside the splitting field `Ω`, `Q = Σ_{ρ nonlinear} P_ρ` is invertible on `V`
(`opQ_inj`), `A = Q⁻¹` commutes with `Gal(Ω/ℚ)`, and `ψᵢ = A ∘ P_{ρᵢ} ∘ p` at one root `ρᵢ` of each
nonlinear `Rᵢ` (`p` a projection onto `V`) reads `A ∘ P_ρ` at every root `ρ` of `Rᵢ`
(`psiAt_conj`), so `E = Σ_{ρ nonlinear} A ∘ P_ρ = A ∘ Q = id` on `V` (`sum_opA_avgP`). -/
theorem exists_recon [FiniteDimensional ℚ K] (Rs : List (Poly K)) (hnd : Rs.Nodup)
    (hRs : ∀ R ∈ Rs, (CPolynomial.toPoly R).Monic ∧ Irreducible (CPolynomial.toPoly R))
    (hnl : ∃ R ∈ Rs, 2 ≤ R.natDegree) :
    ∃ cs : List (List (Poly K)), cs.length = Rs.length ∧
      (∀ i < Rs.length, (cs.getD i []).length = (Rs.getD i 0).natDegree) ∧
      (∀ i < Rs.length, (Rs.getD i 0).natDegree = 1 → ∀ c ∈ cs.getD i [], c = 0) ∧
      ∀ v ∈ Submodule.span K (⋃ R ∈ Rs, (rootsZK Ck R : Set Ck)), reconEK Rs cs v = v := by
  classical
  have hR0 : ∀ R ∈ Rs, R ≠ 0 := fun R hR h => by
    have := (hRs R hR).2; rw [h, CPolynomial.toPoly_zero] at this; exact not_irreducible_zero this
  set f : K[X] := (Rs.map fun R => CPolynomial.toPoly R).prod
  have hf : f ≠ 0 := List.prod_ne_zero fun h0' => by
    obtain ⟨R, hR, h⟩ := List.mem_map.1 h0'; exact (hRs R hR).1.ne_zero h
  set Om := omegaK (Ck := Ck) f
  have : FiniteDimensional ℚ Om := omegaK_finite_rat f
  have hroot : ∀ R ∈ Rs, ∀ ρ ∈ rootsZK Ck R, ρ ∈ Om := by
    intro R hR ρ hρ
    refine IntermediateField.subset_adjoin K _ ?_
    rw [Polynomial.mem_rootSet_of_ne hf, aeval_def, eval₂_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.2 ⟨CPolynomial.toPoly R, List.mem_map.2 ⟨R, hR, rfl⟩, (mem_rootsZK (hR0 R hR) ρ).1 hρ⟩
  have hgetD : ∀ i (hi : i < Rs.length), Rs.getD i 0 = Rs[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hmemi : ∀ i < Rs.length, Rs.getD i 0 ∈ Rs := fun i hi => by rw [hgetD i hi]; exact List.getElem_mem hi
  have hexroot : ∀ R ∈ Rs, (rootsZK Ck R).Nonempty := fun R hR => by
    have hd : (CPolynomial.toPoly R).degree ≠ 0 := by
      rw [degree_eq_natDegree (hRs R hR).1.ne_zero]; exact_mod_cast (hRs R hR).2.natDegree_pos.ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root ((CPolynomial.toPoly R).map (algebraMap K Ck))
      (by rwa [degree_map])
    exact ⟨ρ, (mem_rootsZK (hR0 R hR) ρ).2 (by rwa [IsRoot, eval_map] at hρ)⟩
  set S : Set Om := {x | (x : Ck) ∈ ⋃ R ∈ Rs, (rootsZK Ck R : Set Ck)}
  set NI := (Finset.range Rs.length).filter fun i => 2 ≤ (Rs.getD i 0).natDegree
  set tt : ℕ → Finset Om := fun i => (rootsZK Ck (Rs.getD i 0)).subtype (· ∈ Om)
  set NL : Finset Om := NI.biUnion tt
  have mem_NL : ∀ x : Om, x ∈ NL ↔
      ∃ i < Rs.length, 2 ≤ (Rs.getD i 0).natDegree ∧ (x : Ck) ∈ rootsZK Ck (Rs.getD i 0) := by
    intro x
    simp only [NL, NI, tt, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_subtype]
    constructor
    · rintro ⟨i, ⟨hi, h2⟩, h⟩; exact ⟨i, hi, h2, h⟩
    · rintro ⟨i, hi, h2, h⟩; exact ⟨i, ⟨hi, h2⟩, h⟩
  have hGS : ∀ g : Om ≃ₐ[K] Om, ∀ s ∈ S, g s ∈ S := by
    intro g s hs
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe] at hs ⊢
    obtain ⟨R, hR, h⟩ := hs
    exact ⟨R, hR, root_conj Om R (hR0 R hR) s h g⟩
  have hGNL : ∀ g : Om ≃ₐ[K] Om, ∀ ρ ∈ NL, g ρ ∈ NL := by
    intro g ρ hρ
    obtain ⟨i, hi, h2, h⟩ := (mem_NL ρ).1 hρ
    exact (mem_NL _).2 ⟨i, hi, h2, root_conj Om _ (hR0 _ (hmemi i hi)) ρ h g⟩
  have hrat : ∀ s ∈ S, s ∉ NL → ∀ g : Om ≃ₐ[K] Om, g s = s := by
    intro s hs hns g
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe] at hs
    obtain ⟨R, hR, h⟩ := hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hR
    have h1 : (Rs[i]).natDegree = 1 := by
      have hpos : 1 ≤ (Rs[i]).natDegree := by
        rw [CPolynomial.natDegree_toPoly]; exact (hRs _ hR).2.natDegree_pos
      by_contra hne1
      exact hns ((mem_NL s).2 ⟨i, hi, by rw [hgetD i hi]; omega, by rw [hgetD i hi]; exact h⟩)
    have heq := (hRs _ hR).1.eq_X_add_C (by rw [← CPolynomial.natDegree_toPoly]; exact h1)
    have hz : aeval s (CPolynomial.toPoly Rs[i]) = 0 :=
      Subtype.ext (by rw [← eval_val]; exact (mem_rootsZK (hR0 _ hR) _).1 h)
    rw [heq, map_add, aeval_X, aeval_C] at hz
    rw [eq_neg_of_add_eq_zero_left hz, map_neg, AlgEquiv.commutes]
  have hne : NL.Nonempty := by
    obtain ⟨R, hR, h2⟩ := hnl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hR
    obtain ⟨ρ, hρ⟩ := hexroot _ hR
    exact ⟨⟨ρ, hroot _ hR ρ hρ⟩, (mem_NL _).2 ⟨i, hi, by rwa [hgetD i hi], by rwa [hgetD i hi]⟩⟩
  obtain ⟨q, hq⟩ := (Submodule.span K S).exists_isCompl
  set p : Om →ₗ[K] Om := (Submodule.span K S).subtype ∘ₗ (Submodule.span K S).projectionOnto q hq
  have hp1 : ∀ y, p y ∈ Submodule.span K S := fun y => ((Submodule.span K S).projectionOnto q hq y).2
  have hp2 : ∀ v ∈ Submodule.span K S, p v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨v, hv⟩)
  have hper : ∀ i, ∃ c : List (Poly K), c.length = (Rs.getD i 0).natDegree ∧
      ((Rs.getD i 0).natDegree = 1 → ∀ x ∈ c, x = 0) ∧
      (i < Rs.length → ∀ ρ ∈ rootsZK Ck (Rs.getD i 0), ∀ v ∈ Submodule.span K S,
        psiAtK c (Rs.getD i 0).natDegree ρ (avgOverF K ρ (v : Ck)) =
          if h : 2 ≤ (Rs.getD i 0).natDegree ∧ ρ ∈ Om then
            (opA Om S NL hGS hrat hne (avgPK Om ⟨ρ, h.2⟩ v) : Ck) else 0) := by
    intro i
    by_cases hi : i < Rs.length ∧ 2 ≤ (Rs.getD i 0).natDegree
    · obtain ⟨hi, h2⟩ := hi
      have hR := hRs _ (hmemi i hi)
      obtain ⟨ρ0, hρ0⟩ := hexroot _ (hmemi i hi)
      set ρi : Om := ⟨ρ0, hroot _ (hmemi i hi) ρ0 hρ0⟩
      obtain ⟨c, hcl, hc⟩ := exists_coeffs Om S NL hGS hGNL hrat hne p hp1 _ hR.1 hR.2 ρi hρ0
      refine ⟨c, hcl, fun h1 => by omega, fun _ ρ hρ v hv => ?_⟩
      have hρΩ := hroot _ (hmemi i hi) ρ hρ
      rw [dite_eq_left_of_eq_true (eq_true ⟨h2, hρΩ⟩)]
      have hmin : minpoly K (⟨ρ, hρΩ⟩ : Om) = minpoly K ρi := by
        rw [← minpoly.algHom_eq Om.val Subtype.val_injective,
          ← minpoly.algHom_eq Om.val Subtype.val_injective ρi]
        exact (minpoly_rootsZK _ hR.1 hR.2 ρ hρ).trans (minpoly_rootsZK _ hR.1 hR.2 ρ0 hρ0).symm
      obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit Om).1 hmin
      have hg' : g ρi = ⟨ρ, hρΩ⟩ := hg
      have := psiAt_conj Om S NL hGS hGNL hrat hne p hp1 hp2 _ hR.1 hR.2 ρi hρ0 c hc g v hv
      rw [hg'] at this
      exact this
    · refine ⟨List.replicate (Rs.getD i 0).natDegree 0, by simp,
        fun _ x hx => (List.mem_replicate.1 hx).2, fun hi' ρ _ v _ => ?_⟩
      rw [dite_eq_right_of_eq_false (eq_false fun h => hi ⟨hi', h.1⟩)]
      unfold psiAtK
      refine Finset.sum_eq_zero fun k hk => ?_
      have h0 : (List.replicate (Rs.getD i 0).natDegree (0 : (Poly K))).getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
      rw [h0]
      simp [cvalK]
  choose cf hcf using hper
  have hcs : ∀ i < Rs.length, ((List.range Rs.length).map cf).getD i [] = cf i := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
  refine ⟨(List.range Rs.length).map cf, by simp, fun i hi => by rw [hcs i hi]; exact (hcf i).1,
    fun i hi h1 => by rw [hcs i hi]; exact (hcf i).2.1 h1, fun v hv => ?_⟩
  have himg : (Om.val : Om → Ck) '' S = ⋃ R ∈ Rs, (rootsZK Ck R : Set Ck) := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      simp only [Set.mem_iUnion, Finset.mem_coe] at hw
      obtain ⟨R, hR, hwR⟩ := hw
      exact ⟨⟨w, hroot R hR w hwR⟩, by simpa [S] using ⟨R, hR, hwR⟩, rfl⟩
  rw [← himg] at hv
  have hv2 : v ∈ (Submodule.span K S).map Om.val.toLinearMap := by rw [Submodule.map_span]; exact hv
  obtain ⟨v', hv', rfl⟩ := Submodule.mem_map.1 hv2
  change reconEK Rs _ (v' : Ck) = (v' : Ck)
  unfold reconEK
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ρ hρ => by
    rw [hcs i (Finset.mem_range.1 hi), (hcf i).2.2 (Finset.mem_range.1 hi) ρ hρ v' hv']]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Rs.length)
    (fun i => 2 ≤ (Rs.getD i 0).natDegree)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun i => ¬ 2 ≤ (Rs.getD i 0).natDegree) _)
    fun i hi => Finset.sum_eq_zero fun ρ _ => dite_eq_right_of_eq_false (eq_false fun h => (Finset.mem_filter.1 hi).2 h.1), add_zero]
  have hinner : ∀ i ∈ NI, (∑ ρ ∈ rootsZK Ck (Rs.getD i 0),
      if h : 2 ≤ (Rs.getD i 0).natDegree ∧ ρ ∈ Om then
        (opA Om S NL hGS hrat hne (avgPK Om ⟨ρ, h.2⟩ v') : Ck) else 0) =
      ∑ x ∈ tt i, (opA Om S NL hGS hrat hne (avgPK Om x v') : Ck) := by
    intro i hi
    obtain ⟨hi, h2⟩ := Finset.mem_filter.1 hi
    have hi' := Finset.mem_range.1 hi
    rw [← Finset.sum_subtype_of_mem (fun ρ => if h : 2 ≤ (Rs.getD i 0).natDegree ∧ ρ ∈ Om then
        (opA Om S NL hGS hrat hne (avgPK Om ⟨ρ, h.2⟩ v') : Ck) else 0) (p := (· ∈ Om))
        fun ρ hρ => hroot _ (hmemi i hi') ρ hρ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dite_eq_left_of_eq_true (eq_true ⟨h2, x.2⟩)]
  have hdisj : (NI : Set ℕ).PairwiseDisjoint tt := by
    intro i hi j hj hij
    simp only [NI, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [tt, Finset.mem_subtype] at hxi hxj
    have hRi := hRs _ (hmemi i hi.1)
    have hRj := hRs _ (hmemi j hj.1)
    have hne' : Rs.getD i 0 ≠ Rs.getD j 0 := by
      rw [hgetD i hi.1, hgetD j hj.1]; exact fun h => hij ((hnd.getElem_inj_iff).1 h)
    exact Finset.disjoint_left.1 (rootsZK_disjoint ⟨by rw [CPolynomial.leadingCoeff_toPoly]; exact hRi.1, hRi.2⟩
      ⟨by rw [CPolynomial.leadingCoeff_toPoly]; exact hRj.1, hRj.2⟩ hne') hxi hxj
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion hdisj]
  have hsum := congrArg Om.val (sum_opA_avgP Om S NL hGS hrat hne v' hv')
  rw [map_sum] at hsum
  exact hsum

end Assemble

end Risch.GK.M2
