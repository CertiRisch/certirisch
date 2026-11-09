import Risch.DifferentialAlgebra.Elementary

/-!
# G0-Q: the scaled derivation (ADR 0009, D7 and G2; stage S1)

`Scaled L w` is `L` with the derivation `w · D` (D7, signed off 2026-11-08 as at `7038316`). It is a
one-field structure, not a type synonym, so a `Scaled` value is never an `L`.

**G2** (`hasElementaryIntegral_scale_iff`): for `w ≠ 0`, `f` has an elementary integral in `F`
iff `w·f` has one in `Scaled F w`; with and without new constants. Proved from a transport lemma
(`hasElementaryIntegral_transport`): a ring isomorphism `e : F ≃+* F'` under which the derivation
of `F'` is `e ∘ (w·D) ∘ e⁻¹` carries elementary integrals of `f` to elementary integrals of
`e (w·f)`. The extension is transported the same way: `M ↦ Scaled M w`, with each
`IsElementaryOver` disjunct carried across (`IsElementaryOver.transport`).
-/

universe u

namespace Risch.G0

open scoped Differential

/-- **D7. The scaled derivation** (needs sign-off: a `Differential` instance). `Scaled L w` is
`L` with the derivation `w · D`. **A one-field structure**, not a type synonym: a `Scaled` value is
never an `L`, so no statement can silently use `L`'s derivation on it (review F3; the misuse is a
type error, pinned in the tests). Instances and the derivation's laws are proved. -/
structure Scaled (L : Type u) (w : L) where
  of ::
  val : L

namespace Scaled
variable {L : Type u} (w : L)
def equiv : Scaled L w ≃ L := ⟨val, of, fun _ => rfl, fun _ => rfl⟩
instance [Field L] : Field (Scaled L w) := (equiv w).field
def ringEquiv [Field L] : Scaled L w ≃+* L := (equiv w).ringEquiv
@[simp] lemma ringEquiv_apply [Field L] (a : Scaled L w) : ringEquiv w a = a.val := rfl
@[simp] lemma ringEquiv_symm_apply [Field L] (a : L) : (ringEquiv w).symm a = of a := rfl
lemma val_injective : Function.Injective (val : Scaled L w → L) := (equiv w).injective
@[simp] lemma val_add [Field L] (a b : Scaled L w) : (a + b).val = a.val + b.val := rfl
@[simp] lemma val_mul [Field L] (a b : Scaled L w) : (a * b).val = a.val * b.val := rfl
@[simp] lemma val_one [Field L] : (1 : Scaled L w).val = 1 := rfl
@[simp] lemma val_zero [Field L] : (0 : Scaled L w).val = 0 := rfl
@[simp] lemma val_zsmul [Field L] (r : ℤ) (a : Scaled L w) : (r • a).val = r • a.val :=
  map_zsmul (ringEquiv w) r a
@[simp] lemma val_smul_scaled [Field L] (a b : Scaled L w) : (a • b).val = a.val * b.val := rfl

/-- **D7.** The scaled derivation `w · D`, on the wrapper. -/
instance [Field L] [Differential L] : Differential (Scaled L w) where
  deriv :=
  { toFun := fun a => of (w * a.val′)
    map_add' := fun a b => val_injective w (by simp [mul_add])
    map_smul' := fun r a => val_injective w (by
      change w * (r • a).val′ = (r • of (w * a.val′) : Scaled L w).val
      rw [val_zsmul, val_zsmul, Derivation.map_smul, mul_smul_comm])
    map_one_eq_zero' := val_injective w (by simp)
    leibniz' := fun a b => val_injective w (by simp; ring) }

@[simp] lemma val_deriv [Field L] [Differential L] (a : Scaled L w) : (a′).val = w * a.val′ := rfl
/-- **D7.** The algebra structure of `Scaled L w` over any `C` that `L` is an algebra over
(through `ringEquiv`; review R8: hypotheses explicit, nothing else assumed). There is no
`CharZero (Scaled L w)` instance, so Mathlib's `Algebra ℚ` on division rings of characteristic 0
does not also apply: no diamond at `C = ℚ`. -/
noncomputable instance instAlgebra {C : Type u} [Field C] [Field L] [Algebra C L] :
    Algebra C (Scaled L w) :=
  ((ringEquiv w).symm.toRingHom.comp (algebraMap C L)).toAlgebra

end Scaled

/-! ## Transport of elementary towers along a ring isomorphism with a scaled derivation -/

section Transport

variable {F F' M M' : Type*} [Field F] [Field F'] [Field M] [Field M'] [Algebra F M]
  [Algebra F' M'] (eF : F ≃+* F') (eM : M ≃+* M')
  (hcomm : ∀ a : F, eM (algebraMap F M a) = algebraMap F' M' (eF a))

include hcomm in
/-- `adjoin` commutes with the isomorphism. -/
lemma adjoin_image (S : Set M) :
    ((IntermediateField.adjoin F' (eM '' S) : IntermediateField F' M') : Set M') =
      eM '' (IntermediateField.adjoin F S : Set M) := by
  have h1 : (IntermediateField.adjoin F S).toSubfield.map eM.toRingHom =
      (IntermediateField.adjoin F' (eM '' S)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
      RingHom.map_field_closure, Set.image_union]
    congr 2
    ext z
    simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨eF a, (hcomm a).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨eF.symm b, rfl⟩, by rw [hcomm, RingEquiv.apply_symm_apply]⟩
  have h2 := congrArg (fun K : Subfield M' => (K : Set M')) h1
  simp only [Subfield.coe_map] at h2
  exact h2.symm

variable [Differential M] [Differential M'] (w : M) (hw : w ≠ 0)
  (hD : ∀ z : M, eM (w * z′) = (eM z)′)

include hcomm hD in
/-- One `IsElementaryOver` step, transported. -/
lemma IsElementaryOver.transport (S : Set M) {t : M}
    (ht : IsElementaryOver (IntermediateField.adjoin F S) t) :
    IsElementaryOver (IntermediateField.adjoin F' (eM '' S)) (eM t) := by
  have hset := adjoin_image eF eM hcomm S
  -- the restriction of `eM`
  have hmem : ∀ k : IntermediateField.adjoin F S,
      eM k ∈ (IntermediateField.adjoin F' (eM '' S) : Set M') := by
    intro k; rw [hset]; exact ⟨k, k.2, rfl⟩
  let φ : IntermediateField.adjoin F S →+* IntermediateField.adjoin F' (eM '' S) :=
    { toFun := fun k => ⟨eM k, hmem k⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hφ : ∀ k, ((φ k : IntermediateField.adjoin F' (eM '' S)) : M') = eM k := fun _ => rfl
  have hlog : ∀ z : M, eM (w * Differential.logDeriv z) = Differential.logDeriv (eM z) := by
    intro z
    simp only [Differential.logDeriv, ← hD, map_mul, map_div₀]
    ring
  rcases ht with halg | ⟨u, hu, htu⟩ | ⟨ht0, u, htu⟩
  · left
    obtain ⟨p, hp, hpt⟩ := halg
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at *
    have : (algebraMap (IntermediateField.adjoin F' (eM '' S)) M').comp φ =
        eM.toRingHom.comp (algebraMap (IntermediateField.adjoin F S) M) := by
      ext k; rfl
    rw [this, show eM t = eM.toRingHom t from rfl, ← Polynomial.hom_eval₂, hpt, map_zero]
  · right; left
    refine ⟨φ u, fun h => hu ?_, ?_⟩
    · have := congrArg (fun k : IntermediateField.adjoin F' (eM '' S) => (k : M')) h
      simp only [hφ, ZeroMemClass.coe_zero, map_eq_zero_iff _ eM.injective] at this
      exact Subtype.ext this
    · rw [hφ, ← hlog, ← hD, htu]
  · right; right
    refine ⟨(map_ne_zero_iff _ eM.injective).mpr ht0, φ u, ?_⟩
    rw [hφ, ← hlog, htu, hD]

include hcomm hD in
/-- An elementary tower, transported. -/
def ElementaryTower.transport (E : ElementaryTower F M) : ElementaryTower F' M' where
  n := E.n
  gen := fun i => eM (E.gen i)
  elementary := fun i => by
    have := IsElementaryOver.transport eF eM hcomm w hD (E.gen '' Set.Iio i) (E.elementary i)
    rwa [← Set.image_comp] at this
  top := by
    have h := adjoin_image eF eM hcomm (Set.range E.gen)
    rw [E.top] at h
    change IntermediateField.adjoin F' (Set.range (eM ∘ E.gen)) = ⊤
    rw [Set.range_comp]
    apply SetLike.coe_injective
    rw [h]
    simp [eM.surjective.range_eq]

end Transport


/-! ## Elementary integrals, transported; G2 -/

section HasElementaryIntegral

variable {F F' : Type u} [Field F] [Field F'] [Differential F] [Differential F']
  (eF : F ≃+* F') {w : F} (hw : w ≠ 0) (hD : ∀ a : F, eF (w * a′) = (eF a)′)

include hw hD in
/-- **Transport.** If the derivation of `F'` is `e ∘ (w·D) ∘ e⁻¹` (`w ≠ 0`), an elementary
integral of `f` over `F` gives one of `e (w·f)` over `F'`; with and without new constants. The
extension `M` becomes `Scaled M w`. -/
theorem hasElementaryIntegral_transport (f : F) :
    (HasElementaryIntegral F f → HasElementaryIntegral F' (eF (w * f))) ∧
    (HasElementaryIntegralAnyConstants F f →
      HasElementaryIntegralAnyConstants F' (eF (w * f))) := by
  -- the transported extension, shared by both parts
  have key : ∀ (M : Type u) [Field M] [Differential M] [Algebra F M] [DifferentialAlgebra F M],
      ElementaryTower F M → ∀ g : M, g′ = algebraMap F M f →
      ∃ (_ : Algebra F' (Scaled M (algebraMap F M w)))
        (_ : DifferentialAlgebra F' (Scaled M (algebraMap F M w))),
        Nonempty (ElementaryTower F' (Scaled M (algebraMap F M w))) ∧
        (∃ g' : Scaled M (algebraMap F M w), g'′ = algebraMap F' _ (eF (w * f))) ∧
        (Differential.ContainConstants F M →
          Differential.ContainConstants F' (Scaled M (algebraMap F M w))) := by
    intro M _ _ _ _ E g hg
    set w' := algebraMap F M w with hw'
    have hw'0 : w' ≠ 0 := (map_ne_zero_iff _ (algebraMap F M).injective).mpr hw
    let iA : Algebra F' (Scaled M w') :=
      ((Scaled.ringEquiv w').symm.toRingHom.comp
        ((algebraMap F M).comp eF.symm.toRingHom)).toAlgebra
    have hcomm : ∀ a : F, (Scaled.ringEquiv w').symm (algebraMap F M a) =
        algebraMap F' (Scaled M w') (eF a) := by
      intro a
      simp [iA, RingHom.algebraMap_toAlgebra]
    have hDM : ∀ z : M, (Scaled.ringEquiv w').symm (w' * z′) =
        ((Scaled.ringEquiv w').symm z)′ := fun _ => rfl
    have hDA : DifferentialAlgebra F' (Scaled M w') := by
      constructor
      intro b
      obtain ⟨a, rfl⟩ := eF.surjective b
      rw [← hcomm, ← hD, ← hcomm, ← hDM, DifferentialAlgebra.deriv_algebraMap, hw', ← map_mul]
    refine ⟨iA, hDA, ⟨ElementaryTower.transport eF _ hcomm w' hDM E⟩,
      ⟨Scaled.of g, ?_⟩, ?_⟩
    · rw [← hcomm, map_mul, ← hg]
      rfl
    · intro hC
      constructor
      intro z hz
      have hz' : z.val′ = 0 := by
        have := congrArg Scaled.val hz
        rw [Scaled.val_deriv, Scaled.val_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hw'0
      obtain ⟨a, ha⟩ := Differential.ContainConstants.mem_range_of_deriv_eq_zero (A := F) hz'
      exact ⟨eF a, by rw [← hcomm, ha]; rfl⟩
  constructor
  · rintro ⟨M, _, _, _, _, hC, ⟨E⟩, g, hg⟩
    obtain ⟨iA, hDA, hE, hg', hC'⟩ := key M E g hg
    exact ⟨_, inferInstance, inferInstance, iA, hDA, hC' hC, hE, hg'⟩
  · rintro ⟨M, _, _, _, _, ⟨E⟩, g, hg⟩
    obtain ⟨iA, hDA, hE, hg', -⟩ := key M E g hg
    exact ⟨_, inferInstance, inferInstance, iA, hDA, hE, hg'⟩

end HasElementaryIntegral

/-- **G2** (ADR 0009, signed off 2026-11-08): scaling the derivation by a unit. For `w ≠ 0`, `f`
has an elementary integral in `F` iff `w·f` has one in `Scaled F w`; with and without new
constants. -/
theorem hasElementaryIntegral_scale_iff {F : Type u} [Field F] [Differential F]
    {w : F} (hw : w ≠ 0) (f : F) :
    (HasElementaryIntegral F f ↔ HasElementaryIntegral (Scaled F w) (Scaled.of (w * f))) ∧
    (HasElementaryIntegralAnyConstants F f ↔
      HasElementaryIntegralAnyConstants (Scaled F w) (Scaled.of (w * f))) := by
  -- forward: `e = of`, the derivation of `Scaled F w` is `of ∘ (w·D) ∘ val`
  have fwd := hasElementaryIntegral_transport (Scaled.ringEquiv w).symm hw
    (fun _ => rfl) f
  -- backward: `e = val`, scale factor `of w⁻¹`
  have hw' : (Scaled.of w⁻¹ : Scaled F w) ≠ 0 := by
    intro h
    exact (inv_ne_zero hw) (congrArg Scaled.val h)
  have bwd := hasElementaryIntegral_transport (Scaled.ringEquiv w) hw'
    (fun a => by
      simp only [Scaled.ringEquiv_apply, Scaled.val_mul, Scaled.val_deriv]
      rw [← mul_assoc]
      change w⁻¹ * w * a.val′ = a.val′
      rw [inv_mul_cancel₀ hw, one_mul])
    (Scaled.of (w * f))
  have hf : (Scaled.ringEquiv w) (Scaled.of w⁻¹ * Scaled.of (w * f)) = f := by
    change w⁻¹ * (w * f) = f
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  rw [hf] at bwd
  exact ⟨⟨fwd.1, bwd.1⟩, ⟨fwd.2, bwd.2⟩⟩

end Risch.G0
