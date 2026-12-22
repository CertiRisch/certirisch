import Risch.GK.Defs

/-!
# ADR 0065 field-generic class C, stage 1: S-K0 (`holds_ofK`, `completeOn2_of_K`) and S-K0b (`sound_hom`)

Statements verbatim from the signed draft v1 (ADR 0065 §28.49): the signed ℚ specification is the generic one's
instance at `ℚ` through the field-wise conversions (`holds_ofK`: the one non-definitional correspondence), the transfer
`completeOn2_of_K`, and soundness for the algebras a ring hom `κ : K₀ →+* Ck` induces (analytic's request).
-/

set_option autoImplicit false
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open scoped Differential

namespace Risch.AlgCK

universe u
variable {K₀ : Type} [Field K₀]

theorem holds_ofK {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : AlgResult2K ℚ (toK inp)) :
    (ofK r).Holds R ↔ r.Holds (toKR R) := by
  cases r with
  | notElementary => exact Iff.rfl
  | refused w => exact Iff.rfl
  | integral a =>
    have hb : ∀ b : Poly ℚ × List (Poly ℚ × AEltK ℚ),
        blockVal R (b.1, b.2.map fun cu => (cu.1, ofKE cu.2)) = blockValK (toKR R) b := by
      intro b; simp only [blockVal, blockValK, List.map_map]; rfl
    simp only [ofK, ofKA, AlgResult2.Holds, AlgResult2K.Holds, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, List.map_map, Function.comp_def, hb]
    exact Iff.rfl

-- (2) the transfer
theorem completeOn2_of_K (run : (inp : AlgInput) → AlgResult2 inp)
    (runK : (inp : AlgInputK ℚ) → AlgResult2K ℚ inp) (h : ∀ inp, run inp = ofK (runK (toK inp)))
    (S : AlgInput → Prop) (hc : CompleteOn2K ℚ (fun i => S ⟨i.C, i.num, i.den⟩) runK) : CompleteOn2 S run := by
  refine ⟨fun inp Ck L _ _ _ _ _ _ _ R => ?_, fun inp hv hs why => ?_, fun inp hv => ?_, fun inp why hr => ?_⟩
  · rw [h, holds_ofK]; exact hc.sound (toK inp) Ck L (toKR R)
  · rw [h]; intro he
    cases hr : runK (toK inp) with
    | refused w => exact hc.total (toK inp) hv hs w hr
    | integral a => rw [hr] at he; cases he
    | notElementary => rw [hr] at he; cases he
  · obtain ⟨w, hw⟩ := hc.refused_of_invalid (toK inp) hv
    exact ⟨w, by rw [h, hw]; rfl⟩
  · rw [h] at hr
    cases hk : runK (toK inp) with
    | refused w =>
      rw [hk] at hr; cases hr
      have := hc.refused_meaning _ _ hk
      cases why <;> exact this
    | integral a => rw [hk] at hr; cases hr
    | notElementary => rw [hk] at hr; cases hr

/-- **S-K0b (`sound_hom`; analytic's request).** Soundness for the algebras a ring hom `κ : K₀ →+* Ck` induces. -/
theorem CompleteOn2K.sound_hom {S : AlgInputK K₀ → Prop} {run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp}
    (hc : CompleteOn2K K₀ S run) (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (κ : K₀ →+* Ck) :
    letI : Algebra K₀ Ck := κ.toAlgebra
    letI : Algebra K₀ L := ((algebraMap Ck L).comp κ).toAlgebra
    ∀ R : AlgRealK inp Ck L, (run inp).Holds R := by
  let _ : Algebra K₀ Ck := κ.toAlgebra
  let _ : Algebra K₀ L := ((algebraMap Ck L).comp κ).toAlgebra
  have : IsScalarTower K₀ Ck L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact fun R => hc.sound inp Ck L R

end Risch.AlgCK
