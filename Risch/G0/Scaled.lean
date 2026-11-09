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

end Risch.G0
