import Risch.TB.NL.LogExt

/-!
# ADR 0063 step 2: the realization's target field

The empty-ledger walk realizes the descended tower in a differential field `L` containing the germs
`M z₀` (`Tgt`): an injective differential embedding `ι`, and `L`'s constants are `ℂ`. A witness
generator `log u` whose piece has no logarithm in `L` is realized in the primitive extension
`L(t)`, `t′ = f′/f`, which has no new constants (`Tgt.ext`, Bronstein Thm 5.1.1 through
`modelNoNewConstants_of_primitive`). So every piece has a logarithm in some target (`Tgt.log`).
-/

open Polynomial
open scoped Differential

namespace Risch.TB.NL

open Risch Risch.Analytic

/-- **A realization target over `M z₀`.** -/
structure Tgt (z₀ : ℂ) where
  L : Type
  [fld : Field L]
  [dif : Differential L]
  [chz : CharZero L]
  ι : M z₀ →+* L
  hιD : ∀ a, ι (a′) = (ι a)′
  hcon : ∀ y : L, y′ = 0 → ∃ c : ℂ, y = ι (algebraMap ℂ (M z₀) c)

attribute [instance] Tgt.fld Tgt.dif Tgt.chz

variable {z₀ : ℂ}

/-- The germs themselves. -/
noncomputable def Tgt.base (z₀ : ℂ) : Tgt z₀ where
  L := M z₀
  ι := RingHom.id _
  hιD _ := rfl
  hcon y hy := by
    obtain ⟨c, hc⟩ := constants (𝕜 := ℂ) z₀ y hy
    exact ⟨c, hc.symm⟩

/-- **The primitive extension** `L(t)`, `t′ = a`, when `a` is not a derivative in `L`. -/
noncomputable def Tgt.ext (T : Tgt z₀) (a : T.L) (ha : ∀ v : T.L, v′ ≠ a) : Tgt z₀ where
  L := MonomialExt T.L (C a)
  ι := (algebraMap T.L (MonomialExt T.L (C a))).comp T.ι
  hιD x := by
    rw [RingHom.comp_apply, RingHom.comp_apply, T.hιD, DifferentialAlgebra.deriv_algebraMap]
  hcon y hy := by
    have hnc : ModelNoNewConstants (C a) := modelNoNewConstants_of_primitive a ha
    obtain ⟨m, rfl⟩ := hnc y hy
    have hm : m′ = 0 := by
      have hy' : (algebraMap T.L (MonomialExt T.L (C a)) m)′ = 0 := hy
      rw [DifferentialAlgebra.deriv_algebraMap] at hy'
      exact (algebraMap T.L (MonomialExt T.L (C a))).injective (by rw [hy', map_zero])
    obtain ⟨c, hc⟩ := T.hcon m hm
    exact ⟨c, by rw [hc]; rfl⟩

/-- The embedding of the old target into the extension. -/
noncomputable def Tgt.extMap (T : Tgt z₀) (a : T.L) (ha : ∀ v : T.L, v′ ≠ a) :
    T.L →+* (T.ext a ha).L :=
  algebraMap T.L (MonomialExt T.L (C a))

theorem Tgt.extMap_deriv (T : Tgt z₀) (a : T.L) (ha : ∀ v : T.L, v′ ≠ a) (x : T.L) :
    T.extMap a ha (x′) = (T.extMap a ha x)′ := by
  show algebraMap T.L (MonomialExt T.L (C a)) (x′) = (algebraMap T.L (MonomialExt T.L (C a)) x)′
  exact (DifferentialAlgebra.deriv_algebraMap x).symm

theorem Tgt.extMap_ι (T : Tgt z₀) (a : T.L) (ha : ∀ v : T.L, v′ ≠ a) (x : M z₀) :
    T.extMap a ha (T.ι x) = (T.ext a ha).ι x := rfl

/-- **Every element has a primitive in some extension target**: either in `L` itself, or `t` in
`L(t)`. The new target maps `L` in differentially and compatibly with `ι`. -/
theorem Tgt.exists_prim (T : Tgt z₀) (a : T.L) :
    ∃ (T' : Tgt z₀) (j : T.L →+* T'.L) (y : T'.L), (∀ x, j (x′) = (j x)′) ∧
      (∀ x, j (T.ι x) = T'.ι x) ∧ y′ = j a := by
  by_cases h : ∃ v : T.L, v′ = a
  · obtain ⟨v, hv⟩ := h
    exact ⟨T, RingHom.id _, v, fun _ => rfl, fun _ => rfl, hv⟩
  · push Not at h
    refine ⟨T.ext a h, T.extMap a h, (MonomialExt.t : MonomialExt T.L (C a)), T.extMap_deriv a h,
      T.extMap_ι a h, ?_⟩
    show (MonomialExt.t : MonomialExt T.L (C a))′ = algebraMap T.L (MonomialExt T.L (C a)) a
    rw [MonomialExt.deriv_t, aeval_C]

end Risch.TB.NL
