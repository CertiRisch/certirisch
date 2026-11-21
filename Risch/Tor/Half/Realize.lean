import Risch.Tor.Half.Arith

/-!
# ADR 0020 milestone 2 (route S): U14 (`halve_realization`) and U15 (`checkHalf_not_elementary`)

U14: for a checked halving, `B = C⟮x², x·y⟯ ⊆ Scaled L (2x)⁻¹` is `D`-stable and is a realization
of the computed cubic (`x̃ = x²`, `ỹ = x·y`), whose source value is `(2x)⁻¹` times the quartic's;
and `Scaled L (2x)⁻¹ = B⟮x⟯` with `x` algebraic over `B`. ADR 0016's `toB` is the template; the
identities are `Arith.lean`'s. U15 (the draft's proof): U14, the library's change of generator
(`Risch.ChangeGen.changeGen_adjoin_algebraic`) and milestone 1's `checkTor_not_elementary`.
Statement texts: Appendix C (signed off as draft v2b, 2026-11-21), verbatim.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

local notation "X" => Lvl.x 0

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Bookkeeping

variable {inp : HypInput} (R : HypRealization inp C L)

lemma of_ev_sq_mem_Bh (g : Lvl 0) : (Scaled.of (R.ev (sqHom g)) : Scaled L (sH R)) ∈ Bh R :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩)

lemma of_xy_mem_Bh : (Scaled.of (R.ev X * R.y) : Scaled L (sH R)) ∈ Bh R :=
  IntermediateField.subset_adjoin _ _ (Or.inr rfl)

/-- `B = C⟮x², x·y⟯` is closed under the scaled derivation `(2x)⁻¹·D`. The zero derivation on `C`
is local to this proof (as in ADR 0016's `Bf_deriv`). -/
lemma Bh_deriv (hh : checkHalve inp = true) : ∀ z ∈ Bh R, z′ ∈ Bh R := by
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C (Scaled L (sH R)) := ⟨fun c => Scaled.val_injective _ (by
    change sH R * (algebraMap C L c)′ = algebraMap C L 0
    rw [R.const, map_zero, mul_zero])⟩
  apply adjoin_deriv_mem
  rintro s (⟨g, rfl⟩ | hs)
  · have e : (Scaled.of (R.ev (sqHom g)) : Scaled L (sH R))′ = Scaled.of (R.ev (sqHom (D0 g))) :=
      Scaled.val_injective _ (by rw [Scaled.val_deriv]; exact halve_stable_g R g)
    rw [e]; exact of_ev_sq_mem_Bh R _
  · rw [Set.mem_singleton_iff.mp hs]
    have e : (Scaled.of (R.ev X * R.y) : Scaled L (sH R))′ =
        Scaled.of (R.ev (sqHom (D0 (halve inp).P / (2 * (halve inp).P)))) *
          Scaled.of (R.ev X * R.y) :=
      Scaled.val_injective _ (by rw [Scaled.val_deriv, Scaled.val_mul]; exact halve_stable_xy hh R)
    rw [e]; exact mul_mem (of_ev_sq_mem_Bh R _) (of_xy_mem_Bh R)

/-- `B` as a realization of the computed cubic `halve inp` (`x̃ = x²`, `ỹ = x·y`). -/
noncomputable def toBh (hh : checkHalve inp = true) :
    letI := restrictDifferential (Bh R) (Bh_deriv R hh)
    HypRealization (halve inp) C (Bh R) :=
  letI := restrictDifferential (Bh R) (Bh_deriv R hh)
  { ev := ((Scaled.ringEquiv (sH R)).symm.toRingHom.comp (R.ev.comp sqHom)).codRestrict (Bh R)
      (fun g => of_ev_sq_mem_Bh R g)
    y := ⟨Scaled.of (R.ev X * R.y), of_xy_mem_Bh R⟩
    x_deriv := Subtype.ext (by
      rw [coe_restrictDifferential_deriv]
      exact Scaled.val_injective _ (by
        rw [Scaled.val_deriv]; exact halve_xderiv_arith R))
    rad := Subtype.ext (by
      rw [SubmonoidClass.coe_pow]
      apply Scaled.val_injective
      rw [← Scaled.ringEquiv_apply, map_pow, Scaled.ringEquiv_apply]
      exact halve_rad_arith hh R)
    const := fun c => Subtype.ext (by
      rw [coe_restrictDifferential_deriv]
      exact Scaled.val_injective _ (by
        change sH R * (algebraMap C L c)′ = 0
        rw [R.const, mul_zero]))
    constants := fun z hz => by
      have hz' : (z : Scaled L (sH R))′ = 0 := by
        rw [← coe_restrictDifferential_deriv (Bh R) (Bh_deriv R hh), hz]; rfl
      have hv : ((z : Scaled L (sH R)).val)′ = 0 := by
        have := congrArg Scaled.val hz'
        rw [Scaled.val_deriv, Scaled.val_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (sH_ne_zero R)
      obtain ⟨c, hc⟩ := R.constants _ hv
      exact ⟨c, Subtype.ext (Scaled.val_injective _ hc)⟩
    gen := by
      rw [eq_top_iff]; intro w _
      set ev' := ((Scaled.ringEquiv (sH R)).symm.toRingHom.comp (R.ev.comp sqHom)).codRestrict
        (Bh R) (fun g => of_ev_sq_mem_Bh R g)
      have hS : (Bh R).val '' (Set.range ev' ∪ {⟨Scaled.of (R.ev X * R.y), of_xy_mem_Bh R⟩}) =
          Set.range (fun g => (Scaled.of (R.ev (sqHom g)) : Scaled L (sH R))) ∪
            {Scaled.of (R.ev X * R.y)} := by
        rw [Set.image_union, Set.image_singleton, ← Set.range_comp]; rfl
      have hw : (w : Scaled L (sH R)) ∈ (IntermediateField.adjoin C (Set.range ev' ∪
          {⟨Scaled.of (R.ev X * R.y), of_xy_mem_Bh R⟩})).map (Bh R).val := by
        rw [IntermediateField.adjoin_map, hS]; exact w.2
      obtain ⟨a, ha, haw⟩ := (IntermediateField.mem_map _).mp hw
      rwa [show a = w from Subtype.ext haw] at ha }

/-- The source value of `toBh` is `(2x)⁻¹` times the quartic's. -/
lemma toBh_srcVal (hh : checkHalve inp = true) :
    letI := restrictDifferential (Bh R) (Bh_deriv R hh)
    (((toBh R hh).srcVal : Bh R) : Scaled L (sH R)) = Scaled.of (sH R * R.srcVal) := by
  let _ := restrictDifferential (Bh R) (Bh_deriv R hh)
  apply Scaled.val_injective
  let φ : Bh R →+* L := (Scaled.ringEquiv (sH R)).toRingHom.comp (Bh R).val.toRingHom
  change φ (toBh R hh).srcVal = sH R * R.srcVal
  rw [HypRealization.srcVal, XYExpr.eval_map]
  have h0 : (φ ∘ fun _ : ℕ => (0 : Bh R)) = fun _ => 0 := by funext; simp
  rw [h0, ← halve_srcVal_arith hh R]
  rfl

/-- `x` is algebraic over `B` (a root of `T² − x²`, with `x² ∈ B`). -/
lemma isAlgebraic_x_Bh :
    IsAlgebraic (Bh R) (Scaled.of (R.ev X) : Scaled L (sH R)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨Scaled.of (R.ev (sqHom X)), of_ev_sq_mem_Bh R X⟩,
    Polynomial.X_pow_sub_C_ne_zero two_pos _, ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
  apply Scaled.val_injective
  rw [← Scaled.ringEquiv_apply, map_pow, Scaled.ringEquiv_apply]
  change R.ev X ^ 2 = R.ev (sqHom X)
  rw [sqHom_x, map_pow]

/-- `Scaled L s = B⟮x⟯`: `L` is generated over `C` by `ev(ℚ(x))` and `y`, and `ev g` lies in every
subfield containing `x` (`Risch.Route.ev_mem`), while `y = (x·y)/x`. -/
lemma adjoin_x_Bh_eq_top :
    IntermediateField.adjoin (Bh R) {(Scaled.of (R.ev X) : Scaled L (sH R))} = ⊤ := by
  set t : Scaled L (sH R) := Scaled.of (R.ev X)
  set K := IntermediateField.adjoin (Bh R) {t}
  let φ : L →+* Scaled L (sH R) := (Scaled.ringEquiv (sH R)).symm.toRingHom
  let F : Subfield L := (K.restrictScalars C).toSubfield.comap φ
  have ht : t ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hB : ∀ a ∈ Bh R, a ∈ K := fun a ha =>
    IntermediateField.algebraMap_mem K (⟨a, ha⟩ : Bh R)
  have hx : R.ev X ∈ F := ht
  have hev : ∀ g, R.ev g ∈ F := Risch.Route.ev_mem R.ev F hx
  have hy : R.y ∈ F := by
    have hxy : φ (R.ev X * R.y) ∈ K := hB _ (of_xy_mem_Bh R)
    have hne : R.ev X ≠ 0 := ev_x_ne_zero R
    show φ R.y ∈ K
    have : φ R.y = φ (R.ev X * R.y) * t⁻¹ := by
      apply Scaled.val_injective
      change R.y = (R.ev X * R.y) * (R.ev X)⁻¹
      field_simp
    rw [this]; exact mul_mem hxy (inv_mem ht)
  have hC : ∀ c : C, algebraMap C L c ∈ F := fun c =>
    (K.restrictScalars C).algebraMap_mem c
  have hle : (IntermediateField.adjoin C (Set.range R.ev ∪ {R.y})).toSubfield ≤ F := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro w (⟨c, rfl⟩ | ⟨g, rfl⟩ | hw)
    · exact hC c
    · exact hev g
    · rw [Set.mem_singleton_iff.mp hw]; exact hy
  rw [eq_top_iff]
  intro z _
  have hz : z.val ∈ F := hle (by rw [R.gen]; trivial)
  exact hz

end Bookkeeping

/-- **U14 (the cubic's realization).** For a checked halving, `B = C⟮x², x·y⟯ ⊆ Scaled L (2x)⁻¹`
is `D`-stable and is a realization of the computed cubic `halve inp` (`x̃ = x²`, `ỹ = x·y`), whose
source value is `(2x)⁻¹` times the quartic's; and `Scaled L (2x)⁻¹ = B⟮x⟯` with `x` algebraic
over `B`. -/
theorem halve_realization {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    ∃ hB : ∀ z ∈ (Bh R), z′ ∈ (Bh R),
      letI := restrictDifferential (Bh R) hB
      ∃ R' : HypRealization (halve inp) C (Bh R),
        ((R'.srcVal : (Bh R)) : Scaled L (sH R)) = Scaled.of ((sH R) * R.srcVal) ∧
        IsAlgebraic (Bh R) (Scaled.of (R.ev X) : Scaled L (sH R)) ∧
        IntermediateField.adjoin (Bh R) {(Scaled.of (R.ev X) : Scaled L (sH R))} = ⊤ := by
  refine ⟨Bh_deriv R hh, ?_⟩
  let _ := restrictDifferential (Bh R) (Bh_deriv R hh)
  exact ⟨toBh R hh, toBh_srcVal R hh, isAlgebraic_x_Bh R, adjoin_x_Bh_eq_top R⟩

/-- **U15.** A checked halved certificate excludes an elementary integral of the quartic's source
(any constants), in every realization: U14, U13 (`changeGen_tower` with the one-step tower `[x]`
over `Bh R`: `Risch.ChangeGen.changeGen_adjoin_algebraic`), then milestone 1's
`checkTor_not_elementary` on the cubic's realization. (The draft, v2, proved it from U14 before U14
was proved, as a check that U14's conclusion is what U15 needs; this is that proof.) -/
theorem checkHalf_not_elementary {inp : HypInput} {c : TorHCert} (h : checkHalf inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro he
  simp only [checkHalf, Bool.and_eq_true] at h
  obtain ⟨⟨-, hh⟩, ht⟩ := h
  obtain ⟨hB, R', hsrc, halg, htop⟩ := halve_realization hh R
  let _ := restrictDifferential (Bh R) hB
  have hx : R.ev X ≠ 0 := by
    intro h0
    have := R.x_deriv
    rw [h0] at this
    simp at this
  have h2 : (2 : L) ≠ 0 := by
    intro h0
    apply (two_ne_zero : (2 : C) ≠ 0)
    apply (algebraMap C L).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hs : sH R ≠ 0 := inv_ne_zero (mul_ne_zero h2 hx)
  exact checkTor_not_elementary ht R'
    (Risch.ChangeGen.changeGen_adjoin_algebraic hs (Bh R) hB halg htop R'.srcVal hsrc he)

end Risch.Tor
