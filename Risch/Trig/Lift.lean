import Risch.Route.Run2Final

/-!
# Trig descent: realizations carried along a differential isomorphism (ADR 0022, stage S3
helpers)

A realization (ADR 0011's Hyp, ADR 0015's HypK, ADR 0012's G0K, ADR 0016's Sq) in a differential
field `K₁` gives one in `K₂` along a `C`-algebra isomorphism `φ` commuting with the derivations,
with the source value mapped by `φ` (`*.transport`). Used to read a realization in a `D`-stable
`K ⊆ F ⊆ M` as one in `K.map F.val ⊆ M` (`liftField`, `liftEquiv`).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Risch.Route
open scoped Differential

universe u

section Transport

variable {C K₁ K₂ : Type u} [Field C] [Field K₁] [Field K₂] [Differential K₁] [Differential K₂]
  [Algebra C K₁] [Algebra C K₂] (φ : K₁ ≃ₐ[C] K₂) (hφ : ∀ z, φ (z′) = (φ z)′)

include hφ in
lemma const_transport (h : ∀ c : C, (algebraMap C K₁ c)′ = 0) (c : C) :
    (algebraMap C K₂ c)′ = 0 := by
  rw [← φ.commutes, ← hφ, h, map_zero]

include hφ in
lemma constants_transport (h : ∀ z : K₁, z′ = 0 → z ∈ (algebraMap C K₁).range) (z : K₂)
    (hz : z′ = 0) : z ∈ (algebraMap C K₂).range := by
  obtain ⟨c, hc⟩ := h (φ.symm z) (by
    apply φ.injective
    rw [hφ, φ.apply_symm_apply, hz, map_zero])
  exact ⟨c, by rw [← φ.commutes, hc, φ.apply_symm_apply]⟩

omit [Differential K₁] [Differential K₂] in
lemma gen_transport {S : Set K₁} (h : IntermediateField.adjoin C S = ⊤) :
    IntermediateField.adjoin C (φ '' S) = ⊤ := by
  have := IntermediateField.adjoin_map C S φ.toAlgHom
  rw [h] at this
  apply top_le_iff.mp
  intro z _
  have hz : z ∈ IntermediateField.map φ.toAlgHom ⊤ := ⟨φ.symm z, trivial, φ.apply_symm_apply z⟩
  rw [this] at hz
  exact hz

include hφ in
lemma one_transport {x : K₁} (h : x′ = 1) : (φ x)′ = 1 := by rw [← hφ, h, map_one]

variable {inp : HypInput}

/-- A Hyp realization, carried along `φ`. -/
def hypTransport (R : HypRealization inp C K₁) : HypRealization inp C K₂ where
  ev := (φ : K₁ →+* K₂).comp R.ev
  y := φ R.y
  x_deriv := one_transport φ hφ R.x_deriv
  rad := by rw [RingHom.comp_apply, ← R.rad, map_pow]; rfl
  const := const_transport φ hφ R.const
  constants := constants_transport φ hφ R.constants
  gen := by
    have := gen_transport φ R.gen
    rwa [Set.image_union, Set.image_singleton, ← Set.range_comp] at this

lemma hypTransport_srcVal (R : HypRealization inp C K₁) :
    (hypTransport φ hφ R).srcVal = φ R.srcVal := by
  have := eval_map (φ : K₁ →+* K₂) (R.ev (Lvl.x 0)) R.y (fun _ => 0) inp.src
  simp only [map_zero] at this
  exact this

/-- A HypK realization, carried along `φ`. -/
def hypKTransport {F : Type} [Field F] [DecidableEq F] [CharZero F]
    (R : HypRealizationK F inp C K₁) : HypRealizationK F inp C K₂ :=
  { hypTransport φ hφ R.toHypRealization with
    evK := (φ : K₁ →+* K₂).comp R.evK
    agree := fun g => by
      change φ (R.evK _) = φ (R.ev g)
      rw [R.agree] }

lemma hypKTransport_srcVal {F : Type} [Field F] [DecidableEq F] [CharZero F]
    (R : HypRealizationK F inp C K₁) :
    (hypKTransport φ hφ R).srcVal = φ R.srcVal :=
  hypTransport_srcVal φ hφ R.toHypRealization

/-- A G0K realization, carried along `φ`. -/
def g0kTransport {F : Type} [Field F] [DecidableEq F] [CharZero F] {inp : G0KInput F}
    (R : OrigRealizationK inp C K₁) : OrigRealizationK inp C K₂ where
  ρ := (φ : K₁ →+* K₂).comp R.ρ
  ev := (φ : K₁ →+* K₂).comp R.ev
  y := φ R.y
  x_deriv := one_transport φ hφ R.x_deriv
  rad := by rw [RingHom.comp_apply, ← R.rad, map_pow]; rfl
  coord := by
    rw [RingHom.comp_apply, R.coord, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [map_mul, map_pow]
  agree := fun c => by
    change φ (R.ρ _) = φ (R.ev _)
    rw [R.agree]
  const := const_transport φ hφ R.const
  constants := constants_transport φ hφ R.constants
  gen := by
    have := gen_transport φ R.gen
    rwa [← Set.range_comp] at this

lemma g0kTransport_srcVal {F : Type} [Field F] [DecidableEq F] [CharZero F] {inp : G0KInput F}
    (R : OrigRealizationK inp C K₁) (e : XYExpr) :
    (g0kTransport φ hφ R).srcVal e = φ (R.srcVal e) := by
  have := eval_map (φ : K₁ →+* K₂) (R.ev (LvlK.x 0)) R.y (fun _ => 0) e
  simp only [map_zero] at this
  exact this

/-- A Sq realization, carried along `φ`. -/
def sqTransport {inp : SqInput} (R : SqRealization inp C K₁) : SqRealization inp C K₂ where
  ev := (φ : K₁ →+* K₂).comp R.ev
  y := fun i => φ (R.y i)
  x_deriv := one_transport φ hφ R.x_deriv
  rad := fun i hi => by rw [RingHom.comp_apply, ← R.rad i hi, map_pow]; rfl
  const := const_transport φ hφ R.const
  constants := constants_transport φ hφ R.constants
  gen := by
    have := gen_transport φ R.gen
    rwa [Set.image_union, ← Set.range_comp, ← Set.image_comp] at this

lemma sqTransport_srcVal {inp : SqInput} (R : SqRealization inp C K₁) :
    (sqTransport φ hφ R).srcVal = φ R.srcVal :=
  (XYkExpr.eval_map (φ : K₁ →+* K₂) (R.ev (Lvl.x 0)) R.y inp.src).symm

end Transport

section Lift

variable {C M : Type u} [Field C] [Field M] [Differential M] [Algebra C M]
  (F : IntermediateField C M) (hF : ∀ z ∈ F, z′ ∈ F)

/-- A `D`-stable `K ⊆ F`, read in `M`, is `D`-stable. -/
lemma liftField_stable (K : IntermediateField C F)
    (hK : letI := restrictDifferential F hF; ∀ z ∈ K, z′ ∈ K) :
    ∀ z ∈ K.map F.val, z′ ∈ K.map F.val := by
  let _ := restrictDifferential F hF
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k′, hK k hk, rfl⟩

/-- `K ≃ K.map F.val` commutes with the restricted derivations. -/
lemma liftEquiv_deriv (K : IntermediateField C F)
    (hK : letI := restrictDifferential F hF; ∀ z ∈ K, z′ ∈ K) :
    letI := restrictDifferential F hF
    letI := restrictDifferential K hK
    letI := restrictDifferential (K.map F.val) (liftField_stable F hF K hK)
    ∀ z : K, IntermediateField.equivMap K F.val (z′) = (IntermediateField.equivMap K F.val z)′ := by
  intro z
  rfl

end Lift

end Risch.Trig
