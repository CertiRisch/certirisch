import Risch.Tower.ModelOver
import Risch.Monomial.Specialize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Realizations of a tower (ADR 0005, D2, S12)

A realization of a tower descriptor `T` over the constants `C` in a differential field
`L` is a differential embedding of the top level `Lvl n` into `L` that generates `L`
over `C`, with constants exactly `C` (S12, as signed off; no independence field).

The model `MO C n` with the derivation `MD C T` is the candidate realization
(`exists_realization`, P3): `emb C n` is differential (`emb_D`), the constants `C`
embed by `algC`, and they are constants of the model (`MD_algC`).
-/

universe u

namespace Risch

open scoped Differential

/-- **S12.** A realization of `T` over the constants `C` in `L`. `ρ` is a ring hom out
of a field, hence injective. -/
structure Realization {n : ℕ} (T : Tower n) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : Lvl n →+* L
  deriv : ∀ a, ρ (T.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

section Model

variable (C : Type u) [Field C] [CharZero C]

/-- The constants inside the model. -/
noncomputable def algC : (n : ℕ) → C →+* MO C n
  | 0 => RatFunc.C
  | n + 1 => (RatFunc.C : MO C n →+* RatFunc (MO C n)).comp (algC n)

/-- The constants are constants of the model derivation. -/
theorem MD_algC : {n : ℕ} → (T : Tower n) → (c : C) → MD C T (algC C n c) = 0
  | 0, .base, c => by
    let _ : Differential C := ⟨0⟩
    change monomialDerivation (1 : RatFunc C) (RatFunc.C c) = 0
    rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap]
    change algebraMap C (RatFunc C) 0 = 0
    exact map_zero _
  | n + 1, .snoc T s, c => by
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have h : (algC C n c)′ = 0 := MD_algC T c
    cases s with
    | log u hu =>
      change monomialDerivation _ (RatFunc.C (algC C n c)) = 0
      rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, h, map_zero]
    | exp b =>
      change monomialDerivation _ (RatFunc.C (algC C n c)) = 0
      rw [← RatFunc.algebraMap_eq_C, monomialDerivation_algebraMap, h, map_zero]

end Model

/-! ### Generation -/

/-- A subfield of `K(X)` containing the constants and `X` is everything. -/
theorem subfield_eq_top_of_C_X {K : Type*} [Field K] (S : Subfield (RatFunc K))
    (hC : ∀ k, RatFunc.C k ∈ S) (hX : RatFunc.X ∈ S) : S = ⊤ := by
  have hpoly : ∀ p : Polynomial K, algebraMap (Polynomial K) (RatFunc K) p ∈ S := fun p => by
    rw [p.as_sum_range_C_mul_X_pow, map_sum]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact Subfield.mul_mem _ (hC _) (Subfield.pow_mem _ hX _)
  refine eq_top_iff.2 fun f _ => ?_
  induction f using RatFunc.induction_on with
  | _ p q _ => exact Subfield.div_mem _ (hpoly p) (hpoly q)

section Model

variable (C : Type u) [Field C] [CharZero C]

/-- The model as a `C`-algebra. Global instance, signed off under the ADR 0003 §4 policy
(review P2–P3 M-1). `MO` is opaque to instance search, so this does not overlap
`RatFunc`'s instances, but at `C = ℚ` it overlaps `DivisionRing.toRatAlgebra` and wins
instance search; the two agree only propositionally (`Test/ModelOverDiamond.lean`,
`notes/mathlib-diamond.md`). -/
noncomputable instance (n : ℕ) : Algebra C (MO C n) := (algC C n).toAlgebra

omit [CharZero C] in
theorem algebraMap_MO (n : ℕ) (c : C) : algebraMap C (MO C n) c = algC C n c := rfl

theorem emb_up (n : ℕ) (a : Lvl n) : emb C (n + 1) (Lvl.up a) = RatFunc.C (emb C n a) := by
  change ratFuncMap (emb C n) (Frac.toRF (Frac.C a)) = _
  rw [Frac.toRF_C, ratFuncMap_C]

theorem emb_t (n : ℕ) : emb C (n + 1) (Lvl.t n) = RatFunc.X := by
  change ratFuncMap (emb C n) (Frac.toRF Frac.X) = _
  rw [Frac.toRF_X, ratFuncMap_X]

theorem emb_x0 : emb C 0 (Lvl.x 0) = RatFunc.X := by
  change ratFuncMap (algebraMap ℚ C) (Frac.toRF Frac.X) = _
  rw [Frac.toRF_X, ratFuncMap_X]

/-- **Generation.** The model is generated over `C` by the image of the level. -/
theorem emb_gen : (n : ℕ) → IntermediateField.adjoin C (Set.range (emb C n)) = ⊤
  | 0 => by
    let A := IntermediateField.adjoin C (Set.range (emb C 0))
    let S : Subfield (MO C 0) := A.toSubfield
    have hC : ∀ k : C, (algC C 0 k : MO C 0) ∈ S := fun k => A.algebraMap_mem k
    have hX : (emb C 0 (Lvl.x 0) : MO C 0) ∈ S := IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    rw [emb_x0] at hX
    have h : S = ⊤ := subfield_eq_top_of_C_X (K := C) S hC hX
    exact IntermediateField.toSubfield_injective (h.trans IntermediateField.top_toSubfield.symm)
  | n + 1 => by
    let A := IntermediateField.adjoin C (Set.range (emb C (n + 1)))
    -- `RatFunc.C` as a `C`-algebra hom `MO C n → MO C (n+1)`
    let ψ : MO C n →ₐ[C] MO C (n + 1) :=
      { (RatFunc.C : MO C n →+* RatFunc (MO C n)) with commutes' := fun _ => rfl }
    have hsub : ψ '' Set.range (emb C n) ⊆ Set.range (emb C (n + 1)) := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨Lvl.up a, emb_up C n a⟩
    let S : Subfield (MO C (n + 1)) := A.toSubfield
    have hC : ∀ k : MO C n, RatFunc.C k ∈ S := fun k => by
      have hk : k ∈ IntermediateField.adjoin C (Set.range (emb C n)) := by
        rw [emb_gen n]; trivial
      have : ψ k ∈ (IntermediateField.adjoin C (Set.range (emb C n))).map ψ := ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      exact IntermediateField.adjoin.mono C _ _ hsub this
    have hX : (emb C (n + 1) (Lvl.t n) : MO C (n + 1)) ∈ S :=
      IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    rw [emb_t] at hX
    have h : S = ⊤ := subfield_eq_top_of_C_X (K := MO C n) S hC hX
    exact IntermediateField.toSubfield_injective (h.trans IntermediateField.top_toSubfield.symm)

end Model


/-! ### Constants of the model (regular towers) -/

section Constants

variable (C : Type u) [Field C] [CharZero C]

theorem emb_ratCast (n : ℕ) (q : ℚ) : emb C n (q : Lvl n) = algebraMap C (MO C n) (q : C) := by
  rw [map_ratCast, map_ratCast]

theorem emb_qsmul (n : ℕ) (q : ℚ) (a : Lvl n) : emb C n (q • a) = (q : C) • emb C n a := by
  rw [Rat.smul_def, map_mul, emb_ratCast, Algebra.smul_def]

/-- A ℚ-basis of the level. -/
noncomputable abbrev lvlBasis (n : ℕ) := Module.Basis.ofVectorSpace ℚ (Lvl n)

/-- The `C`-algebra generated by the level lies in the `C`-span of the basis' image. -/
theorem adjoin_le_span (n : ℕ) :
    Subalgebra.toSubmodule (Algebra.adjoin C (Set.range (emb C n))) ≤
      Submodule.span C (Set.range (emb C n ∘ lvlBasis n)) := by
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_le.2 fun y hy => ?_
  have hcl : Submonoid.closure (Set.range (emb C n)) ≤ (emb C n).rangeS.toSubmonoid :=
    Submonoid.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
  obtain ⟨a, rfl⟩ := hcl hy
  change emb C n a ∈ _
  rw [← (lvlBasis n).linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [emb_qsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- On a regular tower the basis is independent over the constants of `Lvl n`. -/
theorem linearIndependent_constants {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (s : Finset (Module.Basis.ofVectorSpaceIndex ℚ (Lvl n))) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    LinearIndependent (Constants (Lvl n)) (fun i : s => lvlBasis n i) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hq : ∀ j : s, ∃ q : ℚ, ((g j : Constants (Lvl n)) : Lvl n) = (q : Lvl n) :=
    fun j => hreg _ (g j).2
  choose q hq using hq
  have hsum : ∑ j : s, q j • lvlBasis n j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hq j, Rat.smul_def]
  have hli : LinearIndependent ℚ (fun j : s => lvlBasis n j) :=
    (lvlBasis n).linearIndependent.comp _ Subtype.val_injective
  have h0 := Fintype.linearIndependent_iff.mp hli q hsum i
  apply Subtype.ext
  rw [hq i, h0, Rat.cast_zero]
  rfl

end Constants


section Constants2

variable (C : Type u) [Field C] [CharZero C]

/-- **The constants of the model are `C`** on a regular tower (ADR 0005, follow-ups item 3:
Phase 2's T14 lemma `eq_zero_of_sum_const_mul` replaces Kolchin's Cor. 2). -/
theorem MO_constants {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (y : MO C n)
    (hy : MD C T y = 0) : y ∈ (algebraMap C (MO C n)).range := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  let _ : Algebra (Lvl n) (MO C n) := (emb C n).toAlgebra
  have : DifferentialAlgebra (Lvl n) (MO C n) := ⟨fun a => (emb_D C T a).symm⟩
  have hy' : y ∈ IntermediateField.adjoin C (Set.range (emb C n)) := by
    rw [emb_gen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy'
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hs0, div_zero, map_zero]⟩
  have hr' := adjoin_le_span C n hr
  have hs' := adjoin_le_span C n hs
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hr' hs'
  obtain ⟨cr, hcr⟩ := hr'
  obtain ⟨cs, hcs⟩ := hs'
  set S := cr.support ∪ cs.support
  have hsum : ∀ c : Module.Basis.ofVectorSpaceIndex ℚ (Lvl n) →₀ C, c.support ⊆ S →
      (c.sum fun i a => a • (emb C n ∘ lvlBasis n) i) =
        ∑ i : S, algC C n (c i) * algebraMap (Lvl n) (MO C n) (lvlBasis n i) := fun c hc => by
    rw [Finsupp.sum_of_support_subset c hc (fun i a => a • (emb C n ∘ lvlBasis n) i)
      (fun _ _ => zero_smul _ _), ← Finset.sum_coe_sort]
    rfl
  have er := (hsum cr Finset.subset_union_left).symm.trans hcr
  have es := (hsum cs Finset.subset_union_right).symm.trans hcs
  -- the relation `y·s − r = 0` with constant coefficients
  have key : ∑ i : S, (r / s * algC C n (cs i) - algC C n (cr i)) *
      algebraMap (Lvl n) (MO C n) (lvlBasis n i) = 0 := by
    have e1 : ∑ i : S, (r / s * algC C n (cs i) - algC C n (cr i)) *
        algebraMap (Lvl n) (MO C n) (lvlBasis n i) =
        r / s * (∑ i : S, algC C n (cs i) * algebraMap (Lvl n) (MO C n) (lvlBasis n i)) -
          ∑ i : S, algC C n (cr i) * algebraMap (Lvl n) (MO C n) (lvlBasis n i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, er, es, div_mul_cancel₀ _ hs0, sub_self]
  have hc : ∀ i : S, (r / s * algC C n (cs i) - algC C n (cr i))′ = 0 := fun i => by
    have h1 : (algC C n (cs i))′ = 0 := MD_algC C T _
    have h2 : (algC C n (cr i))′ = 0 := MD_algC C T _
    rw [Derivation.map_sub, Derivation.leibniz, h1, h2]
    change _ + _ • MD C T (r / s) - 0 = 0
    rw [hy]
    simp
  have hzero := eq_zero_of_sum_const_mul (linearIndependent_constants T hreg S) _ hc key
  -- some coefficient of `s` is nonzero
  obtain ⟨i, hi⟩ : ∃ i : S, cs i ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [← es]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, map_zero, zero_mul]
  have hci : algC C n (cs i) ≠ 0 := (map_ne_zero _).mpr hi
  refine ⟨cr i / cs i, ?_⟩
  rw [algebraMap_MO, map_div₀, div_eq_iff hci]
  exact (sub_eq_zero.mp (hzero i)).symm

/-- **Non-vacuity** (ADR 0005, P3): every regular tower has a realization over every
field of characteristic `0`: the model `MO C n`. -/
theorem exists_realization_of_charZero {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  exact ⟨MO C n, inferInstance, inferInstance, inferInstance,
    ⟨{ ρ := emb C n
       deriv := emb_D C T
       const := MD_algC C T
       constants := fun y hy => MO_constants C T hreg y hy
       gen := emb_gen C n }⟩⟩

end Constants2

/-- **`exists_realization`**, as signed off (ADR 0005): every regular tower has a
realization over every algebraically closed `C` of characteristic `0`. -/
theorem exists_realization {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L) :=
  exists_realization_of_charZero C T hT


/-! ### Over algebraic constants, a realization forces regularity (review H-1) -/

/-- An element of `K(X)` algebraic over `K` is a constant (Lüroth's
`isAlgebraic_adjoin_simple_X` and `transcendental_X`). -/
theorem RatFunc.eq_C_of_isAlgebraic {K : Type*} [Field K] {f : RatFunc K}
    (hf : IsAlgebraic K f) : ∃ c, f = RatFunc.C c := by
  by_contra h
  have hX := RatFunc.isAlgebraic_adjoin_simple_X f h
  have := IntermediateField.isAlgebraic_adjoin_simple hf.isIntegral
  exact RatFunc.transcendental_X (hX.restrictScalars K)

/-- `ℚ` is algebraically closed in every level. -/
theorem Lvl.eq_ratCast_of_isAlgebraic : (n : ℕ) → (a : Lvl n) → IsAlgebraic ℚ a →
    ∃ q : ℚ, a = (q : Lvl n)
  | 0, a, h => by
    -- `toRF` as a `ℚ`-algebra hom into `RatFunc ℚ` with `RatFunc`'s own algebra structure
    -- (avoids the `Algebra ℚ (RatFunc ℚ)` diamond, `notes/mathlib-diamond.md`)
    let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let φ : Lvl 0 →ₐ[ℚ] RatFunc ℚ :=
      { (Frac.toRFHom (K := ℚ)) with
        commutes' := fun q => by
          change Frac.toRF (Frac.cst (q : ℚ)) = _
          rw [Frac.toRF_cst, RatFunc.algebraMap_eq_C] }
    have h' : IsAlgebraic ℚ (φ a) := (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
    obtain ⟨c, hc⟩ := RatFunc.eq_C_of_isAlgebraic h'
    refine ⟨c, Frac.toRF_injective ?_⟩
    change φ a = Frac.toRF (Frac.cst (c : ℚ))
    rw [hc, Frac.toRF_cst]
  | n + 1, a, h => by
    let _ : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
    have : IsScalarTower ℚ (Lvl n) (Lvl (n + 1)) :=
      IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (Lvl.up (n := n)) q).symm
    have h1 : IsAlgebraic (Lvl n) a := h.tower_top (Lvl n)
    -- `toRF` as an `Lvl n`-algebra hom into `RatFunc (Lvl n)`
    let φ : Lvl (n + 1) →ₐ[Lvl n] RatFunc (Lvl n) :=
      { (Frac.toRFHom (K := Lvl n)) with
        commutes' := fun c => by
          change Frac.toRF (Frac.C c) = _
          rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
    have h2 : IsAlgebraic (Lvl n) (φ a) :=
      (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h1
    obtain ⟨c, hc⟩ := RatFunc.eq_C_of_isAlgebraic h2
    have hac : a = Lvl.up c := Frac.toRF_injective (by
      change φ a = Frac.toRF (Frac.C c)
      rw [hc, Frac.toRF_C])
    have hcalg : IsAlgebraic ℚ c := by
      rw [hac] at h
      exact (isAlgebraic_algHom_iff (Lvl.up (n := n)).toRatAlgHom (Lvl.up_injective)).mp h
    obtain ⟨q, hq⟩ := Lvl.eq_ratCast_of_isAlgebraic n c hcalg
    exact ⟨q, by rw [hac, hq, map_ratCast]⟩

/-- **Review H-1.** Over constants algebraic over `ℚ`, a realization forces
regularity: a non-rational constant of `Lvl n` is transcendental over `ℚ`, `ρ` is
injective, and its image is a constant of `L`, hence in `C`, hence algebraic. -/
theorem isRegularTower_of_realization {n : ℕ} {T : Tower n} {C L : Type u} [Field C]
    [CharZero C] [Algebra.IsAlgebraic ℚ C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) : IsRegularTower T := by
  intro a ha
  have hc : (ρ.ρ a)′ = 0 := by rw [← ρ.deriv, ha, map_zero]
  obtain ⟨c, hc'⟩ := ρ.constants _ hc
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have h1 : IsAlgebraic ℚ (algebraMap C L c) :=
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (algebraMap C L).toRatAlgHom
  rw [hc'] at h1
  exact Lvl.eq_ratCast_of_isAlgebraic n a
    ((isAlgebraic_algHom_iff ρ.ρ.toRatAlgHom ρ.ρ.injective).mp h1)


/-! ### Algebraic independence of the generators -/

/-- The newest generator is transcendental over the level below. -/
theorem Lvl.transcendental_t (n : ℕ) :
    letI : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
    Transcendental (Lvl n) (Lvl.t n) := by
  let _ : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
  let φ : Lvl (n + 1) →ₐ[Lvl n] RatFunc (Lvl n) :=
    { (Frac.toRFHom (K := Lvl n)) with
      commutes' := fun c => by
        change Frac.toRF (Frac.C c) = _
        rw [Frac.toRF_C, RatFunc.algebraMap_eq_C] }
  intro h
  have h' : IsAlgebraic (Lvl n) (φ (Lvl.t n)) :=
    (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
  have hX : φ (Lvl.t n) = RatFunc.X := Frac.toRF_X
  rw [hX] at h'
  exact RatFunc.transcendental_X h'

/-- `x` is transcendental over `ℚ`. -/
theorem Lvl.transcendental_x0 : Transcendental ℚ (Lvl.x 0) := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let φ : Lvl 0 →ₐ[ℚ] RatFunc ℚ :=
    { (Frac.toRFHom (K := ℚ)) with
      commutes' := fun q => by
        change Frac.toRF (Frac.cst (q : ℚ)) = _
        rw [Frac.toRF_cst, RatFunc.algebraMap_eq_C] }
  intro h
  have h' : IsAlgebraic ℚ (φ (Lvl.x 0)) := (isAlgebraic_algHom_iff φ Frac.toRFHom_injective).mpr h
  have hX : φ (Lvl.x 0) = RatFunc.X := Frac.toRF_X
  rw [hX] at h'
  exact RatFunc.transcendental_X h'

/-- The generators `x, t₁, …, tₙ` are algebraically independent over `ℚ`. -/
theorem Lvl.algebraicIndependent_gens : (n : ℕ) → AlgebraicIndependent ℚ (Lvl.gens n)
  | 0 => by
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [algebraicIndependent_unique_type_iff]
    exact Lvl.transcendental_x0
  | n + 1 => by
    let _ : Algebra (Lvl n) (Lvl (n + 1)) := (Lvl.up (n := n)).toAlgebra
    have : IsScalarTower ℚ (Lvl n) (Lvl (n + 1)) :=
      IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (Lvl.up (n := n)) q).symm
    have hy : AlgebraicIndependent (Lvl n) (fun _ : Unit => Lvl.t n) := by
      rw [algebraicIndependent_unique_type_iff]
      exact Lvl.transcendental_t n
    have hsum := (Lvl.algebraicIndependent_gens n).sumElim_comp hy
    let f : Fin (n + 2) → Unit ⊕ Fin (n + 1) := Fin.lastCases (Sum.inl ()) Sum.inr
    have hf : Function.Injective f := by
      intro i j hij
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp_all [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    have heq : Sum.elim (fun _ : Unit => Lvl.t n) (algebraMap (Lvl n) (Lvl (n + 1)) ∘ Lvl.gens n) ∘ f =
        Lvl.gens (n + 1) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [f, Lvl.gens, LvlK.gens, Fin.lastCases_last]
      | cast i => simp [f, Lvl.gens, LvlK.gens, Fin.lastCases_castSucc]; rfl
    rw [← heq]
    exact hsum.comp f hf


/-- On a regular tower, a ℚ-independent family stays independent over the constants
of `Lvl n`. -/
theorem linearIndependent_constants_of_rat {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    {ι : Type*} [Fintype ι] {v : ι → Lvl n} (hv : LinearIndependent ℚ v) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    LinearIndependent (Constants (Lvl n)) v := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hq : ∀ j, ∃ q : ℚ, ((g j : Constants (Lvl n)) : Lvl n) = (q : Lvl n) :=
    fun j => hreg _ (g j).2
  choose q hq using hq
  have hsum : ∑ j, q j • v j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hq j, Rat.smul_def]
  have h0 := Fintype.linearIndependent_iff.mp hv q hsum i
  apply Subtype.ext
  rw [hq i, h0, Rat.cast_zero]
  rfl

/-- **S12** (ADR 0005, P0 follow-ups item 2). On a regular tower, the generators of a realization are
algebraically independent over `C` (injectivity of `ρ`, the ℚ-independence of the
generators, and Phase 2's T14 lemma `eq_zero_of_sum_const_mul`). -/
theorem Realization.algebraicIndependent {n : ℕ} {T : Tower n} {C L : Type u} [Field C]
    [Field L] [Differential L] [Algebra C L] (hreg : IsRegularTower T) (ρ : Realization T C L) :
    AlgebraicIndependent C (fun i => ρ.ρ (Lvl.gens n i)) := by
  classical
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Algebra (Lvl n) L := ρ.ρ.toAlgebra
  have : DifferentialAlgebra (Lvl n) L := ⟨fun a => (ρ.deriv a).symm⟩
  -- the monomial values in `Lvl n` are ℚ-independent
  let μ : (Fin (n + 1) →₀ ℕ) → Lvl n := fun d => d.prod fun i k => Lvl.gens n i ^ k
  have hμ : LinearIndependent ℚ μ := by
    have hinj := (algebraicIndependent_iff_injective_aeval).mp (Lvl.algebraicIndependent_gens n)
    have := (MvPolynomial.basisMonomials (Fin (n + 1)) ℚ).linearIndependent.map'
      (MvPolynomial.aeval (Lvl.gens n)).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    convert this using 1
    funext d
    simp [μ, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have expand : MvPolynomial.aeval (fun i => ρ.ρ (Lvl.gens n i)) p =
      ∑ d : p.support, algebraMap C L (p.coeff d) * algebraMap (Lvl n) L (μ d) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial]
    congr 1
    change _ = ρ.ρ (μ d)
    simp only [μ, map_finsuppProd, map_pow]
  rw [expand] at hp
  have hli : LinearIndependent (Constants (Lvl n)) (fun d : p.support => μ d) :=
    linearIndependent_constants_of_rat T hreg (hμ.comp _ Subtype.val_injective)
  have hzero := eq_zero_of_sum_const_mul hli (fun d => algebraMap C L (p.coeff d))
    (fun d => ρ.const _) hp
  ext d
  by_cases hd : d ∈ p.support
  · have := hzero ⟨d, hd⟩
    rw [map_eq_zero_iff _ (algebraMap C L).injective] at this
    simpa using this
  · simpa using MvPolynomial.notMem_support_iff.mp hd

end Risch
