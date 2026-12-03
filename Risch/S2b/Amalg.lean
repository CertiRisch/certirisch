import Risch.Monomial.ElemExtend
import Risch.DifferentialAlgebra.MonomialEquiv

/-!
# ADR 0051 S2b-R: amalgamating an elementary tower with a differential extension

C-S5 (`kummer_elem_iff`) has no hypothesis on the constants, so elementary integrals over different
extensions must be combined without Liouville forms (H7 needs `ConstantsAlgClosed`; see
`hasElementaryIntegralAnyConstants_lincomb`'s docstring). This file builds the combination.

* `ElementaryTower.trans`: elementary towers compose (the tower inside `anyConstants_of_tower`).
* `exists_amalg`: an elementary tower `E/K` and a differential map `φ : K → M` give an elementary
  tower `M'/M` and a differential map `χ : E → M'` over `φ`. By induction on the tower: an algebraic
  step goes to `AdjoinRoot` of an irreducible factor of the mapped minimal polynomial (derivations
  commute by `Differential.algHom_deriv'`), a logarithm or an exponential to `MonomialExt` over `M`
  (`exists_monomialExt_equiv`, then `monomialExtLift`).
* `anyConstants_map`, `anyConstants_add`, `anyConstants_const_mul`, `anyConstants_sum`,
  `anyConstants_descend`: consequences used by C-S5.
-/

namespace Risch.S2b

open Risch Polynomial
open scoped Differential

universe u

section Trans

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E] [Algebra K E]
  [IsScalarTower K L E] [Differential L] [Differential E] [DifferentialAlgebra L E]

/-- **Elementary towers compose** (the tower built inside `Risch.Route.anyConstants_of_tower`). -/
noncomputable def ElementaryTower.trans (TL : ElementaryTower K L) (TE : ElementaryTower L E) :
    ElementaryTower K E := by
  let ι : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  have hι : ∀ x, ι (x′) = (ι x)′ := fun x => (DifferentialAlgebra.deriv_algebraMap x).symm
  have hLsub : ∀ x : L, ι x ∈ IntermediateField.adjoin K (ι '' Set.range TL.gen) := by
    intro x
    rw [← IntermediateField.adjoin_map]
    exact ⟨x, by rw [TL.top]; trivial, rfl⟩
  let gen : Fin (TL.n + TE.n) → E := Fin.append (fun i => ι (TL.gen i)) TE.gen
  refine ⟨TL.n + TE.n, gen, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · have hel := IsElementaryOver.map ι hι (TL.elementary i)
      rw [IntermediateField.adjoin_map] at hel
      have hset : ι '' (TL.gen '' Set.Iio i) = gen '' Set.Iio (Fin.castAdd TE.n i) := by
        ext z; constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨Fin.castAdd TE.n j, hj, by simp [gen]⟩
        · rintro ⟨j, hj, rfl⟩
          refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j hj
          · exact ⟨_, ⟨j, hj, rfl⟩, by simp [gen]⟩
          · exfalso; simp [Fin.lt_def] at hj; omega
      rw [hset] at hel
      simpa [gen] using hel
    · have hel := TE.elementary j
      refine IsElementaryOver.mono (K₁ := IntermediateField.adjoin L (TE.gen '' Set.Iio j)) ?_
        (by simpa [gen] using hel)
      intro z hz
      have hle : (IntermediateField.adjoin L (TE.gen '' Set.Iio j)).toSubfield ≤
          (IntermediateField.adjoin K (gen '' Set.Iio (Fin.natAdd TL.n j))).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨x, rfl⟩ | ⟨k, hk, rfl⟩)
        · have := hLsub x
          refine IntermediateField.adjoin.mono K _ _ ?_ this
          rintro _ ⟨_, ⟨i', rfl⟩, rfl⟩
          refine ⟨Fin.castAdd TE.n i', ?_, by simp [gen]⟩
          show Fin.castAdd TE.n i' < Fin.natAdd TL.n j
          rw [Fin.lt_def]
          exact Nat.lt_of_lt_of_le i'.2 (Nat.le_add_right _ _)
        · refine IntermediateField.subset_adjoin K _ ⟨Fin.natAdd TL.n k, ?_, by simp [gen]⟩
          show Fin.natAdd TL.n k < Fin.natAdd TL.n j
          rw [Fin.lt_def]
          exact Nat.add_lt_add_left hk _
      exact hle hz
  · apply top_le_iff.mp
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range TE.gen) := by rw [TE.top]; trivial
    have hle : (IntermediateField.adjoin L (Set.range TE.gen)).toSubfield ≤
        (IntermediateField.adjoin K (Set.range gen)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨x, rfl⟩ | ⟨k, rfl⟩)
      · refine IntermediateField.adjoin.mono K _ _ ?_ (hLsub x)
        rintro _ ⟨_, ⟨i', rfl⟩, rfl⟩
        exact ⟨Fin.castAdd TE.n i', by simp [gen]⟩
      · exact IntermediateField.subset_adjoin K _ ⟨Fin.natAdd TL.n k, by simp [gen]⟩
    exact hle hz

end Trans

/-- **A finite extension in characteristic 0 is an elementary tower** (one algebraic generator, a
primitive element). -/
theorem nonempty_tower_of_finite (M M₁ : Type*) [Field M] [Field M₁] [Algebra M M₁] [CharZero M]
    [Differential M₁] [FiniteDimensional M M₁] : Nonempty (ElementaryTower M M₁) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element M M₁
  refine ⟨⟨1, fun _ => θ, fun _ => Or.inl ?_, ?_⟩⟩
  · exact ((Algebra.IsIntegral.isIntegral (R := M) θ).isAlgebraic).tower_top _
  · rw [show Set.range (fun _ : Fin 1 => θ) = {θ} from Set.range_const]
    exact hθ

/-- The empty tower `M/M`. -/
theorem nonempty_tower_self (M : Type*) [Field M] [Differential M] :
    Nonempty (ElementaryTower M M) :=
  ⟨⟨0, Fin.elim0, fun i => i.elim0, by
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty,
      IntermediateField.bot_eq_top_iff_finrank_eq_one, Module.finrank_self]⟩⟩

section Step

/-- **A `K`-algebra map out of the model `K(t)` commutes with the derivations** once it does on
`t`'s derivative (`ψ(t)′ = η(ψ t)`): polynomials by `deriv_aeval_eq`, quotients by the quotient
rule. -/
theorem monomialExt_map_deriv {K M₁ : Type*} [Field K] [Differential K] [Field M₁] [Differential M₁]
    [Algebra K M₁] [DifferentialAlgebra K M₁] {η : K[X]} (ψ : MonomialExt K η →ₐ[K] M₁)
    (ht : (ψ MonomialExt.t)′ = aeval (ψ MonomialExt.t) η) (x : MonomialExt K η) :
    ψ x′ = (ψ x)′ := by
  have hpoly : ∀ p : K[X], ψ ((aeval (MonomialExt.t : MonomialExt K η) p)′) =
      (ψ (aeval MonomialExt.t p))′ := by
    intro p
    rw [Differential.deriv_aeval_eq, MonomialExt.deriv_t, ← aeval_algHom_apply ψ MonomialExt.t p,
      Differential.deriv_aeval_eq, ht, map_add, map_mul, ← aeval_algHom_apply,
      ← aeval_algHom_apply, ← aeval_algHom_apply]
  have hx : x = aeval (MonomialExt.t : MonomialExt K η) (RatFunc.num (x : RatFunc K)) /
      aeval (MonomialExt.t : MonomialExt K η) (RatFunc.denom (x : RatFunc K)) := by
    rw [MonomialExt.aeval_t, MonomialExt.aeval_t]
    exact (RatFunc.num_div_denom x).symm
  rw [hx]
  set a := aeval (MonomialExt.t : MonomialExt K η) (RatFunc.num (x : RatFunc K))
  set b := aeval (MonomialExt.t : MonomialExt K η) (RatFunc.denom (x : RatFunc K))
  have ha := hpoly (RatFunc.num (x : RatFunc K))
  have hb := hpoly (RatFunc.denom (x : RatFunc K))
  rw [Derivation.leibniz_div, map_div₀, Derivation.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [ha, hb]

variable {K M : Type u} [Field K] [Field M] [CharZero K] [Differential K] [Differential M]

/-- **One algebraic step:** a finite differential extension `B/K` maps into `AdjoinRoot r` over
`M`, `r` an irreducible factor of the mapped minimal polynomial of a primitive element. -/
theorem amalg_finite {B : Type u} [Field B] [Differential B] [Algebra K B] [DifferentialAlgebra K B]
    [FiniteDimensional K B] (φ : K →+* M) (hφ : ∀ x, φ x′ = (φ x)′) :
    ∃ (M₁ : Type u) (_ : Field M₁) (_ : Differential M₁) (_ : Algebra M M₁)
      (_ : DifferentialAlgebra M M₁), Nonempty (ElementaryTower M M₁) ∧
      ∃ χ : B →+* M₁, (∀ x, χ x′ = (χ x)′) ∧
        ∀ x : K, χ (algebraMap K B x) = algebraMap M M₁ (φ x) := by
  classical
  let _ : Algebra K M := φ.toAlgebra
  have : DifferentialAlgebra K M := ⟨fun a => (hφ a).symm⟩
  have : CharZero M := charZero_of_injective_algebraMap φ.injective
  let pb := Field.powerBasisOfFiniteOfSeparable K B
  have hq0 : 0 < ((minpoly K pb.gen).map φ).degree := by
    rw [degree_map]; exact minpoly.degree_pos (Algebra.IsIntegral.isIntegral _)
  obtain ⟨r₀, hr₀, hr₀d⟩ := Polynomial.exists_irreducible_of_degree_pos hq0
  set r := r₀ * C r₀.leadingCoeff⁻¹ with hrdef
  have hlc : r₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr₀.ne_zero
  have hunit : IsUnit (C r₀.leadingCoeff⁻¹ : M[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (inv_ne_zero hlc))
  have hr : Irreducible r := (irreducible_mul_isUnit hunit).mpr hr₀
  have hrm : r.Monic := monic_mul_leadingCoeff_inv hr₀.ne_zero
  have hrd : r ∣ (minpoly K pb.gen).map φ :=
    (show r ∣ r₀ from ⟨C r₀.leadingCoeff, by
      rw [hrdef, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]⟩).trans hr₀d
  have : Fact (Irreducible r) := ⟨hr⟩
  have : Fact r.Monic := ⟨hrm⟩
  have : FiniteDimensional M (AdjoinRoot r) := (AdjoinRoot.powerBasis hr.ne_zero).finite
  let _ : Algebra K (AdjoinRoot r) := ((algebraMap M (AdjoinRoot r)).comp φ).toAlgebra
  have : DifferentialAlgebra K (AdjoinRoot r) := ⟨fun a => by
    change (algebraMap M (AdjoinRoot r) (φ a))′ = algebraMap M (AdjoinRoot r) (φ a′)
    rw [DifferentialAlgebra.deriv_algebraMap, hφ]⟩
  have hroot : aeval (AdjoinRoot.root r) (minpoly K pb.gen) = 0 := by
    obtain ⟨s, hs⟩ := hrd
    rw [aeval_def, show algebraMap K (AdjoinRoot r) = (AdjoinRoot.of r).comp φ from rfl,
      ← eval₂_map, hs, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  let χa : B →ₐ[K] AdjoinRoot r := pb.lift (AdjoinRoot.root r) hroot
  exact ⟨AdjoinRoot r, inferInstance, inferInstance, inferInstance, inferInstance,
    nonempty_tower_of_finite M (AdjoinRoot r), χa.toRingHom,
    fun x => Differential.algHom_deriv' χa χa.toRingHom.injective x, fun x => χa.commutes x⟩

omit [CharZero K] in
/-- **One transcendental step** (a logarithm or an exponential over `K`): `B = K(t)` maps into the
model `M(T)` with `T′ = φ(η)(T)`, which is one elementary step over `M`. -/
theorem amalg_monomial {B : Type u} [Field B] [Differential B] [Algebra K B]
    [DifferentialAlgebra K B] (η : K[X]) (t : B) (htr : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) (ht : t′ = aeval t η)
    (hη : (∃ b : K, b ≠ 0 ∧ η = C (Differential.logDeriv b)) ∨ ∃ b : K, η = C b′ * X)
    (φ : K →+* M) (hφ : ∀ x, φ x′ = (φ x)′) :
    ∃ (M₁ : Type u) (_ : Field M₁) (_ : Differential M₁) (_ : Algebra M M₁)
      (_ : DifferentialAlgebra M M₁), Nonempty (ElementaryTower M M₁) ∧
      ∃ χ : B →+* M₁, (∀ x, χ x′ = (χ x)′) ∧
        ∀ x : K, χ (algebraMap K B x) = algebraMap M M₁ (φ x) := by
  classical
  obtain ⟨e, -, he⟩ := exists_monomialExt_equiv t htr hgen ht
  let _ : Algebra K M := φ.toAlgebra
  have : DifferentialAlgebra K M := ⟨fun a => (hφ a).symm⟩
  let M₁ := MonomialExt M (η.map (algebraMap K M))
  let T : M₁ := MonomialExt.t
  have hT : Transcendental K T := by
    have h := MonomialExt.transcendental_t (K := M) (η.map (algebraMap K M))
    rw [transcendental_iff_injective] at h ⊢
    intro p q hpq
    apply Polynomial.map_injective (algebraMap K M) φ.injective
    apply h
    rwa [aeval_map_algebraMap, aeval_map_algebraMap]
  let ψ : MonomialExt K η →ₐ[K] M₁ := monomialExtLift T hT
  have hψt : ψ MonomialExt.t = T := monomialExtLift_t T hT
  have hTd : T′ = aeval T η := by
    rw [MonomialExt.deriv_t, aeval_map_algebraMap]
  have hψ : ∀ x, ψ x′ = (ψ x)′ :=
    monomialExt_map_deriv ψ (by rw [hψt]; exact hTd)
  have he' : ∀ y : B, e.symm y′ = (e.symm y)′ := fun y => by
    apply e.injective
    rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  refine ⟨M₁, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨1, fun _ => T,
    fun _ => ?_, ?_⟩⟩, (ψ.toRingHom.comp e.symm.toRingEquiv.toRingHom), fun x => ?_, fun x => ?_⟩
  · rcases hη with ⟨b, hb, rfl⟩ | ⟨b, rfl⟩
    · refine Or.inr (Or.inl ⟨⟨algebraMap M M₁ (φ b), IntermediateField.algebraMap_mem _ _⟩,
        fun h => hb (φ.injective ?_), ?_⟩)
      · have := congrArg Subtype.val h
        simpa using this
      · rw [hTd, aeval_C]
        show algebraMap K M₁ (Differential.logDeriv b) =
          Differential.logDeriv (algebraMap M M₁ (φ b))
        rw [Differential.logDeriv_algebraMap, IsScalarTower.algebraMap_apply K M M₁]
        congr 1
        show φ (Differential.logDeriv b) = Differential.logDeriv (φ b)
        simp only [Differential.logDeriv, map_div₀, hφ]
    · have hT0 : T ≠ 0 := fun h => hT (by
        rw [h]; exact isAlgebraic_zero)
      refine Or.inr (Or.inr ⟨hT0, ⟨algebraMap M M₁ (φ b), IntermediateField.algebraMap_mem _ _⟩, ?_⟩)
      show Differential.logDeriv T = (algebraMap M M₁ (φ b))′
      rw [Differential.logDeriv, hTd, map_mul, aeval_C, aeval_X, mul_div_cancel_right₀ _ hT0,
        DifferentialAlgebra.deriv_algebraMap, ← hφ, IsScalarTower.algebraMap_apply K M M₁]
      rfl
  · rw [show Set.range (fun _ : Fin 1 => T) = {T} from Set.range_const]
    exact MonomialExt.adjoin_t _
  · show ψ (e.symm x′) = (ψ (e.symm x))′
    rw [he', hψ]
  · show ψ (e.symm (algebraMap K B x)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply K M M₁]
    rfl

/-- **A step, then the rest.** -/
theorem amalg_combine {K F₁ E M : Type u} [Field K] [Field F₁] [Field E] [Field M]
    [Differential F₁] [Differential E] [Differential M] [Algebra K F₁] [Algebra F₁ E] [Algebra K E]
    [IsScalarTower K F₁ E] (φ : K →+* M)
    (hstep : ∃ (M₁ : Type u) (_ : Field M₁) (_ : Differential M₁) (_ : Algebra M M₁)
      (_ : DifferentialAlgebra M M₁), Nonempty (ElementaryTower M M₁) ∧
      ∃ χ : F₁ →+* M₁, (∀ x, χ x′ = (χ x)′) ∧
        ∀ x : K, χ (algebraMap K F₁ x) = algebraMap M M₁ (φ x))
    (ih : ∀ {M₁ : Type u} [Field M₁] [Differential M₁] (φ₁ : F₁ →+* M₁),
      (∀ x, φ₁ x′ = (φ₁ x)′) → ∃ (M' : Type u) (_ : Field M') (_ : Differential M')
        (_ : Algebra M₁ M') (_ : DifferentialAlgebra M₁ M'), Nonempty (ElementaryTower M₁ M') ∧
        ∃ χ : E →+* M', (∀ x, χ x′ = (χ x)′) ∧
          ∀ x : F₁, χ (algebraMap F₁ E x) = algebraMap M₁ M' (φ₁ x)) :
    ∃ (M' : Type u) (_ : Field M') (_ : Differential M') (_ : Algebra M M')
      (_ : DifferentialAlgebra M M'), Nonempty (ElementaryTower M M') ∧
      ∃ χ : E →+* M', (∀ x, χ x′ = (χ x)′) ∧
        ∀ x : K, χ (algebraMap K E x) = algebraMap M M' (φ x) := by
  obtain ⟨M₁, _, _, _, _, ⟨T₁⟩, χ₁, hχ₁, hag₁⟩ := hstep
  obtain ⟨M', _, _, _, _, ⟨T'⟩, χ, hχ, hag⟩ := ih χ₁ hχ₁
  let _ : Algebra M M' := ((algebraMap M₁ M').comp (algebraMap M M₁)).toAlgebra
  have : IsScalarTower M M₁ M' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : DifferentialAlgebra M M' := ⟨fun a => by
    change (algebraMap M₁ M' (algebraMap M M₁ a))′ = algebraMap M₁ M' (algebraMap M M₁ a′)
    rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap]⟩
  refine ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, ⟨ElementaryTower.trans T₁ T'⟩, χ, hχ,
    fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply K F₁ E, hag, hag₁]
  rfl

/-- **Amalgamation** (by induction on the tower, as `isLiouville_of_elementaryTower`): an
elementary tower `E/K` and a differential map `φ : K → M` give an elementary tower `M'/M` and a
differential map `χ : E → M'` extending `φ`. -/
theorem exists_amalg : ∀ (n : ℕ) {K E M : Type u} [Field K] [Field E] [Field M] [CharZero K]
    [Differential K] [Differential E] [Differential M] [Algebra K E] [DifferentialAlgebra K E]
    (T : ElementaryTower K E), T.n = n → ∀ (φ : K →+* M), (∀ x, φ x′ = (φ x)′) →
    ∃ (M' : Type u) (_ : Field M') (_ : Differential M') (_ : Algebra M M')
      (_ : DifferentialAlgebra M M'), Nonempty (ElementaryTower M M') ∧
      ∃ χ : E →+* M', (∀ x, χ x′ = (χ x)′) ∧
        ∀ x : K, χ (algebraMap K E x) = algebraMap M M' (φ x) := by
  intro n
  induction n with
  | zero =>
    intro K E M _ _ _ _ _ _ _ _ _ T hT φ hφ
    have hrange : Set.range T.gen = ∅ := by
      rw [Set.range_eq_empty_iff, hT]
      exact Fin.isEmpty'
    have htop := T.top
    rw [hrange, IntermediateField.adjoin_empty] at htop
    have hsurj : Function.Surjective (algebraMap K E) := fun y => by
      have : y ∈ (⊥ : IntermediateField K E) := by rw [htop]; trivial
      exact IntermediateField.mem_bot.mp this
    let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E)
      ⟨(algebraMap K E).injective, hsurj⟩
    have he : ∀ k, e.symm (algebraMap K E k) = k := fun k => e.symm_apply_apply k
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, nonempty_tower_self M,
      φ.comp e.symm.toRingHom, fun x => ?_, fun x => ?_⟩
    · obtain ⟨k, rfl⟩ := hsurj x
      change φ (e.symm (algebraMap K E k)′) = (φ (e.symm (algebraMap K E k)))′
      rw [DifferentialAlgebra.deriv_algebraMap, he, he, hφ]
    · change φ (e.symm (algebraMap K E x)) = algebraMap M M (φ x)
      rw [he, Algebra.algebraMap_self, RingHom.id_apply]
  | succ n ih =>
    intro K E M _ _ _ _ _ _ _ _ _ T hT φ hφ
    classical
    have h0 : 0 < T.n := by omega
    set t₁ := T.gen ⟨0, h0⟩
    set F₁ := IntermediateField.adjoin K {t₁}
    obtain ⟨T', hT', -⟩ := T.tail h0
    have hT'n : T'.n = n := by omega
    have : CharZero F₁ := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K F₁)
    have helem := T.elementary ⟨0, h0⟩
    have hIio : T.gen '' Set.Iio ⟨0, h0⟩ = ∅ := by
      ext x
      simp [Fin.lt_def]
    rw [hIio, IntermediateField.adjoin_empty] at helem
    by_cases halg : IsAlgebraic K t₁
    · have : FiniteDimensional K F₁ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
      exact amalg_combine φ (amalg_finite φ hφ) (fun φ₁ hφ₁ => ih T' hT'n φ₁ hφ₁)
    · have hlogexp : (∃ b : K, b ≠ 0 ∧ t₁′ = algebraMap K E (Differential.logDeriv b)) ∨
          (t₁ ≠ 0 ∧ ∃ b : K, Differential.logDeriv t₁ = algebraMap K E b′) := by
        rcases helem with hal | ⟨u, hu, hut⟩ | ⟨ht0, u, hut⟩
        · exact absurd (isAlgebraic_of_isAlgebraic_bot hal) halg
        · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp u.2
          refine Or.inl ⟨b, fun h => hu (Subtype.ext (by rw [← hb, h, map_zero]; rfl)), ?_⟩
          rw [hut, ← hb, Differential.logDeriv_algebraMap]
        · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp u.2
          exact Or.inr ⟨ht0, b, by rw [hut, ← hb, DifferentialAlgebra.deriv_algebraMap]⟩
      have hd : t₁′ ∈ F₁ := by
        rcases hlogexp with ⟨b, -, hb⟩ | ⟨ht0, b, hb⟩
        · rw [hb]
          exact IntermediateField.algebraMap_mem _ _
        · have : t₁′ = t₁ * algebraMap K E b′ := by
            rw [← hb, Differential.logDeriv, mul_div_cancel₀ _ ht0]
          rw [this]
          exact mul_mem (IntermediateField.mem_adjoin_simple_self K t₁)
            (IntermediateField.algebraMap_mem _ _)
      have hB : ∀ x ∈ F₁, x′ ∈ F₁ :=
        adjoin_deriv_mem {t₁} fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hd
      let _ : Differential F₁ := restrictDifferential F₁ hB
      have : DifferentialAlgebra K F₁ := differentialAlgebra_restrict F₁ hB
      have : DifferentialAlgebra F₁ E := differentialAlgebra_restrict_top F₁ hB
      set g := IntermediateField.AdjoinSimple.gen K t₁
      have hgL : (g : E) = t₁ := rfl
      have hderiv : ∀ x : F₁, ((x′ : F₁) : E) = (x : E)′ := fun _ => rfl
      have htrg : Transcendental K g := fun hg => halg (IntermediateField.isAlgebraic_iff.mp hg)
      rcases hlogexp with ⟨b, hb0, hb⟩ | ⟨ht0, b, hb⟩
      · refine amalg_combine φ (amalg_monomial (C (Differential.logDeriv b)) g htrg
          (adjoin_adjoinSimple_gen_eq_top t₁) (Subtype.ext ?_) (Or.inl ⟨b, hb0, rfl⟩) φ hφ)
          (fun φ₁ hφ₁ => ih T' hT'n φ₁ hφ₁)
        rw [hderiv, hgL, hb, aeval_C]
        rfl
      · refine amalg_combine φ (amalg_monomial (C b′ * X) g htrg
          (adjoin_adjoinSimple_gen_eq_top t₁) (Subtype.ext ?_) (Or.inr ⟨b, rfl⟩) φ hφ)
          (fun φ₁ hφ₁ => ih T' hT'n φ₁ hφ₁)
        rw [hderiv, hgL, map_mul, aeval_C, aeval_X, IntermediateField.coe_mul, hgL]
        have : t₁′ = t₁ * algebraMap K E b′ := by
          rw [← hb, Differential.logDeriv, mul_div_cancel₀ _ ht0]
        rw [this, mul_comm]
        rfl

end Step

end Risch.S2b

namespace Risch.S2b

open Risch Polynomial
open scoped Differential

universe w

section Consequences

/-- **An elementary integral survives a differential map** `φ : K → M` (no hypothesis on the
constants): `exists_amalg` carries the antiderivative into an elementary tower over `M`. -/
theorem anyConstants_map {K M : Type w} [Field K] [CharZero K] [Differential K] [Field M]
    [Differential M] (φ : K →+* M) (hφ : ∀ x, φ x′ = (φ x)′) {f : K}
    (h : HasElementaryIntegralAnyConstants K f) : HasElementaryIntegralAnyConstants M (φ f) := by
  obtain ⟨E, _, _, _, _, ⟨T⟩, g, hg⟩ := h
  obtain ⟨M', _, _, _, _, hT', χ, hχ, hag⟩ := exists_amalg T.n T rfl φ hφ
  exact ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, hT', χ g, by
    rw [← hχ, hg, hag]⟩

/-- **Descent along a tower** (`anyConstants_of_tower` with `ElementaryTower.trans`). -/
theorem anyConstants_descend {K L : Type w} [Field K] [Field L] [Differential K] [Differential L]
    [Algebra K L] [DifferentialAlgebra K L] (TL : ElementaryTower K L) {f : K}
    (h : HasElementaryIntegralAnyConstants L (algebraMap K L f)) :
    HasElementaryIntegralAnyConstants K f := by
  obtain ⟨E, _, _, _, _, ⟨TE⟩, g, hg⟩ := h
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : DifferentialAlgebra K E := ⟨fun a => by
    change (algebraMap L E (algebraMap K L a))′ = algebraMap L E (algebraMap K L a′)
    rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap]⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨ElementaryTower.trans TL TE⟩, g, by rw [hg]; rfl⟩

variable {M : Type w} [Field M] [CharZero M] [Differential M]

omit [CharZero M] in
/-- `0` has an elementary integral. -/
theorem anyConstants_zero : HasElementaryIntegralAnyConstants M 0 :=
  ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, nonempty_tower_self M, 0,
    by simp⟩

/-- **Sums** (no hypothesis on the constants): `b`'s integral is carried into `a`'s extension
(`anyConstants_map`), and the towers compose. -/
theorem anyConstants_add {a b : M} (ha : HasElementaryIntegralAnyConstants M a)
    (hb : HasElementaryIntegralAnyConstants M b) : HasElementaryIntegralAnyConstants M (a + b) := by
  obtain ⟨E, _, _, _, _, ⟨T⟩, g, hg⟩ := ha
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap M E).injective
  obtain ⟨E', _, _, _, _, ⟨T'⟩, g', hg'⟩ :=
    anyConstants_map (algebraMap M E) (fun x => (DifferentialAlgebra.deriv_algebraMap x).symm) hb
  let _ : Algebra M E' := ((algebraMap E E').comp (algebraMap M E)).toAlgebra
  have : IsScalarTower M E E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : DifferentialAlgebra M E' := ⟨fun x => by
    change (algebraMap E E' (algebraMap M E x))′ = algebraMap E E' (algebraMap M E x′)
    rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap]⟩
  refine ⟨E', inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨ElementaryTower.trans T T'⟩, algebraMap E E' g + g', ?_⟩
  rw [Derivation.map_add, DifferentialAlgebra.deriv_algebraMap, hg, hg', map_add]
  rfl

omit [CharZero M] in
/-- **A constant multiple.** -/
theorem anyConstants_const_mul {a c : M} (hc : c′ = 0) (ha : HasElementaryIntegralAnyConstants M a) :
    HasElementaryIntegralAnyConstants M (c * a) := by
  obtain ⟨E, _, _, _, _, hT, g, hg⟩ := ha
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hT, algebraMap M E c * g, ?_⟩
  rw [Derivation.leibniz, DifferentialAlgebra.deriv_algebraMap, hc, hg, map_zero, smul_zero,
    add_zero, smul_eq_mul, map_mul, mul_comm]

/-- **Finite sums.** -/
theorem anyConstants_sum {ι : Type*} (s : Finset ι) (a : ι → M)
    (h : ∀ i ∈ s, HasElementaryIntegralAnyConstants M (a i)) :
    HasElementaryIntegralAnyConstants M (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using anyConstants_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact anyConstants_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Consequences

end Risch.S2b
