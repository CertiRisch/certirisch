import Risch.GC.C5c.RiemannCost

/-!
# ADR 0065 C5c-2, L1b: the divisor of a polynomial `q ∈ F[x]` (§19.7)

The zeros of `q` in the affine chart: the prime factors of `q·OC`, with multiplicity. Their degrees add up to `n·deg q`
(`sum_finrank_factors`): `relNorm (q·OC) = (q)^n` (`Ideal.relNorm_algebraMap`), `relNorm P = (P ∩ F[x])^{f_P}`
(`Ideal.relNorm_eq_pow_of_isMaximal`), and comparing generators, `n·deg q = Σ_P f_P·deg(P ∩ F[x]) = Σ_P deg P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial UniqueFactorizationMonoid

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

local notation "A" => Polynomial F

section Norm

attribute [local instance] FractionRing.liftAlgebra

variable (C) in
/-- The fraction fields of `F[x]` and `OC` are separable (from `FF C / F(x)`). -/
lemma sep_fractionRing : Algebra.IsSeparable (FractionRing A) (FractionRing (K.OC C)) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv A (RatFunc F)).symm.toRingEquiv
    (FractionRing.algEquiv (K.OC C) (FF C)).symm.toRingEquiv ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  rw [← IsScalarTower.algebraMap_apply A (RatFunc F) (FF C), IsScalarTower.algebraMap_apply A (K.OC C) (FF C),
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing (K.OC C)),
    ← IsScalarTower.algebraMap_apply A (K.OC C) (FractionRing (K.OC C))]

/-- `relNorm P = (P ∩ F[x])^{f_P}`. -/
lemma relNorm_prime (P : Ideal (K.OC C)) [P.IsPrime] (hP0 : P ≠ ⊥) :
    Ideal.relNorm A P = (P.under A) ^ P.inertiaDeg A := by
  have := sep_fractionRing C
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have : (P.under A).IsMaximal := Ideal.IsMaximal.under A P
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under A)

end Norm

/-- The generator of `P ∩ F[x]`. -/
noncomputable def genUnder (P : Ideal (K.OC C)) : A := Submodule.IsPrincipal.generator (P.under A)

lemma span_genUnder (P : Ideal (K.OC C)) : Ideal.span {genUnder P} = P.under A :=
  Ideal.span_singleton_generator _

lemma genUnder_ne_zero (P : Ideal (K.OC C)) [P.IsPrime] (hP0 : P ≠ ⊥) : genUnder P ≠ 0 := by
  intro h
  have := span_genUnder P
  rw [h, Ideal.span_singleton_eq_bot.2 rfl] at this
  exact Ideal.under_ne_bot A hP0 this.symm

/-- `dim_F OC/P = deg (P ∩ F[x]) · f_P`. -/
lemma finrank_quot_prime (P : Ideal (K.OC C)) [P.IsPrime] (hP0 : P ≠ ⊥) :
    Module.finrank F (K.OC C ⧸ P) = (genUnder P).natDegree * P.inertiaDeg A := by
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have : (P.under A).IsMaximal := Ideal.IsMaximal.under A P
  have hg := genUnder_ne_zero P hP0
  let _ : Field (A ⧸ P.under A) := Ideal.Quotient.field _
  let _ : Algebra (A ⧸ P.under A) (K.OC C ⧸ P) := Ideal.Quotient.algebraOfLiesOver _ _
  have : IsScalarTower F (A ⧸ P.under A) (K.OC C ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  have e : (A ⧸ P.under A) ≃ₗ[F] AdjoinRoot (genUnder P) :=
    (Ideal.quotientEquivAlgOfEq F (span_genUnder P).symm).toLinearEquiv
  have hfr : Module.finrank F (A ⧸ P.under A) = (genUnder P).natDegree := by
    rw [e.finrank_eq, (AdjoinRoot.powerBasis hg).finrank, AdjoinRoot.powerBasis_dim]
  have : Module.Free (A ⧸ P.under A) (K.OC C ⧸ P) := Module.Free.of_divisionRing _ _
  have : Module.Free F (A ⧸ P.under A) := Module.Free.of_divisionRing _ _
  rw [Ideal.inertiaDeg_eq_of_isMaximal (P.under A), ← Module.finrank_mul_finrank F (A ⧸ P.under A), hfr]

/-- **L1b.** The degrees of the prime factors of `q·OC` (with multiplicity) add up to `n·deg q`. -/
theorem sum_finrank_factors (q : A) (hq : q ≠ 0) :
    ((normalizedFactors (Ideal.span {algebraMap A (K.OC C) q})).map
      fun P => Module.finrank F (K.OC C ⧸ P)).sum = Module.finrank (RatFunc F) (FF C) * q.natDegree := by
  classical
  set NF := normalizedFactors (Ideal.span {algebraMap A (K.OC C) q})
  have hq' : algebraMap A (K.OC C) q ≠ 0 := (map_ne_zero_iff _ (K.algebraMap_OC_injective C)).2 hq
  have hI : Ideal.span {algebraMap A (K.OC C) q} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hq'
  have hmem : ∀ P ∈ NF, P.IsPrime ∧ P ≠ ⊥ := fun P hP => by
    have hpr := prime_of_normalized_factor P hP
    exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
  -- the norm of `q·OC`, two ways
  have hprod : NF.prod = Ideal.span {algebraMap A (K.OC C) q} := associated_iff_eq.1 (prod_normalizedFactors hI)
  have h1 : Ideal.relNorm A (Ideal.span {algebraMap A (K.OC C) q}) = Ideal.span {q ^ Module.finrank (RatFunc F) (FF C)} := by
    have := Ideal.relNorm_algebraMap (K.OC C) (Ideal.span {q})
    rwa [Ideal.map_span, Set.image_singleton, K.finrank_OC, Ideal.span_singleton_pow] at this
  have h2 : Ideal.relNorm A NF.prod =
      Ideal.span {(NF.map fun P => genUnder P ^ P.inertiaDeg A).prod} := by
    rw [map_multiset_prod, ← Ideal.multiset_prod_span_singleton, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun P hP => ?_
    obtain ⟨hp, hP0⟩ := hmem P hP
    simp only [Function.comp_apply]
    rw [relNorm_prime P hP0, ← span_genUnder P, Ideal.span_singleton_pow]
  rw [hprod, h1] at h2
  have hdeg := Polynomial.natDegree_eq_of_degree_eq
    (Polynomial.degree_eq_degree_of_associated (Ideal.span_singleton_eq_span_singleton.1 h2))
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_multiset_prod _ ?_, Multiset.map_map] at hdeg
  · rw [hdeg]
    congr 1
    refine Multiset.map_congr rfl fun P hP => ?_
    obtain ⟨hp, hP0⟩ := hmem P hP
    simp only [Function.comp_apply, Polynomial.natDegree_pow]
    rw [finrank_quot_prime P hP0, mul_comm]
  · rw [Multiset.mem_map]
    rintro ⟨P, hP, h0⟩
    obtain ⟨hp, hP0⟩ := hmem P hP
    exact pow_ne_zero _ (genUnder_ne_zero P hP0) h0

end Risch.GC.C5c
