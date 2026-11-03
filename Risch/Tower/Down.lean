import Risch.Tower.Invariance
import Risch.Tower.Regular
import Risch.Monomial.Converse

/-!
# `down` (ADR 0005 P10a; Bronstein p.136)

* `hasElemAny_up`: elementary over `K` ⇒ over `K(t)` (algebraically closed constants).
* `hasElemAny_down_log`, `hasElemAny_down_exp`: `f ∈ K` elementary over `K(t)` ⇒ over `K`, for a
  regular log or exp monomial, through H3's `exists_liouville_form_log/exp` (Phase 2).
* **`down_iff`**, model form (P7.5 L-1, signed off in P10a): on the models `MO C m` of a regular
  tower.
-/
namespace Risch

open Polynomial
open scoped Differential

universe u

section Generic

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- Elementary over `K` ⇒ elementary over `K(t)` (with algebraically closed constants: through
the Liouville form and its converse). -/
theorem hasElemAny_up (η : K[X]) (hC : ConstantsAlgClosed K) {f : K}
    (h : HasElementaryIntegralAnyConstants K f) :
    HasElementaryIntegralAnyConstants (MonomialExt K η) (algebraMap K _ f) := by
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := liouville_anyConstants hC h
  refine (hasElementaryIntegral_of_liouville ⟨ι, inferInstance, fun i => algebraMap K _ (c i),
    fun i => by rw [DifferentialAlgebra.deriv_algebraMap, hc i, map_zero],
    fun i => algebraMap K _ (u i), algebraMap K _ v, ?_⟩).anyConstants
  rw [hf, map_add, map_sum, DifferentialAlgebra.deriv_algebraMap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Differential.logDeriv_algebraMap]

omit [CharZero K] in
/-- The constants of `K(t)` come from `K`: pick the preimage, a constant of `K`. -/
theorem exists_const_preimage {η : K[X]} (hnc : ModelNoNewConstants η) {ι : Type}
    (c : ι → MonomialExt K η) (hc : ∀ i, (c i)′ = 0) :
    ∃ c' : ι → K, (∀ i, (c' i)′ = 0) ∧ ∀ i, algebraMap K _ (c' i) = c i := by
  choose c' hc' using fun i => hnc (c i) (hc i)
  refine ⟨c', fun i => ?_, hc'⟩
  apply FaithfulSMul.algebraMap_injective K (MonomialExt K η)
  rw [map_zero, ← DifferentialAlgebra.deriv_algebraMap]
  change (algebraMap K (MonomialExt K η) (c' i))′ = 0
  rw [show algebraMap K (MonomialExt K η) (c' i) = c i from hc' i, hc i]

/-- **`down`, logarithmic step**: `f ∈ K` elementary over `K(log b)` ⇒ over `K`. -/
theorem hasElemAny_down_log (b : K) (hnc : ModelNoNewConstants (C (Differential.logDeriv b)))
    (hCE : ConstantsAlgClosed (MonomialExt K (C (Differential.logDeriv b)))) {f : K}
    (h : HasElementaryIntegralAnyConstants (MonomialExt K (C (Differential.logDeriv b)))
      (algebraMap K _ f)) :
    HasElementaryIntegralAnyConstants K f := by
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := liouville_anyConstants hCE h
  obtain ⟨c', hc', hcc⟩ := exists_const_preimage hnc c hc
  refine (hasElementaryIntegral_of_liouville ?_).anyConstants
  refine exists_liouville_form_log rfl hnc f c' hc' u v ?_
  simp only [← hcc] at hf
  exact hf

/-- **`down`, exponential step**: `f ∈ K` elementary over `K(exp b)` ⇒ over `K`. -/
theorem hasElemAny_down_exp (b : K) (hnc : ModelNoNewConstants (C b′ * X))
    (hCE : ConstantsAlgClosed (MonomialExt K (C b′ * X))) {f : K}
    (h : HasElementaryIntegralAnyConstants (MonomialExt K (C b′ * X)) (algebraMap K _ f)) :
    HasElementaryIntegralAnyConstants K f := by
  obtain ⟨ι, _, c, hc, u, v, hf⟩ := liouville_anyConstants hCE h
  obtain ⟨c', hc', hcc⟩ := exists_const_preimage hnc c hc
  refine (hasElementaryIntegral_of_liouville ?_).anyConstants
  refine exists_liouville_form_exp rfl hnc f c' hc' u v ?_
  simp only [← hcc] at hf
  exact hf

end Generic

/-- **`down_iff` (Bronstein p.136), model form** (ADR 0005, P7.5 L-1; signed off in P10a). For a
regular tower and its top step, `f ∈ MO C m` has an elementary integral over `MO C (m+1)` iff it
has one over `MO C m`. -/
theorem down_iff {m : ℕ} {T : Tower m} {s : Step m} (hreg : IsRegularTower (T.snoc s))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : MO C m) :
    (letI : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩;
      HasElementaryIntegralAnyConstants (MO C (m + 1)) (RatFunc.C f : RatFunc (MO C m))) ↔
    (letI : Differential (MO C m) := ⟨MD C T⟩; HasElementaryIntegralAnyConstants (MO C m) f) := by
  let _ : Differential (MO C m) := ⟨MD C T⟩
  have : CharZero (MO C m) := charZero_of_injective_algebraMap (algebraMap C (MO C m)).injective
  have : CharZero (MO C (m + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (m + 1))).injective
  have hCk := constantsAlgClosed_MO hreg.of_snoc C
  -- the model of the step is `MonomialExt (MO C m) η`, with the same derivation
  have key : ∀ (η : (MO C m)[X]),
      (∀ x : MO C (m + 1), MD C (T.snoc s) x =
        monomialDerivation (algebraMap (MO C m)[X] (RatFunc (MO C m)) η) x) →
      ((ModelNoNewConstants η → ConstantsAlgClosed (MonomialExt (MO C m) η) →
        HasElementaryIntegralAnyConstants (MonomialExt (MO C m) η)
          (algebraMap (MO C m) _ f) → HasElementaryIntegralAnyConstants (MO C m) f) →
      ((letI : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩;
        HasElementaryIntegralAnyConstants (MO C (m + 1)) (RatFunc.C f : RatFunc (MO C m))) ↔
        HasElementaryIntegralAnyConstants (MO C m) f)) := by
    intro η hD hdown
    let _ : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩
    let e : MO C (m + 1) ≃+* MonomialExt (MO C m) η := RingEquiv.refl (RatFunc (MO C m))
    have he : ∀ x, e (x′) = (e x)′ := hD
    have hCK : ConstantsAlgClosed (MO C (m + 1)) := constantsAlgClosed_MO hreg C
    have hCE := constantsAlgClosed_of_equiv e he hCK
    have hnc : ModelNoNewConstants η := fun y hy => by
      obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc s) hreg y ((hD y).trans hy)
      exact ⟨algC C m γ, by rw [← hγ, algebraMap_MO]; rfl⟩
    have hef : e (show MO C (m + 1) from RatFunc.C f) =
        algebraMap (MO C m) (MonomialExt (MO C m) η) f := by
      change RatFunc.C f = algebraMap (MO C m) (RatFunc (MO C m)) f
      rw [RatFunc.algebraMap_eq_C]
    refine (hasElementaryIntegralAnyConstants_congr e he hCK
      (show MO C (m + 1) from RatFunc.C f)).trans ?_
    rw [hef]
    exact ⟨hdown hnc hCE, hasElemAny_up η hCk⟩
  cases s with
  | log u hu =>
    refine key (Polynomial.C (Differential.logDeriv (emb C m u))) (fun x => ?_)
      (fun hnc hCE h => hasElemAny_down_log _ hnc hCE h)
    change monomialDerivation (RatFunc.C (emb C m (T.D u / u))) x = _
    rw [RatFunc.algebraMap_C, Differential.logDeriv, map_div₀, emb_D]
    rfl
  | exp b =>
    refine key (Polynomial.C (emb C m b)′ * X) (fun x => ?_)
      (fun hnc hCE h => hasElemAny_down_exp _ hnc hCE h)
    change monomialDerivation (RatFunc.C (emb C m (T.D b)) * RatFunc.X) x = _
    rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, emb_D]
    rfl

end Risch
