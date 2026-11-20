import Risch.G5.RepExt
import Risch.G5.PrinComplete
import Risch.G5.DiscRoots
import Risch.G5.OCEquiv

/-!
# ADR 0038 amendment G, W2 (G-S2): a checked witness for every unramified place

For a place `v` of `OC C` over a monic irreducible `π` coprime to `f`:
* its residue field is finite over `ℚ`, so `ℚ[z]/(μ)` for the minimal polynomial `μ` of a primitive
  element (`exists_resField`), with a surjection `φ : OC C → ℚ[z]/(μ)` of kernel `v`;
* `y(v) ≠ 0` (Bézout with `π`), so `Yⁿ = f(α + t)` has a Hensel root `Y` with `Y(0) = y(v)`; the
  witness `x = α + t`, `ys` = `Y`'s first `N` coefficients, Hensel index `N`, `z0` the next one,
  `dinv = 1/(n·ys₀^{n−1})`, `unif` the coordinates of `π(x)`, `resgen` those of a preimage of `θ`,
  is milestone 1's `extW` of a seed with no `y`-coefficients, whose Hensel conjuncts are
  `extW_hensel`'s (`exists_checked_of_resMap`);
* its readings are read off the series (`sord_eq_of_coeff`, `le_sord_of_coeff`), and every expansion
  of it has residue map `φ` (`ringHom_ext_OC`), so it names `v`.

G-S1 (W1, `checkIrrZ_complete`) is not yet available on this branch: its corollary for
`checkIrrQZ` is the hypothesis `hZ` of `exists_placeW_of`.
-/
namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain IntermediateField

section ResField

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f) (gw : GoodW)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf hgw in
/-- Every element of `OC C` is `Σ b_k(x) yᵏ`. -/
lemma exists_sum_OC (g : OC C) :
    ∃ b : Fin C.n → ℚ[X], g = ∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (b k) * yOC C ^ (k : ℕ) := by
  obtain ⟨b, hb⟩ := inR_of_regular C f hf gw hgw (g : FF C) (fun v => by
    show v.valuation (FF C) (algebraMap (OC C) (FF C) g) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v g)
  refine ⟨b, ?_⟩
  apply Subtype.ext
  rw [hb]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
  rfl

include hf hgw in
/-- Two ring homs out of `OC C` that agree on `ℚ[x]` and on `y` are equal. -/
lemma ringHom_ext_OC {R : Type*} [CommRing R] {g₁ g₂ : OC C →+* R}
    (h₁ : ∀ a : ℚ[X], g₁ (algebraMap ℚ[X] (OC C) a) = g₂ (algebraMap ℚ[X] (OC C) a))
    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ := by
  refine RingHom.ext fun z => ?_
  obtain ⟨b, rfl⟩ := exists_sum_OC C f hf gw hgw z
  simp only [map_sum, map_mul, map_pow, h₁, h₂]

/-- A finite extension of `ℚ` is `ℚ[z]/(μ)` for a monic irreducible `μ` (a primitive element). -/
lemma exists_kmu_equiv (κ : Type*) [Field κ] [Algebra ℚ κ] [FiniteDimensional ℚ κ] :
    ∃ μ : PQ, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      Nonempty (Kμ μ ≃+* κ) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ κ
  have hθint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  obtain ⟨μ, hμ⟩ : ∃ μ : PQ, CPolynomial.toPoly μ = minpoly ℚ θ := by
    refine ⟨CPolynomial.ringEquiv.symm (minpoly ℚ θ), ?_⟩
    have := CPolynomial.ringEquiv_apply (R := ℚ) (CPolynomial.ringEquiv.symm (minpoly ℚ θ))
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hirr : Irreducible (CPolynomial.toPoly μ) := by rw [hμ]; exact minpoly.irreducible hθint
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hirr⟩
  let Ψ : Kμ μ →+* κ := AdjoinRoot.lift (algebraMap ℚ κ) θ (by
    rw [hμ, ← aeval_def]; exact minpoly.aeval ℚ θ)
  have hΨ : ∀ a : ℚ[X], Ψ (AdjoinRoot.mk _ a) = aeval θ a := fun a => by
    rw [AdjoinRoot.lift_mk, aeval_def]
  have hΨs : Function.Surjective Ψ := by
    intro k
    have hk : k ∈ (ℚ⟮θ⟯).toSubalgebra := by rw [hθ]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨a, rfl⟩ := hk
    exact ⟨AdjoinRoot.mk _ a, hΨ a⟩
  exact ⟨μ, by rw [hμ]; exact minpoly.monic hθint, hirr,
    ⟨RingEquiv.ofBijective Ψ ⟨Ψ.injective, hΨs⟩⟩⟩

variable {C} in
include hf hgw in
/-- The residue field of a finite place over a nonzero `π` as `ℚ[z]/(μ)`. -/
theorem exists_resField (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ μ : PQ, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal := by
  classical
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  set q : OC C →+* (OC C ⧸ v.asIdeal) := Ideal.Quotient.mk v.asIdeal
  set ψ : ℚ[X] →+* (OC C ⧸ v.asIdeal) := q.comp (algebraMap ℚ[X] (OC C))
  set xb : (OC C ⧸ v.asIdeal) := ψ X
  set yb : (OC C ⧸ v.asIdeal) := q (yOC C)
  have hψ : ∀ a : ℚ[X], ψ a = aeval xb a := by
    intro a
    have : ψ = (aeval xb).toRingHom :=
      Polynomial.ringHom_ext (fun r => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact RingHom.congr_fun (RingHom.ext_rat (ψ.comp Polynomial.C) (algebraMap ℚ (OC C ⧸ v.asIdeal))) r)
        (by simp [xb])
    rw [this]; rfl
  have hπmem : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under ℚ[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  have hxint : IsIntegral ℚ xb := by
    refine ⟨CPolynomial.toPoly π, hπm, ?_⟩
    rw [← aeval_def, ← hψ]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hπmem
  have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    have h := aeval_yF_toPoly C
    rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    push_cast
    exact h
  have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
  have hyint : IsIntegral ℚ yb := by
    refine IsIntegral.of_pow hn ?_
    have : yb ^ C.n = aeval xb (CPolynomial.toPoly f) := by
      rw [← hψ]; show q _ ^ _ = q _; rw [← map_pow, hyn]
    rw [this]
    have hmem : aeval xb (CPolynomial.toPoly f) ∈ Algebra.adjoin ℚ {xb} :=
      Polynomial.aeval_mem_adjoin_singleton ℚ xb
    have hI := (Algebra.IsIntegral.adjoin (R := ℚ) (S := {xb}) (by simpa using hxint)).isIntegral
      ⟨_, hmem⟩
    simpa using hI.map (Algebra.adjoin ℚ {xb}).val
  -- `(OC C ⧸ v.asIdeal)` is generated by `x̄`, `ȳ`, so finite over `ℚ`
  have hymem : yb ∈ Algebra.adjoin ℚ ({xb, yb} : Set (OC C ⧸ v.asIdeal)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hxmem : ∀ a : ℚ[X], ψ a ∈ Algebra.adjoin ℚ ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := fun a => by
    rw [hψ]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (Polynomial.aeval_mem_adjoin_singleton ℚ xb)
  have htop : Algebra.adjoin ℚ ({xb, yb} : Set (OC C ⧸ v.asIdeal)) = ⊤ := by
    refine eq_top_iff.2 fun k _ => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨b, rfl⟩ := exists_sum_OC C f hf gw hgw g
    have : q (∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (b k) * yOC C ^ (k : ℕ)) =
        ∑ k : Fin C.n, ψ (b k) * yb ^ (k : ℕ) := by
      simp only [q, ψ, yb, map_sum, map_mul, map_pow, RingHom.comp_apply]
    show q _ ∈ _
    rw [this]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hxmem _) (Subalgebra.pow_mem _ hymem _)
  have hfin : Module.Finite ℚ (OC C ⧸ v.asIdeal) := by
    have h1 := Algebra.finite_adjoin_of_finite_of_isIntegral (R := ℚ) (s := ({xb, yb} : Set (OC C ⧸ v.asIdeal)))
      (Set.toFinite _) (by
        intro x hx
        rcases hx with h | h
        · rw [h]; exact hxint
        · rw [Set.mem_singleton_iff.1 h]; exact hyint)
    refine Module.Finite.of_surjective (Algebra.adjoin ℚ ({xb, yb} : Set (OC C ⧸ v.asIdeal))).val.toLinearMap ?_
    intro k
    have : k ∈ Algebra.adjoin ℚ ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := by rw [htop]; trivial
    exact ⟨⟨k, this⟩, rfl⟩
  obtain ⟨μ, hμm, hirr, ⟨e⟩⟩ := exists_kmu_equiv (OC C ⧸ v.asIdeal)
  refine ⟨μ, hμm, hirr, e.symm.toRingHom.comp q,
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]

end ResField

end Risch.G5
