import Risch.G5.K.RedBridge
import Risch.G5.RiemDefs

/-!
# K0-3 step 4: Appendix D's class-A texts K0-H11, H12, H16, H17 and the pullback (`ptsKσ`, `liftDivK`)

Appendix D (amendment D, v3, section `HomsV2`), verbatim; names and binders as signed (the standing
exemption), shadowed names qualified `Risch.GC.K.x` (spelling only).

* `ptsKσ`, `liftDivK`: G5's `ptsK`, `liftDiv` over `K`, through `OverPlσ σp`.
* **K0-H11** `evK_algHomK`: `evKσ` commutes with a map `τ` over `σp`.
* **K0-H12** `overPl_conj_iffK`: `OverPlσ σp` is invariant under embeddings of `σp(K)(ξ, η)` over
  `σp(K)`. Proof: both sides say `e = 0` for the same `e` of `A = σp(K)(ξ, η)`, mapped by `σ'` resp.
  by the inclusion; both are injective and agree with `σp` on `K` (as `σp(K)`-algebra maps), so
  `Polynomial.hom_eval₂` moves the coefficients through them. No hypothesis on `σp`, `K` or `T`.
* **K0-H16** `liftDiv_ratKK`: the pullback is defined over `σp(K)`, pointwise from H12 (`ptsKσ` is the
  indicator of `OverPlσ` when the set is finite, and `0` otherwise, on both sides alike: no
  finiteness needed).
* **K0-H17** `liftDiv_algK`: a point in the pullback's support lies over a finite place `v`; a nonzero
  `π ∈ K[x]` in `v` (`Ideal.under_ne_bot_of_integral_mem`) vanishes at `ξ` through `σp`, so `ξ` is
  algebraic over `σp(K)`; `ηⁿ = f(ξ)` then makes `η` integral.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Polynomial CompPoly IsDedekindDomain

section HomsV2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **K0-H11 (G5 `evK_algHom`, class A).** `σ` is a map over `σ_p`: `τ ∘ algebraMap K A = σ_p`. -/
theorem evK_algHomK {T A : Type*} [Field T] [Field A] [Algebra K A] (σp : K →+* T) (τ : A →+* T)
    (hτ : τ.comp (algebraMap K A) = σp) {n : ℕ} (b : Fin n → Polynomial K) (x y : A) :
    evKσ σp b (τ x) (τ y) = τ (∑ k : Fin n, ((b k).map (algebraMap K A)).eval x * y ^ (k : ℕ)) := by
  rw [evKσ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Polynomial.eval_map, Polynomial.hom_eval₂, hτ]

/-- **K0-H12 (G5 `overPl_conj_iff`, class A).** `OverPl` is invariant under embeddings of
`σ_p(K)(ξ, η)` **over `σ_p(K)`** (`main`'s: `ℚ`-embeddings of `ℚ(ξ, η)`). -/
theorem overPl_conj_iffK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (v : Risch.GC.K.Place C) (ξ η : T)
    (σ' : IntermediateField.adjoin σp.fieldRange ({ξ, η} : Set T) →ₐ[σp.fieldRange] T) :
    OverPlσ σp C f v (some (σ' ⟨ξ, IntermediateField.subset_adjoin _ _ (by simp)⟩,
        σ' ⟨η, IntermediateField.subset_adjoin _ _ (by simp)⟩)) ↔
      OverPlσ σp C f v (some (ξ, η)) := by
  let k := σp.fieldRange
  let A := IntermediateField.adjoin k ({ξ, η} : Set T)
  let ξ' : A := ⟨ξ, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let η' : A := ⟨η, IntermediateField.subset_adjoin _ _ (by simp)⟩
  -- `K → A` through `σp(K) ⊆ A`
  let ρ : K →+* A := (algebraMap k A).comp (σp.codRestrict k σp.mem_fieldRange_self)
  -- any `k`-algebra map out of `A` agrees with `σp` on `K`
  have hρ : ∀ τ : A →ₐ[k] T, (τ : A →+* T).comp ρ = σp := fun τ => by
    ext a
    simp only [ρ, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes]
    rfl
  let ι : A →ₐ[k] T := A.val
  have hev : ∀ τ : A →ₐ[k] T, ∀ (n : ℕ) (b : Fin n → Polynomial K),
      evKσ σp b (τ ξ') (τ η') = τ (∑ i : Fin n, (b i).eval₂ ρ ξ' * η' ^ (i : ℕ)) := by
    intro τ n b
    rw [evKσ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    congr 1
    rw [show τ ((b i).eval₂ ρ ξ') = (τ : A →+* T) ((b i).eval₂ ρ ξ') from rfl, Polynomial.hom_eval₂,
      hρ τ]
    rfl
  have hcurve : ∀ τ : A →ₐ[k] T, (τ η') ^ C.n = (CPolynomial.toPoly f).eval₂ σp (τ ξ') ↔
      η' ^ C.n = (CPolynomial.toPoly f).eval₂ ρ ξ' := by
    intro τ
    show ((τ : A →+* T) η') ^ C.n = (CPolynomial.toPoly f).eval₂ σp ((τ : A →+* T) ξ') ↔ _
    rw [← hρ τ, ← Polynomial.hom_eval₂, ← map_pow]
    exact (τ : A →+* T).injective.eq_iff
  have hz : ∀ τ : A →ₐ[k] T, ∀ (n : ℕ) (b : Fin n → Polynomial K),
      evKσ σp b (τ ξ') (τ η') = 0 ↔ ∑ i : Fin n, (b i).eval₂ ρ ξ' * η' ^ (i : ℕ) = 0 := by
    intro τ n b
    rw [hev τ n b]
    exact map_eq_zero_iff _ (τ : A →+* T).injective
  rcases v with v | w
  · change _ ↔ OverPlσ σp C f (.inl v) (some (ι ξ', ι η'))
    simp only [OverPlσ]
    exact and_congr ((hcurve σ').trans (hcurve ι).symm)
      (forall_congr' fun z => forall_congr' fun b => imp_congr_right fun _ =>
        imp_congr_right fun _ => (hz σ' _ b).trans (hz ι _ b).symm)
  · simp [OverPlσ]

/-! #### v3 (review M-1′): maps hidden in Prop-valued definitions -/

open Classical in
/-- G5's `ptsK` over `K`: the points over `v`, with `OverPlσ`. -/
noncomputable def ptsKσ {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.Place C) : Option (T × T) →₀ ℤ :=
  if h : {P | OverPlσ σp C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- G5's `liftDiv` over `K`: the pullback of a divisor to the points over `T`. -/
noncomputable def liftDivK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (D : Risch.GC.K.Divisor C) : Option (T × T) →₀ ℤ :=
  D.sum fun v m => m • ptsKσ σp C f v

open Classical in
/-- `ptsKσ` pointwise: the indicator of `OverPlσ` if the set is finite, `0` otherwise. -/
lemma ptsKσ_apply {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.Place C) (P : Option (T × T)) :
    ptsKσ σp C f v P = if {P | OverPlσ σp C f v P}.Finite then
      (if OverPlσ σp C f v P then 1 else 0) else 0 := by
  unfold ptsKσ
  split_ifs with hfin hP
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQ; simp [hQ]
    · intro h; exact absurd (hfin.mem_toFinset.2 hP) h
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    have hQP : Q ≠ P := fun h => hP (h ▸ hfin.mem_toFinset.1 hQ)
    simp [hQP]
  · rfl

/-- `liftDivK` pointwise. -/
lemma liftDivK_applyσ {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (D : Risch.GC.K.Divisor C) (P : Option (T × T)) :
    liftDivK σp C f D P = ∑ v ∈ D.support, D v * ptsKσ σp C f v P := by
  rw [liftDivK, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [Finsupp.smul_apply, smul_eq_mul]

/-- **K0-H16 (G5 `liftDiv_ratK`, class A; v3).** The pullback is defined over `σ_p(K)` (`main`'s:
over `ℚ`; false over `K`, `unamended_liftDiv_ratK_false`). `RatK` is G5's, generic in `k`. -/
theorem liftDiv_ratKK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) :
    G5.RatK σp.fieldRange (liftDivK σp C f D) := by
  classical
  intro ξ η σ'
  rw [liftDivK_applyσ, liftDivK_applyσ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ptsKσ_apply, ptsKσ_apply, if_congr (overPl_conj_iffK σp C f v ξ η σ') rfl rfl]

/-- **K0-H17 (G5 `liftDiv_alg`; v3, review M-1′).** The points in the pullback's support are
integral over `σ_p(K)` (`main`'s: over `ℚ`, which over `K` needs `K` algebraic over `ℚ`). This is what
`exists_clear_poles` needs at `k := σ_p(K)`, `riemann_core`'s instantiation over `K`. -/
theorem liftDiv_algK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) (ξ η : T)
    (h : liftDivK σp C f D (some (ξ, η)) ≠ 0) :
    IsIntegral σp.fieldRange ξ ∧ IsIntegral σp.fieldRange η := by
  classical
  set k := σp.fieldRange
  let c : K →+* k := σp.codRestrict k σp.mem_fieldRange_self
  have hc : (algebraMap k T).comp c = σp := by ext a; rfl
  -- a place the point lies over
  obtain ⟨v, hv⟩ : ∃ v, OverPlσ σp C f v (some (ξ, η)) := by
    by_contra hno
    push_neg at hno
    refine h ?_
    rw [liftDivK_applyσ]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ptsKσ_apply, if_neg (hno v)]
    split_ifs <;> simp
  rcases v with v | w
  · obtain ⟨hon, hvan⟩ := hv
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hint : IsIntegral (Polynomial K) a := Algebra.IsIntegral.isIntegral a
    obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem ha0 ha hint)
    have hπv : algebraMap (Polynomial K) (Risch.GC.K.OC C) π ∈ v.asIdeal := hπ
    have hval : Risch.GC.K.Place.val C (.inl v) (algebraMap (Polynomial K) (FF C) π) < 1 := by
      show v.valuation (FF C) (algebraMap (Polynomial K) (FF C) π) < 1
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (Risch.GC.K.OC C) (FF C),
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hπv
    have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
    have h0 := hvan _ _ (inR_polyBK C π) hval
    have hπξ : π.eval₂ σp ξ = 0 := by
      rw [← h0, evKσ, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [G5.polyB]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [G5.polyB, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hξ : IsIntegral k ξ := by
      refine IsAlgebraic.isIntegral ⟨π.map c, Polynomial.map_ne_zero hπ0, ?_⟩
      rw [aeval_def, eval₂_map, hc, hπξ]
    refine ⟨hξ, IsIntegral.of_pow hn ?_⟩
    rw [hon, ← hc, ← eval₂_map, ← aeval_def]
    have := (aeval (⟨ξ, hξ⟩ : integralClosure k T) ((CPolynomial.toPoly f).map c)).2
    rw [Polynomial.aeval_subalgebra_coe] at this
    exact (mem_integralClosure_iff k T).1 this
  · exact absurd hv (by simp [OverPlσ])

end HomsV2

end Risch.G5.K
