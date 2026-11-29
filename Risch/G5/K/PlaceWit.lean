import Risch.GC.K.RepExt
import Risch.GC.K.PrinCompleteG5
import Risch.G5.K.DiscRoots
import Risch.G5.K.OCEquiv

/-!
# ADR 0058 part A S2: a checked witness for every unramified place, over `K` (G5 `PlaceWit`)

`main`'s G-S2 (W2) over `K`, for route (a)'s `K`-side closure (ADR 0058 §4, D6). ADR 0057 Appendix D's
signed texts, verbatim (names and binders as signed; `superF` qualified, spelling only):
* **K0-H5 `ringHom_ext_OCK`**: two maps out of `OC C` agreeing on `K[x]` and on `y` are equal;
* **K0-H14 `exists_kmu_equivK`**: a finite extension of `K` is `K[z]/(μ)` as a `K`-algebra;
* **K0-H13 `exists_resFieldK`**: the residue field of a finite place, with a `K`-linear surjection;
* **K0-H6 `exists_checked_of_resMapK`**: a `K`-linear surjection `φ : OC → K(θ)` has a checked witness
  naming its kernel (`main`'s `exists_checked_of_resMap_of`; `main` used `ℚ →+* _`'s uniqueness where
  this uses `φ`'s `K`-linearity, and builds the expansion's `K`-linearity, amendment B, as
  `Risch.GC.K.exists_expansion` does).

`exists_placeW_of_ofK` (G-S2 over `K`) takes the certificate system's completeness on monic irreducibles
as its hypothesis `hZ` (`main`: G-S1's corollary for `checkIrrQZ`). The rest (`exists_sum_OC`, the `sord`
readings, `seedW`, `fPS_seedW`, `ev2_eq_aeval`) are `main`'s over `K`.
-/
set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly IsDedekindDomain IntermediateField

section ResField

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : (Poly K)) (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf hgw in
/-- Every element of `Risch.GC.K.OC C` is `Σ b_k(x) yᵏ`. -/
lemma exists_sum_OC (g : Risch.GC.K.OC C) :
    ∃ b : Fin C.n → K[X], g = ∑ k : Fin C.n, algebraMap K[X] (Risch.GC.K.OC C) (b k) * Risch.GC.K.yOC C ^ (k : ℕ) := by
  obtain ⟨b, hb⟩ := inR_of_regularK C f hf gw hgw (g : FF C) (fun v => by
    show v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) g) ≤ 1
    exact HeightOneSpectrum.valuation_le_one v g)
  refine ⟨b, ?_⟩
  apply Subtype.ext
  rw [hb]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
  rfl

-- `map_sum` on maps out of `OC C`: instance search at a general `K` (as K0-3's `DiscRoots`, `RiemPlace`)
set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H5 (G5 `ringHom_ext_OC`, class A: the agreement is inside the `K[X]` hypothesis).** -/
theorem ringHom_ext_OCK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {R : Type*} [CommRing R] {g₁ g₂ : OC C →+* R}
    (h₁ : ∀ a : Polynomial K, g₁ (algebraMap (Polynomial K) (OC C) a) =
      g₂ (algebraMap (Polynomial K) (OC C) a))
    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ := by
  refine RingHom.ext fun z => ?_
  obtain ⟨b, rfl⟩ := exists_sum_OC C f hf gw hgw z
  rw [map_sum g₁, map_sum g₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul g₁, map_mul g₂, map_pow g₁, map_pow g₂, h₁, h₂]

/-- **K0-H14 (G5 `exists_kmu_equiv`, the existential form).** A finite extension of `K` is
`K[z]/(μ)` **as a `K`-algebra**. -/
theorem exists_kmu_equivK (κ : Type*) [Field κ] [Algebra K κ] [FiniteDimensional K κ] :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      Nonempty (Kμ μ ≃ₐ[K] κ) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K κ
  have hθint : IsIntegral K θ := IsIntegral.of_finite K θ
  obtain ⟨μ, hμ⟩ : ∃ μ : (Poly K), CPolynomial.toPoly μ = minpoly K θ := by
    refine ⟨CPolynomial.ringEquiv.symm (minpoly K θ), ?_⟩
    have := CPolynomial.ringEquiv_apply (R := K) (CPolynomial.ringEquiv.symm (minpoly K θ))
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hirr : Irreducible (CPolynomial.toPoly μ) := by rw [hμ]; exact minpoly.irreducible hθint
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hirr⟩
  let Ψ : Risch.GC.K.Kμ μ →ₐ[K] κ := AdjoinRoot.liftAlgHom (CPolynomial.toPoly μ) (Algebra.ofId K κ) θ (by
    rw [hμ]; exact minpoly.aeval K θ)
  have hΨ : ∀ a : K[X], Ψ (AdjoinRoot.mk _ a) = aeval θ a := fun a => by
    simp only [Ψ, AdjoinRoot.liftAlgHom_mk, aeval_def]; rfl
  have hΨs : Function.Surjective Ψ := by
    intro k
    have hk : k ∈ (K⟮θ⟯).toSubalgebra := by rw [hθ]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨a, rfl⟩ := hk
    exact ⟨AdjoinRoot.mk _ a, hΨ a⟩
  exact ⟨μ, by rw [hμ]; exact minpoly.monic hθint, hirr,
    ⟨AlgEquiv.ofBijective Ψ ⟨Ψ.toRingHom.injective, hΨs⟩⟩⟩

-- as `ringHom_ext_OCK`
set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H13 (G5 `exists_resField`, the existential form).** The promised map is `K`-linear
(review M-1: the rule covers maps quantified existentially; `exists_checked_of_resMapK` needs it). -/
theorem exists_resFieldK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
        ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ μ) a := by
  classical
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  set q : OC C →ₐ[K] (OC C ⧸ v.asIdeal) := Ideal.Quotient.mkₐ K v.asIdeal
  set ψ : K[X] →ₐ[K] (OC C ⧸ v.asIdeal) := q.comp (IsScalarTower.toAlgHom K K[X] (OC C))
  set xb : (OC C ⧸ v.asIdeal) := ψ X
  set yb : (OC C ⧸ v.asIdeal) := q (yOC C)
  have hψ : ∀ a : K[X], ψ a = aeval xb a := by
    intro a
    have : ψ = aeval xb := Polynomial.algHom_ext (by simp [xb])
    rw [this]
  have hψq : ∀ a : K[X], ψ a = q (algebraMap K[X] (OC C) a) := fun a => rfl
  have hπmem : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  have hxint : IsIntegral K xb := by
    refine ⟨CPolynomial.toPoly π, hπm, ?_⟩
    rw [← aeval_def, ← hψ, hψq]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hπmem
  have hyn : yOC C ^ C.n = algebraMap K[X] (OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    have h := aeval_yF_toPolyK (C := C)
    rw [toPoly_of_superFK (C := C) hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    push_cast
    exact h
  have hn : 0 < C.n := by have := two_le_n_of_superFK hf; omega
  have hyint : IsIntegral K yb := by
    refine IsIntegral.of_pow hn ?_
    have : yb ^ C.n = aeval xb (CPolynomial.toPoly f) := by
      rw [← hψ, hψq]; show q _ ^ _ = q _; rw [← map_pow, hyn]
    rw [this]
    have hmem : aeval xb (CPolynomial.toPoly f) ∈ Algebra.adjoin K {xb} :=
      Polynomial.aeval_mem_adjoin_singleton K xb
    have hI := (Algebra.IsIntegral.adjoin (R := K) (S := {xb}) (by simpa using hxint)).isIntegral
      ⟨_, hmem⟩
    simpa using hI.map (Algebra.adjoin K {xb}).val
  have hymem : yb ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hxmem : ∀ a : K[X], ψ a ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := fun a => by
    rw [hψ]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (Polynomial.aeval_mem_adjoin_singleton K xb)
  have htop : Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) = ⊤ := by
    refine eq_top_iff.2 fun k _ => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨b, rfl⟩ := exists_sum_OC C f hf gw hgw g
    have : Ideal.Quotient.mk v.asIdeal
        (∑ k : Fin C.n, algebraMap K[X] (OC C) (b k) * yOC C ^ (k : ℕ)) =
        ∑ k : Fin C.n, ψ (b k) * yb ^ (k : ℕ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, hψq]; rfl
    rw [this]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hxmem _) (Subalgebra.pow_mem _ hymem _)
  have hfin : Module.Finite K (OC C ⧸ v.asIdeal) := by
    have h1 := Algebra.finite_adjoin_of_finite_of_isIntegral (R := K)
      (s := ({xb, yb} : Set (OC C ⧸ v.asIdeal))) (Set.toFinite _) (by
        intro x hx
        rcases hx with h | h
        · rw [h]; exact hxint
        · rw [Set.mem_singleton_iff.1 h]; exact hyint)
    refine Module.Finite.of_surjective
      (Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal))).val.toLinearMap ?_
    intro k
    have : k ∈ Algebra.adjoin K ({xb, yb} : Set (OC C ⧸ v.asIdeal)) := by rw [htop]; trivial
    exact ⟨⟨k, this⟩, rfl⟩
  haveI := hfin
  obtain ⟨μ, hμm, hirr, ⟨e⟩⟩ := exists_kmu_equivK (K := K) (OC C ⧸ v.asIdeal)
  refine ⟨μ, hμm, hirr, (e.symm.toRingEquiv.toRingHom).comp (Ideal.Quotient.mk v.asIdeal),
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, ?_, fun a => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  · show e.symm (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (OC C) (Polynomial.C a))) = _
    rw [← AlgEquiv.commutes e.symm a]
    congr 1

end ResField

/-! ## Readings of `sord` from a known series -/

section SordRead

variable {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- `sord` reads the order of an approximated series, when it is visible. -/
lemma sord_eq_of_coeff {L T o : ℕ} {s : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} (hS : Risch.GC.K.Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (ho : PowerSeries.coeff o S ≠ 0) (hL : o < L)
    (hT : o < T) : sord μ T s = o := by
  obtain ⟨hs0, hso⟩ := Risch.GC.K.sord_approx hμ (T := T) hS
  rcases lt_trichotomy (sord μ T s) o with hlt | heq | hgt
  · exact absurd (h0 _ hlt) (hso (by omega) (by omega))
  · exact heq
  · exact absurd (hs0 o hgt hL) ho

include hμ in
/-- A lower bound for `sord` from vanishing coefficients. -/
lemma le_sord_of_coeff {L T o : ℕ} {s : List (Poly K)} {S : PowerSeries (Risch.GC.K.Kμ μ)} (hS : Risch.GC.K.Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (hL : o ≤ L) (hT : o ≤ T) : o ≤ sord μ T s := by
  obtain ⟨-, hso⟩ := Risch.GC.K.sord_approx hμ (T := T) hS
  by_contra hlt
  exact hso (by omega) (by omega) (h0 _ (by omega))

end SordRead

/-! ## The witness of a place, from its residue map -/

/-- The seed of the witness of a place (proof side): `x = α + t`, no `y`-coefficients, Hensel
index `0`, root `y0`. -/
noncomputable abbrev seedW (cπ : W) (μ : (Poly K)) (cμ : W) (α y0 dinv : (Poly K)) (u r : List (Poly K)) :
    (PlaceWK K W) :=
  { πIrr := cπ, μ := μ, μIrr := cμ, α := α, e := 1, c := 1, cinv := 1, ys := [], M := 0, z0 := y0,
    dinv := dinv, unif := u, resgen := r }

section CoreSeries

variable (C : Curve K) {cπ : W} {μ : (Poly K)} {cμ : W} {α y0 dinv : (Poly K)} {u r : List (Poly K)}

/-- `Σ_{i ≤ n} aᵢ Yⁱ` is the curve's polynomial. -/
lemma sum_coefA : ∑ i ∈ Finset.range (C.n + 1),
    Polynomial.C (CPolynomial.toPoly (Risch.GC.K.coefA C i)) * (Polynomial.X : (K[X])[X]) ^ i = C.toPoly := by
  rw [Finset.sum_range_succ, Curve.toPoly, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Risch.GC.K.coefA, if_pos rfl, ite_true, CPolynomial.toPoly_one, map_one, one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Risch.GC.K.coefA, (Finset.mem_range.1 hi).ne]

/-- The seed's `f(x(t), Z)` is the curve's polynomial over `K[x(t)]`. -/
lemma fPS_seedW : Risch.GC.K.fPS C (seedW cπ μ cμ α y0 dinv u r) =
    C.toPoly.map (Polynomial.aeval (Risch.GC.K.xPS (seedW cπ μ cμ α y0 dinv u r))).toRingHom := by
  have hyZ : Risch.GC.K.yZ (seedW cπ μ cμ α y0 dinv u r) = Polynomial.X := by
    have : Risch.GC.K.yPS (seedW cπ μ cμ α y0 dinv u r) = 0 := by
      ext k; simp [Risch.GC.K.yPS, lget]
    simp [Risch.GC.K.yZ, this]
  rw [Risch.GC.K.fPS, hyZ, Risch.GC.list_sum_range, ← sum_coefA C, Polynomial.map_sum]
  simp [Polynomial.map_mul, Polynomial.map_pow]

end CoreSeries

/-! ## The core construction -/

section Core

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : (Poly K)} (hf : Risch.GC.K.superF C = some f) (gw : (GoodWK K))
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {B : OrderBasis K} {mc : MaxCert K}
  (hB : checkMax C B mc = true)

/-- `x(t)`'s value at `0`: `Risch.GC.K.ev2` is `aeval` at `α`. -/
lemma ev2_eq_aeval (w : (PlaceWK K W)) (a : K[X]) : Risch.GC.K.ev2 w a = aeval (ev w.μ w.α) a := by
  rw [Risch.GC.K.ev2, aeval_def]

/-- An order-1 series, from the divisibility facts. -/
lemma order_eq_one_of_dvd {Kc : Type*} [Field Kc] {a : PowerSeries Kc} (h1 : PowerSeries.X ∣ a)
    (h2 : ¬ PowerSeries.X ^ 2 ∣ a) : a.order = (1 : ℕ) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨fun h0 => h2 (PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_), fun i hi => ?_⟩
  · rcases i with _ | _ | i
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 h1
    · exact h0
    · omega
  · obtain rfl : i = 0 := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 h1

/-- **K0-H6 (G5 `exists_checked_of_resMap`, class A).** A surjection `φ : OC → K(θ)` that is
`K`-linear has a checked witness naming its kernel. -/
theorem exists_checked_of_resMapK {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc)
    (hspan : OrderBasis.span C B = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)))
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1)
    (μ : Poly K) (cμ : W) (hμ : S.check μ cμ = true) (hμm : μ.leadingCoeff = 1)
    (φ : OC C →+* Risch.GC.K.Kμ μ) (hφs : Function.Surjective φ)
    (hK : ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ μ) a)
    (hπ0 : φ (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly π)) = 0)
    (α y0 : Poly K) (hx : φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = Risch.GC.K.ev μ α)
    (hy : φ (yOC C) = Risch.GC.K.ev μ y0) (hy0 : Risch.GC.K.ev μ y0 ≠ 0) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ Risch.GC.K.ev μ (lget w.ys 0) = Risch.GC.K.ev μ y0 := by
  classical
  have hB := hmax
  have hμm' := monic_of_lc hμm
  have hμirr := S.sound _ _ hμ
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hdeg : 0 < (CPolynomial.toPoly μ).natDegree := hμirr.natDegree_pos
  have : CharZero (Risch.GC.K.Kμ μ) :=
    charZero_of_injective_algebraMap (algebraMap K (Risch.GC.K.Kμ μ)).injective
  have hπirr := S.sound _ _ hπ
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hπφ := hπ0
  have hα := hx
  -- `φ` on `K[x]` is evaluation at `α` (constants: `hK`, the `K`-linearity; `main`'s used `ℚ →+* _`'s
  -- uniqueness)
  have hφa : ∀ a : K[X], φ (algebraMap K[X] (Risch.GC.K.OC C) a) = aeval (Risch.GC.K.ev μ α) a := by
    intro a
    have : φ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = (aeval (Risch.GC.K.ev μ α)).toRingHom :=
      Polynomial.ringHom_ext (fun q => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
        exact hK q)
        (by simp [hα])
    exact RingHom.congr_fun this a
  have hyn : Risch.GC.K.yOC C ^ C.n = algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    have h := aeval_yF_toPolyK C
    rw [toPoly_of_superFK C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    push_cast
    exact h
  have hyfn : ev μ y0 ^ C.n = aeval (ev μ α) (CPolynomial.toPoly f) := by
    rw [← hy, ← map_pow, hyn, hφa]
  have hπα : aeval (ev μ α) (CPolynomial.toPoly π) = 0 := by rw [← hφa, hπφ]
  -- the seed's Hensel data
  set D0 : Risch.GC.K.Kμ μ := (C.n : Risch.GC.K.Kμ μ) * ev μ y0 ^ (C.n - 1) with hD0
  have hD0ne : D0 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hy0)
  set dinv : (Poly K) := Risch.GC.K.liftK μ D0⁻¹
  have hdinv : D0 * ev μ dinv = 1 := by rw [Risch.GC.K.ev_liftK]; exact mul_inv_cancel₀ hD0ne
  -- coordinates of `π(x)` and of a preimage of `θ`
  obtain ⟨uπ, -, huπ⟩ := Risch.GC.K.exists_coords_of hB hspan _ (algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly π)).2
  obtain ⟨rr, hrr⟩ := hφs (AdjoinRoot.root (CPolynomial.toPoly μ))
  obtain ⟨ur, -, hur⟩ := Risch.GC.K.exists_coords_of hB hspan _ rr.2
  have hzπ : Risch.GC.K.zOC hmax uπ = algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly π) := Subtype.ext huπ
  have hzr : Risch.GC.K.zOC hmax ur = rr := Subtype.ext hur
  -- the seed and its root `Y`
  set Sd := seedW cπ μ cμ α y0 dinv uπ ur with hS
  set F0 := Risch.GC.K.fPS C Sd with hF0
  have hF0e : F0 = Polynomial.X ^ C.n -
      Polynomial.C (aeval (Risch.GC.K.xPS Sd) (CPolynomial.toPoly f)) := by
    rw [hF0, fPS_seedW, toPoly_of_superFK C hf]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcc : ∀ a : K[X], PowerSeries.constantCoeff (aeval (Risch.GC.K.xPS Sd) a) = aeval (ev μ α) a := fun a =>
    (Risch.GC.K.constantCoeff_rhoW (w := Sd) le_rfl a).trans (ev2_eq_aeval Sd a)
  have hF0bar : F0.map PowerSeries.constantCoeff =
      Polynomial.X ^ C.n - Polynomial.C (aeval (ev μ α) (CPolynomial.toPoly f)) := by
    rw [hF0e, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hcc]
  have h₁ : (F0.map PowerSeries.constantCoeff).eval (ev μ y0) = 0 := by
    rw [hF0bar]; simp [hyfn]
  have h₂' : (F0.map PowerSeries.constantCoeff).derivative.eval (ev μ y0) = D0 := by
    rw [hF0bar, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hD0]
  obtain ⟨Y, hYr, hY0⟩ := PowerSeries.exists_root_hensel F0 (ev μ y0) h₁ (by rw [h₂']; exact hD0ne)
  -- the denominator's order
  set D : PowerSeries (Risch.GC.K.Kμ μ) := aeval (Risch.GC.K.xPS Sd) (CPolynomial.toPoly (denExcept B C.n C.n)) with hDdef
  have hDne : D ≠ 0 := Risch.GC.K.aeval_xPS_ne_zero (w := Sd)
    (show ev μ 1 ≠ 0 by rw [map_one]; exact one_ne_zero) le_rfl (Risch.GC.K.toPoly_denAll_ne_zero hmax)
  obtain ⟨o, ho⟩ : ∃ o : ℕ, D.order = o :=
    ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hDne).ne |>.imp fun _ h => h.symm
  obtain ⟨hDo, hD0'⟩ := PowerSeries.order_eq_nat.1 ho
  -- the witness at precision `N`
  set N := max N₀ (o + 2) with hN
  have hN1 : 1 ≤ N := by omega
  set W := Risch.GC.K.extW Sd Y N with hW
  have hWlen : W.ys.length = N := by rw [hW, Risch.GC.K.extW_ys_length, show Sd.ys.length = 0 from rfl, zero_add]
  have hWys : ∀ j < N, ev μ (lget W.ys j) = PowerSeries.coeff j Y := by
    intro j hj
    have := Risch.GC.K.lget_extW_ys (w := Sd) Y N j
    simp only [show Sd.ys.length = 0 from rfl, Nat.not_lt_zero, ite_false, zero_add, hj, ite_true,
      Nat.sub_zero] at this
    exact this
  have hhen := Risch.GC.K.extW_hensel (C := C) (w := Sd) hμm' hdeg F0 (by rw [show Sd.M = 0 from rfl, pow_zero, map_one, one_mul]) Y hYr.eq_zero hY0
    (by rw [h₂']; exact hdinv) N hN1
  -- the expansion of `W`
  have : Fact (Irreducible (CPolynomial.toPoly W.μ)) := ⟨hμirr⟩
  have hc : ev W.μ W.c ≠ 0 := by show ev μ 1 ≠ 0; rw [map_one]; exact one_ne_zero
  have he : 1 ≤ W.e := le_rfl
  have hys : 0 < W.ys.length := by omega
  have hYeq : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (Risch.GC.K.xPS W) (CPolynomial.toPoly (Risch.GC.K.coefA C i)) * Y ^ i = 0 := by
    have h := hYr.eq_zero
    rw [hF0, fPS_seedW, ← sum_coefA C, Polynomial.map_sum, Polynomial.eval_finsetSum] at h
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact h
  set ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ W.μ) := AdjoinRoot.lift (Risch.GC.K.epsQ hc he)
    (HahnSeries.ofPowerSeries ℤ _ Y) (Risch.GC.K.eval₂_toPolyK hc he Y hYeq) with hεdef
  have hε : Risch.GC.K.IsExpansion C W (RingEquiv.refl _) ε := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hεdef, xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X,
        Risch.GC.K.epsQ_algebraMap, Polynomial.aeval_X]
      ext g
      rw [HahnSeries.map_coeff]
      rfl
    · intro i hi
      rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff]
      exact (hWys i (by omega)).symm
    · rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff, hWlen]
      show _ = ev μ (Risch.GC.K.liftK μ (PowerSeries.coeff N Y))
      rw [Risch.GC.K.ev_liftK]
    · -- amendment B: `ε` is `K`-linear (as `Risch.GC.K.exists_expansion`)
      intro a
      rw [hεdef, IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, Risch.GC.K.epsQ_algebraMap,
        Polynomial.aeval_C]
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      rfl
  -- every expansion of `W` has residue map `φ`
  have hres : ∀ {ε' : FF C →+* LaurentSeries (Risch.GC.K.Kμ W.μ)} (hε' : Risch.GC.K.IsExpansion C W (RingEquiv.refl _) ε'),
      resW hε' = φ := by
    intro ε' hε'
    refine ringHom_ext_OCK C f hf gw hgw (fun a => ?_) ?_
    · rw [resW_algebraMapK hε' he, ev2_eq_aeval, hφa]
    · rw [resW_yOCK hε' hys, hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, hy]
  -- the readings at `T = N + 1`
  have hT : max (W.M + 1) (W.ys.length + 1) = N + 1 := by
    rw [hWlen, show W.M = 0 + N from rfl, zero_add, max_self]
  have hD' : Risch.GC.K.rhoW W (CPolynomial.toPoly (denExcept B C.n C.n)) = D := rfl
  have hodd : o + 2 ≤ N := le_max_right _ _
  -- the uniformizer
  have hπW : Risch.GC.K.ev2 W (CPolynomial.toPoly π) = 0 := by rw [ev2_eq_aeval]; exact hπα
  have hρπ : (Risch.GC.K.rhoW W (CPolynomial.toPoly π)).order = (1 : ℕ) := by
    have h1 := (Risch.GC.K.X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 1).2 le_rfl
    have h2 := (Risch.GC.K.X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 2).not.2 (by
      show ¬ 2 ≤ 1; omega)
    exact order_eq_one_of_dvd (by simpa using h1) h2
  have hu : sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 < W.ys.length ∧
    sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).1 =
      sord W.μ (max (W.M + 1) (W.ys.length + 1))
        (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 := by
    obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm' (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.unif
    have hmul := Risch.GC.K.sigma_zOC_mul hε hmax W.unif
    have hσ : Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax W.unif) = Risch.GC.K.rhoW W (CPolynomial.toPoly π) := by
      show Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax uπ) = _
      rw [hzπ, Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap]
    rw [hσ, hD'] at hmul
    have hord : (Risch.GC.K.rhoW W (CPolynomial.toPoly π) * D).order = (o + 1 : ℕ) := by
      rw [PowerSeries.order_mul, hρπ, ho]; push_cast; ring
    obtain ⟨hno, hn0⟩ := PowerSeries.order_eq_nat.1 hord
    rw [hmul] at hno hn0
    rw [hD'] at hd
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    have hsn := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hn hn0 hno
      (by rw [hWlen]; omega) (by rw [hT]; omega)
    rw [hsd, hsn]
    exact ⟨by omega, rfl⟩
  -- the residue generator
  have hr : (sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2 < W.ys.length ∧
      sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).1 ≥
        sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2) ∧
    nred W.μ (lget (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).1
        (sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2) -
      pXK * lget (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2
        (sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2)) = 0 := by
    obtain ⟨hn, hd⟩ := Risch.GC.K.elem_approx (B := B) hε hμm' (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.resgen
    have hmul := Risch.GC.K.sigma_zOC_mul hε hmax W.resgen
    have hσ : Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax W.resgen) = Risch.GC.K.sigmaW hε rr := by
      show Risch.GC.K.sigmaW hε (Risch.GC.K.zOC hmax ur) = _
      rw [hzr]
    rw [hσ, hD'] at hmul
    rw [hD'] at hd
    have hcc : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε rr) = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      show resW hε rr = _
      rw [hres hε, hrr]
    have hlow : ∀ j < o, PowerSeries.coeff j (Risch.GC.K.sigmaW hε rr * D) = 0 := by
      have hX : PowerSeries.X ^ o ∣ Risch.GC.K.sigmaW hε rr * D :=
        dvd_mul_of_dvd_right (PowerSeries.X_pow_dvd_iff.2 hD0') _
      exact PowerSeries.X_pow_dvd_iff.1 hX
    have hco := Risch.GC.K.constantCoeff_mul_coeff (a := Risch.GC.K.sigmaW hε rr) (b := D) rfl (o := o) hD0'
    rw [hmul] at hlow hco
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm' hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    rw [hsd]
    refine ⟨⟨by omega, le_sord_of_coeff hμm' hn hlow (by rw [hWlen]; omega)
      (by rw [hT]; omega)⟩, ?_⟩
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', map_sub, map_mul, hn o (by omega), hd o (by omega),
      ← hco, hcc]
    have : ev W.μ pXK = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      rw [Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
    rw [this, sub_self]
  -- `π(α) = 0` and `c·cinv = 1`
  have hαr : nred W.μ (sevalQ W.μ 1 π [W.α]).head! = 0 := by
    have hx : Risch.GC.K.Approx W.μ 1 [W.α] (PowerSeries.C (ev W.μ W.α)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm' le_rfl π hx 0 one_pos
    rw [Risch.GC.K.aeval_C_eq, PowerSeries.coeff_zero_C, ← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', h, hπW]
  have hcu : nred W.μ (W.c * W.cinv) = 1 :=
    Risch.GC.K.nred_eq_one hμm' hdeg (by show ev μ (1 * 1) = 1; rw [mul_one, map_one])
  have hcheck : checkPlaceK S C B π W = true := by
    simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπm, hμm⟩, hπ⟩, hμ⟩, he⟩, hαr⟩, hcu⟩, by rw [hWlen]; exact le_of_eq (zero_add N).symm⟩,
      hhen⟩, hu⟩, hr⟩
  -- the place
  obtain ⟨ε', hε', hval, -⟩ := Risch.GC.K.placeOf_spec hmax W hcheck
  have hplace : Risch.GC.K.placeOf W hcheck = RingHom.ker φ := by
    have hε'' := Classical.choose_spec (Risch.GC.K.exists_expansion S C B π W hcheck)
    show placeW hε'' = _
    rw [← Risch.GC.K.ker_resW hε'', hres hε'']
  refine ⟨W, hcheck, ⟨ε', hε', hplace ▸ hval⟩, rfl, ?_, rfl, rfl, ?_⟩
  · rw [hWlen]; exact le_max_left _ _
  · rw [hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]

end Core

/-! ## G-S2 (W2) -/

section Witnesses

/-- **G-S2 (W2; ADR 0038 amendment G) over `K`**, with the certificate system's completeness on monic
irreducibles as the hypothesis `hZ` (`main`'s: G-S1's corollary for `checkIrrQZ`). Every place over a
monic irreducible `π` coprime to `f` has a checked unramified witness, at any precision. (The witness
comes from K0-H6 at K0-H13's `K`-linear residue map.) -/
theorem exists_placeW_of_ofK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1) {B : OrderBasis K} {mc : MaxCert K}
    (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (hZ : ∀ m : Poly K, (CPolynomial.toPoly m).Monic → Irreducible (CPolynomial.toPoly m) →
      ∃ c : W, S.check m c = true)
    (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length := by
  obtain ⟨μ, hμm, hμirr, φ, hφs, hker, hK⟩ := exists_resFieldK C hf gw hgw π hπm v hv
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  obtain ⟨cπ, hcπ⟩ := hZ π hπm hπ
  obtain ⟨cμ, hcμ⟩ := hZ μ hμm hμirr
  have hlc : ∀ g : Poly K, (CPolynomial.toPoly g).Monic → g.leadingCoeff = 1 := fun g hg => by
    rw [CPolynomial.leadingCoeff_toPoly]; exact hg
  have hπv : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  have hπφ : φ (algebraMap K[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact hπv
  have hy0 : φ (yOC C) ≠ 0 := by
    intro h0
    have hy : yOC C ∈ v.asIdeal := by rw [← hker]; exact h0
    have hyn : yOC C ^ C.n = algebraMap K[X] (OC C) (CPolynomial.toPoly f) := by
      apply Subtype.ext
      have h := aeval_yF_toPolyK (C := C)
      rw [toPoly_of_superFK (C := C) hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      push_cast
      exact h
    have hn : C.n ≠ 0 := by have := two_le_n_of_superFK hf; omega
    have hfm : algebraMap K[X] (OC C) (CPolynomial.toPoly f) ∈ v.asIdeal :=
      hyn ▸ Ideal.pow_mem_of_mem _ hy _ (Nat.pos_of_ne_zero hn)
    obtain ⟨a, b, hab⟩ := hπf
    apply (v.isMaximal).ne_top
    rw [Ideal.eq_top_iff_one]
    have := congrArg (algebraMap K[X] (OC C)) hab
    rw [map_add, map_mul, map_mul, map_one] at this
    rw [← this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hπv) (Ideal.mul_mem_left _ _ hfm)
  obtain ⟨w, hw, hP, he, hN, -⟩ := exists_checked_of_resMapK hf gw hgw hB hspan π cπ hcπ (hlc π hπm)
    μ cμ hcμ (hlc μ hμm) φ hφs hK hπφ (Risch.GC.K.liftK μ (φ (algebraMap K[X] (OC C) X))) (Risch.GC.K.liftK μ (φ (yOC C)))
    (Risch.GC.K.ev_liftK μ _).symm (Risch.GC.K.ev_liftK μ _).symm (by rw [Risch.GC.K.ev_liftK]; exact hy0) N₀
  exact ⟨w, hw, hker ▸ hP, he, hN⟩

end Witnesses

end Risch.G5.K
