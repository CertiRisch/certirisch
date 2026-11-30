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

/-! ## Readings of `sord` from a known series -/

section SordRead

variable {μ : PQ} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- `sord` reads the order of an approximated series, when it is visible. -/
lemma sord_eq_of_coeff {L T o : ℕ} {s : List PQ} {S : PowerSeries (Kμ μ)} (hS : Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (ho : PowerSeries.coeff o S ≠ 0) (hL : o < L)
    (hT : o < T) : sord μ T s = o := by
  obtain ⟨hs0, hso⟩ := sord_approx hμ (T := T) hS
  rcases lt_trichotomy (sord μ T s) o with hlt | heq | hgt
  · exact absurd (h0 _ hlt) (hso (by omega) (by omega))
  · exact heq
  · exact absurd (hs0 o hgt hL) ho

include hμ in
/-- A lower bound for `sord` from vanishing coefficients. -/
lemma le_sord_of_coeff {L T o : ℕ} {s : List PQ} {S : PowerSeries (Kμ μ)} (hS : Approx μ L s S)
    (h0 : ∀ j < o, PowerSeries.coeff j S = 0) (hL : o ≤ L) (hT : o ≤ T) : o ≤ sord μ T s := by
  obtain ⟨-, hso⟩ := sord_approx hμ (T := T) hS
  by_contra hlt
  exact hso (by omega) (by omega) (h0 _ (by omega))

end SordRead

/-! ## The witness of a place, from its residue map -/

/-- The seed of the witness of a place (proof side): `x = α + t`, no `y`-coefficients, Hensel
index `0`, root `y0`. -/
noncomputable abbrev seedW (cπ : IrrCert) (zπ : Option Risch.NumField.ZCert) (μ : PQ) (cμ : IrrCert)
    (zμ : Option Risch.NumField.ZCert) (α y0 dinv : PQ) (u r : List PQ) : PlaceW :=
  { πIrr := cπ, μ := μ, μIrr := cμ, α := α, e := 1, c := 1, cinv := 1, ys := [], M := 0, z0 := y0,
    dinv := dinv, unif := u, resgen := r, πZ := zπ, μZ := zμ }

section CoreSeries

variable (C : Curve) {cπ : IrrCert} {zπ : Option Risch.NumField.ZCert} {μ : PQ} {cμ : IrrCert}
  {zμ : Option Risch.NumField.ZCert} {α y0 dinv : PQ} {u r : List PQ}

/-- `Σ_{i ≤ n} aᵢ Yⁱ` is the curve's polynomial. -/
lemma sum_coefA : ∑ i ∈ Finset.range (C.n + 1),
    Polynomial.C (CPolynomial.toPoly (coefA C i)) * (Polynomial.X : (ℚ[X])[X]) ^ i = C.toPoly := by
  rw [Finset.sum_range_succ, Curve.toPoly, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [coefA, if_pos rfl, ite_true, CPolynomial.toPoly_one, map_one, one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [coefA, (Finset.mem_range.1 hi).ne]

/-- The seed's `f(x(t), Z)` is the curve's polynomial over `ℚ[x(t)]`. -/
lemma fPS_seedW : fPS C (seedW cπ zπ μ cμ zμ α y0 dinv u r) =
    C.toPoly.map (Polynomial.aeval (xPS (seedW cπ zπ μ cμ zμ α y0 dinv u r))).toRingHom := by
  have hyZ : yZ (seedW cπ zπ μ cμ zμ α y0 dinv u r) = Polynomial.X := by
    have : yPS (seedW cπ zπ μ cμ zμ α y0 dinv u r) = 0 := by
      ext k; simp [yPS, lget]
    simp [yZ, this]
  rw [fPS, hyZ, list_sum_range, ← sum_coefA C, Polynomial.map_sum]
  simp [Polynomial.map_mul, Polynomial.map_pow]

end CoreSeries

/-! ## The core construction -/

section Core

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f) (gw : GoodW)
  (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {B : OrderBasis} {mc : MaxCert}
  (hB : checkMax C B mc = true)

/-- `x(t)`'s value at `0`: `ev2` is `aeval` at `α`. -/
lemma ev2_eq_aeval (w : PlaceW) (a : ℚ[X]) : ev2 w a = aeval (ev w.μ w.α) a := by
  rw [ev2, aeval_def]

/-- An order-1 series, from the divisibility facts. -/
lemma order_eq_one_of_dvd {K : Type*} [Field K] {a : PowerSeries K} (h1 : PowerSeries.X ∣ a)
    (h2 : ¬ PowerSeries.X ^ 2 ∣ a) : a.order = (1 : ℕ) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨fun h0 => h2 (PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_), fun i hi => ?_⟩
  · rcases i with _ | _ | i
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 h1
    · exact h0
    · omega
  · obtain rfl : i = 0 := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.X_dvd_iff.1 h1

include hf gw hgw in
/-- **The core construction.** A place witness for the kernel of a surjection `φ : OC → ℚ[z]/(μ)`
over `π`, with given representatives `α` of `φ(x)` and `y0 ≠ 0` of `φ(y)`, at any precision. -/
theorem exists_checked_of_resMap_of (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule) (π : PQ) (cπ : IrrCert) (zπ : Option Risch.NumField.ZCert)
    (hcπ : checkIrrQZ π cπ zπ = true) (μ : PQ) (cμ : IrrCert) (zμ : Option Risch.NumField.ZCert)
    (hcμ : checkIrrQZ μ cμ zμ = true) (φ : OC C →+* Kμ μ) (hφs : Function.Surjective φ)
    (hπφ : φ (algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π)) = 0) (α y0 : PQ)
    (hα : φ (algebraMap ℚ[X] (OC C) X) = ev μ α) (hy : φ (yOC C) = ev μ y0) (hy0 : ev μ y0 ≠ 0)
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ ev μ (lget w.ys 0) = ev μ y0 := by
  classical
  have hmax := hB
  have hμm := monic_of_checkIrrQZ hcμ
  have hμirr := irreducible_of_checkIrrQZ _ _ _ hcμ
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hdeg : 0 < (CPolynomial.toPoly μ).natDegree := hμirr.natDegree_pos
  have : CharZero (Kμ μ) := algebraRat.charZero _
  have hπirr := irreducible_of_checkIrrQZ _ _ _ hcπ
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  -- `φ` on `ℚ[x]` is evaluation at `α`
  have hφa : ∀ a : ℚ[X], φ (algebraMap ℚ[X] (OC C) a) = aeval (ev μ α) a := by
    intro a
    have : φ.comp (algebraMap ℚ[X] (OC C)) = (aeval (ev μ α)).toRingHom :=
      Polynomial.ringHom_ext (fun q => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact RingHom.congr_fun (RingHom.ext_rat ((φ.comp (algebraMap ℚ[X] (OC C))).comp
          Polynomial.C) (algebraMap ℚ (Kμ μ))) q)
        (by simp [hα])
    exact RingHom.congr_fun this a
  have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    apply Subtype.ext
    have h := aeval_yF_toPoly C
    rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    push_cast
    exact h
  have hyfn : ev μ y0 ^ C.n = aeval (ev μ α) (CPolynomial.toPoly f) := by
    rw [← hy, ← map_pow, hyn, hφa]
  have hπα : aeval (ev μ α) (CPolynomial.toPoly π) = 0 := by rw [← hφa, hπφ]
  -- the seed's Hensel data
  set D0 : Kμ μ := (C.n : Kμ μ) * ev μ y0 ^ (C.n - 1) with hD0
  have hD0ne : D0 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hy0)
  set dinv : PQ := liftK μ D0⁻¹
  have hdinv : D0 * ev μ dinv = 1 := by rw [ev_liftK]; exact mul_inv_cancel₀ hD0ne
  -- coordinates of `π(x)` and of a preimage of `θ`
  obtain ⟨uπ, -, huπ⟩ := exists_coords_of hB hspan _ (algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π)).2
  obtain ⟨rr, hrr⟩ := hφs (AdjoinRoot.root (CPolynomial.toPoly μ))
  obtain ⟨ur, -, hur⟩ := exists_coords_of hB hspan _ rr.2
  have hzπ : zOC hmax uπ = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) := Subtype.ext huπ
  have hzr : zOC hmax ur = rr := Subtype.ext hur
  -- the seed and its root `Y`
  set S := seedW cπ zπ μ cμ zμ α y0 dinv uπ ur with hS
  set F0 := fPS C S with hF0
  have hF0e : F0 = Polynomial.X ^ C.n -
      Polynomial.C (aeval (xPS S) (CPolynomial.toPoly f)) := by
    rw [hF0, fPS_seedW, toPoly_of_superF C hf]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcc : ∀ a : ℚ[X], PowerSeries.constantCoeff (aeval (xPS S) a) = aeval (ev μ α) a := fun a =>
    (constantCoeff_rhoW (w := S) le_rfl a).trans (ev2_eq_aeval S a)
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
  set D : PowerSeries (Kμ μ) := aeval (xPS S) (CPolynomial.toPoly (denExcept B C.n C.n)) with hDdef
  have hDne : D ≠ 0 := aeval_xPS_ne_zero (w := S)
    (show ev μ 1 ≠ 0 by rw [map_one]; exact one_ne_zero) le_rfl (toPoly_denAll_ne_zero hmax)
  obtain ⟨o, ho⟩ : ∃ o : ℕ, D.order = o :=
    ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hDne).ne |>.imp fun _ h => h.symm
  obtain ⟨hDo, hD0'⟩ := PowerSeries.order_eq_nat.1 ho
  -- the witness at precision `N`
  set N := max N₀ (o + 2) with hN
  have hN1 : 1 ≤ N := by omega
  set W := extW S Y N with hW
  have hWlen : W.ys.length = N := by rw [hW, extW_ys_length, show S.ys.length = 0 from rfl, zero_add]
  have hWys : ∀ j < N, ev μ (lget W.ys j) = PowerSeries.coeff j Y := by
    intro j hj
    have := lget_extW_ys (w := S) Y N j
    simp only [show S.ys.length = 0 from rfl, Nat.not_lt_zero, ite_false, zero_add, hj, ite_true,
      Nat.sub_zero] at this
    exact this
  have hhen := extW_hensel (C := C) (w := S) hμm hdeg F0 (by rw [show S.M = 0 from rfl, pow_zero, map_one, one_mul]) Y hYr.eq_zero hY0
    (by rw [h₂']; exact hdinv) N hN1
  -- the expansion of `W`
  have : Fact (Irreducible (CPolynomial.toPoly W.μ)) := ⟨hμirr⟩
  have hc : ev W.μ W.c ≠ 0 := by show ev μ 1 ≠ 0; rw [map_one]; exact one_ne_zero
  have he : 1 ≤ W.e := le_rfl
  have hys : 0 < W.ys.length := by omega
  have hYeq : ∑ i ∈ Finset.range (C.n + 1),
      Polynomial.aeval (xPS W) (CPolynomial.toPoly (coefA C i)) * Y ^ i = 0 := by
    have h := hYr.eq_zero
    rw [hF0, fPS_seedW, ← sum_coefA C, Polynomial.map_sum, Polynomial.eval_finsetSum] at h
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact h
  set ε : FF C →+* LaurentSeries (Kμ W.μ) := AdjoinRoot.lift (epsQ hc he)
    (HahnSeries.ofPowerSeries ℤ _ Y) (eval₂_toPolyK hc he Y hYeq) with hεdef
  have hε : IsExpansion C W (RingEquiv.refl _) ε := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hεdef, xF, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, ← RatFunc.algebraMap_X,
        epsQ_algebraMap, Polynomial.aeval_X]
      ext g
      rw [HahnSeries.map_coeff]
      rfl
    · intro i hi
      rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff]
      exact (hWys i (by omega)).symm
    · rw [hεdef, yF, AdjoinRoot.lift_root, HahnSeries.ofPowerSeries_apply_coeff, hWlen]
      show _ = ev μ (liftK μ (PowerSeries.coeff N Y))
      rw [ev_liftK]
  -- every expansion of `W` has residue map `φ`
  have hres : ∀ {ε' : FF C →+* LaurentSeries (Kμ W.μ)} (hε' : IsExpansion C W (RingEquiv.refl _) ε'),
      resW hε' = φ := by
    intro ε' hε'
    refine ringHom_ext_OC C f hf gw hgw (fun a => ?_) ?_
    · rw [resW_algebraMap hε' he, ev2_eq_aeval, hφa]
      rfl
    · rw [resW_yOC hε' hys, hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, hy]
  -- the readings at `T = N + 1`
  have hT : max (W.M + 1) (W.ys.length + 1) = N + 1 := by
    rw [hWlen, show W.M = 0 + N from rfl, zero_add, max_self]
  have hD' : rhoW W (CPolynomial.toPoly (denExcept B C.n C.n)) = D := rfl
  have hodd : o + 2 ≤ N := le_max_right _ _
  -- the uniformizer
  have hπW : ev2 W (CPolynomial.toPoly π) = 0 := by rw [ev2_eq_aeval]; exact hπα
  have hρπ : (rhoW W (CPolynomial.toPoly π)).order = (1 : ℕ) := by
    have h1 := (X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 1).2 le_rfl
    have h2 := (X_pow_dvd_rhoW_pi_iff (w := W) hπirr he hc hπW 2).not.2 (by
      show ¬ 2 ≤ 1; omega)
    exact order_eq_one_of_dvd (by simpa using h1) h2
  have hu : sord W.μ (max (W.M + 1) (W.ys.length + 1))
      (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 < W.ys.length ∧
    sord W.μ (max (W.M + 1) (W.ys.length + 1)) (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).1 =
      sord W.μ (max (W.M + 1) (W.ys.length + 1))
        (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.unif).2 + 1 := by
    obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.unif
    have hmul := sigma_zOC_mul hε hmax W.unif
    have hσ : sigmaW hε (zOC hmax W.unif) = rhoW W (CPolynomial.toPoly π) := by
      show sigmaW hε (zOC hmax uπ) = _
      rw [hzπ, sigmaW, sigma_algebraMap]
    rw [hσ, hD'] at hmul
    have hord : (rhoW W (CPolynomial.toPoly π) * D).order = (o + 1 : ℕ) := by
      rw [PowerSeries.order_mul, hρπ, ho]; push_cast; ring
    obtain ⟨hno, hn0⟩ := PowerSeries.order_eq_nat.1 hord
    rw [hmul] at hno hn0
    rw [hD'] at hd
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    have hsn := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm hn hn0 hno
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
      pX * lget (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2
        (sord W.μ (max (W.M + 1) (W.ys.length + 1))
          (W.elemSeries C B (max (W.M + 1) (W.ys.length + 1)) W.resgen).2)) = 0 := by
    obtain ⟨hn, hd⟩ := elem_approx (B := B) hε hμm (max (W.M + 1) (W.ys.length + 1)) (le_max_of_le_right (Nat.le_succ _)) W.resgen
    have hmul := sigma_zOC_mul hε hmax W.resgen
    have hσ : sigmaW hε (zOC hmax W.resgen) = sigmaW hε rr := by
      show sigmaW hε (zOC hmax ur) = _
      rw [hzr]
    rw [hσ, hD'] at hmul
    rw [hD'] at hd
    have hcc : PowerSeries.constantCoeff (sigmaW hε rr) = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      show resW hε rr = _
      rw [hres hε, hrr]
    have hlow : ∀ j < o, PowerSeries.coeff j (sigmaW hε rr * D) = 0 := by
      have hX : PowerSeries.X ^ o ∣ sigmaW hε rr * D :=
        dvd_mul_of_dvd_right (PowerSeries.X_pow_dvd_iff.2 hD0') _
      exact PowerSeries.X_pow_dvd_iff.1 hX
    have hco := constantCoeff_mul_coeff (a := sigmaW hε rr) (b := D) rfl (o := o) hD0'
    rw [hmul] at hlow hco
    have hsd := sord_eq_of_coeff (T := max (W.M + 1) (W.ys.length + 1)) hμm hd hD0' hDo
      (by rw [hT]; omega) (by rw [hT]; omega)
    rw [hsd]
    refine ⟨⟨by omega, le_sord_of_coeff hμm hn hlow (by rw [hWlen]; omega)
      (by rw [hT]; omega)⟩, ?_⟩
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, map_sub, map_mul, hn o (by omega), hd o (by omega),
      ← hco, hcc]
    have : ev W.μ pX = AdjoinRoot.root (CPolynomial.toPoly μ) := by
      rw [ev_apply, pX, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
    rw [this, sub_self]
  -- `π(α) = 0` and `c·cinv = 1`
  have hαr : nred W.μ (sevalQ W.μ 1 π [W.α]).head! = 0 := by
    have hx : Approx W.μ 1 [W.α] (PowerSeries.C (ev W.μ W.α)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := approx_sevalQ hμm le_rfl π hx 0 one_pos
    rw [aeval_C_eq, PowerSeries.coeff_zero_C, ← head!_eq_lget] at h
    rw [← ev_nred_eq_zero hμm, ev_nred hμm, h, hπW]
  have hcu : nred W.μ (W.c * W.cinv) = 1 :=
    nred_eq_one hμm hdeg (by show ev μ (1 * 1) = 1; rw [mul_one, map_one])
  have hcheck : checkPlace C B π W = true := by
    simp only [checkPlace, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hcπ, hcμ⟩, he⟩, hαr⟩, hcu⟩, by rw [hWlen]; exact le_of_eq (zero_add N).symm⟩,
      hhen⟩, hu⟩, hr⟩
  -- the place
  obtain ⟨ε', hε', hval, -⟩ := placeOf_spec hmax W hcheck
  have hplace : placeOf W hcheck = RingHom.ker φ := by
    have hε'' := Classical.choose_spec (exists_expansion C B π W hcheck)
    show placeW hε'' = _
    rw [← ker_resW hε'', hres hε'']
  refine ⟨W, hcheck, ⟨ε', hε', hplace ▸ hval⟩, rfl, ?_, rfl, rfl, ?_⟩
  · rw [hWlen]; exact le_max_left _ _
  · rw [hWys 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]

include hf gw hgw hB in
/-- **The core construction.** A place witness for the kernel of a surjection `φ : OC → ℚ[z]/(μ)`
over `π`, with given representatives `α` of `φ(x)` and `y0 ≠ 0` of `φ(y)`, at any precision. -/
theorem exists_checked_of_resMap (π : PQ) (cπ : IrrCert) (zπ : Option Risch.NumField.ZCert)
    (hcπ : checkIrrQZ π cπ zπ = true) (μ : PQ) (cμ : IrrCert) (zμ : Option Risch.NumField.ZCert)
    (hcμ : checkIrrQZ μ cμ zμ = true) (φ : OC C →+* Kμ μ) (hφs : Function.Surjective φ)
    (hπφ : φ (algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π)) = 0) (α y0 : PQ)
    (hα : φ (algebraMap ℚ[X] (OC C) X) = ev μ α) (hy : φ (yOC C) = ev μ y0) (hy0 : ev μ y0 ≠ 0)
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ ev μ (lget w.ys 0) = ev μ y0 := by
  classical
  exact exists_checked_of_resMap_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (hspan := span_eq_integralClosure C B mc hB) (hf := hf) (gw := gw) (hgw := hgw) (π := π) (cπ := cπ) (zπ := zπ) (hcπ := hcπ) (μ := μ) (cμ := cμ) (zμ := zμ) (hcμ := hcμ) (φ := φ) (hφs := hφs) (hπφ := hπφ) (α := α) (y0 := y0) (hα := hα) (hy := hy) (hy0 := hy0) (N₀ := N₀)

end Core

/-! ## G-S2 (W2) -/

section Witnesses

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
  (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)

include hf gw hgw in
/-- **G-S2 (W2; ADR 0038 amendment G), with G-S1's corollary as the hypothesis `hZ`.** Every place
over a monic irreducible `π` coprime to `f` has a checked unramified witness, at any precision. -/
theorem exists_placeW_of_of (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule) (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (hZ : ∀ m : PQ, (CPolynomial.toPoly m).Monic → Irreducible (CPolynomial.toPoly m) →
      ∃ (c : IrrCert) (z : Option Risch.NumField.ZCert), checkIrrQZ m c z = true)
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by
  obtain ⟨μ, hμm, hμirr, φ, hφs, hker⟩ := exists_resField f hf gw hgw π hπm v hv
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  obtain ⟨cπ, zπ, hcπ⟩ := hZ π hπm hπ
  obtain ⟨cμ, zμ, hcμ⟩ := hZ μ hμm hμirr
  have hπv : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under ℚ[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  have hπφ : φ (algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact hπv
  have hy0 : φ (yOC C) ≠ 0 := by
    intro h0
    have hy : yOC C ∈ v.asIdeal := by rw [← hker]; exact h0
    have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
      apply Subtype.ext
      have h := aeval_yF_toPoly C
      rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      push_cast
      exact h
    have hn : C.n ≠ 0 := by have := two_le_n_of_superF hf; omega
    have hfm : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) ∈ v.asIdeal :=
      hyn ▸ Ideal.pow_mem_of_mem _ hy _ (Nat.pos_of_ne_zero hn)
    obtain ⟨a, b, hab⟩ := hπf
    apply (v.isMaximal).ne_top
    rw [Ideal.eq_top_iff_one]
    have := congrArg (algebraMap ℚ[X] (OC C)) hab
    rw [map_add, map_mul, map_mul, map_one] at this
    rw [← this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hπv) (Ideal.mul_mem_left _ _ hfm)
  obtain ⟨w, hw, hP, he, hN, -⟩ := exists_checked_of_resMap_of hf gw hgw hB hspan π cπ zπ hcπ μ cμ zμ hcμ φ hφs
    hπφ (liftK μ (φ (algebraMap ℚ[X] (OC C) X))) (liftK μ (φ (yOC C))) (ev_liftK μ _).symm
    (ev_liftK μ _).symm (by rw [ev_liftK]; exact hy0) N₀
  exact ⟨w, hw, hker ▸ hP, he, hN⟩

include hf gw hgw hB in
/-- **G-S2 (W2; ADR 0038 amendment G), with G-S1's corollary as the hypothesis `hZ`.** Every place
over a monic irreducible `π` coprime to `f` has a checked unramified witness, at any precision. -/
theorem exists_placeW_of (π : PQ) (hπm : (CPolynomial.toPoly π).Monic)
    (hπ : Irreducible (CPolynomial.toPoly π))
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f))
    (v : HeightOneSpectrum (OC C)) (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (hZ : ∀ m : PQ, (CPolynomial.toPoly m).Monic → Irreducible (CPolynomial.toPoly m) →
      ∃ (c : IrrCert) (z : Option Risch.NumField.ZCert), checkIrrQZ m c z = true)
    (N₀ : ℕ) :
    ∃ w : PlaceW, checkPlace C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧ N₀ ≤ w.ys.length := by
  classical
  exact exists_placeW_of_of (hB := checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (hspan := span_eq_integralClosure C B mc hB) (hf := hf) (gw := gw) (hgw := hgw) (π := π) (hπm := hπm) (hπ := hπ) (hπf := hπf) (v := v) (hv := hv) (hZ := hZ) (N₀ := N₀)

end Witnesses

end Risch.G5
