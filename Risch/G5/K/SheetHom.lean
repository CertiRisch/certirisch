import Risch.G5.K.LemmaS5
import Risch.G5.K.IntBasis
import Risch.G5.Base.DiscKernel

/-!
# K0-3 step 5: ADR 0038 P2 over `K`: sheet expansions as ring maps

`main`'s `shHom`, `sheetHom` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]` (`shHomσ`,
`sheetHomσ`: maps defined from `σ₀`, class σ (kind 1)); `toFFK`, `coordsK` and their lemmas (no
map). `main`'s `DiscKernel` (over `ℚ_p`, `ℤ_p` only) is reused unchanged.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {p : ℕ} [Fact p.Prime]

/-- `q(x) ↦ q(x_A + t)` as a power series over `ℚ_p`, coefficients through `σ₀`. -/
noncomputable def shHomσ (σ₀ : K →+* ℚ_[p]) (xA : K) : K[X] →+* PowerSeries ℚ_[p] :=
  (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.compRingHom (X + Polynomial.C (σ₀ xA)))).comp
    (Polynomial.mapRingHom σ₀)

lemma shHomσ_apply (σ₀ : K →+* ℚ_[p]) (xA : K) (q : K[X]) :
    shHomσ σ₀ xA q = (((q.map σ₀).comp (X + Polynomial.C (σ₀ xA)) : ℚ_[p][X]) :
      PowerSeries ℚ_[p]) := rfl

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **The sheet map**, through `σ₀`. -/
noncomputable def sheetHomσ (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (xA : K) (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQpσ σ₀ f xA) :
    AdjoinRoot C.toPoly →+* PowerSeries ℚ_[p] :=
  AdjoinRoot.lift (shHomσ σ₀ xA) Y (by
    rw [toPoly_of_superFK C hf, eval₂_sub, eval₂_X_pow, eval₂_C, hY, shiftQpσ, shHomσ_apply,
      qpPolyσ, sub_self])

/-- `K[x][Y]/(Yⁿ − f) → FF C`, `Y ↦ y`. -/
noncomputable def toFFK : AdjoinRoot C.toPoly →+* FF C :=
  AdjoinRoot.lift (algebraMap K[X] (FF C)) (yF C) (by rw [← aeval_def]; exact aeval_yF_toPolyK C)

/-- The coordinates of `Q` modulo `Yⁿ − f`. -/
noncomputable def coordsK (Q : K[X][X]) : Fin C.n → K[X] := fun j => (Q %ₘ C.toPoly).coeff j

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPolyK : C.toPoly.natDegree = C.n := by
  unfold Curve.toPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  rw [degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hi

omit [Fact (Irreducible C.toPolyK)] in
lemma mk_eq_modK (Q : K[X][X]) :
    AdjoinRoot.mk C.toPoly Q = AdjoinRoot.mk C.toPoly (Q %ₘ C.toPoly) := by
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨Q /ₘ C.toPoly, by
    have := modByMonic_add_div Q C.toPoly
    linear_combination -this⟩

omit [Fact (Irreducible C.toPolyK)] in
lemma sum_fin_eq_eval₂K {S : Type*} [CommSemiring S] (φ : K[X] →+* S) (y : S) (R : K[X][X])
    (hR : R.natDegree < C.n) :
    ∑ j : Fin C.n, φ (R.coeff j) * y ^ (j : ℕ) = R.eval₂ φ y := by
  rw [eval₂_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j => φ (R.coeff j) * y ^ j)]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hni => ?_).symm
  rw [Finset.mem_range, not_lt] at hni
  rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_mod_ltK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (Q : K[X][X]) :
    (Q %ₘ C.toPoly).natDegree < C.n := by
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  rw [← natDegree_toPolyK C]
  refine natDegree_modByMonic_lt _ (Risch.GC.K.toPoly_monic C) fun h1 => ?_
  have := congrArg natDegree h1
  rw [natDegree_toPolyK, natDegree_one] at this
  omega

/-- **The coordinates of `Q`.** -/
theorem inR_coordsK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (Q : K[X][X]) :
    InRK C (toFFK C (AdjoinRoot.mk C.toPoly Q)) (coordsK C Q) := by
  rw [InRK, mk_eq_modK, toFFK, AdjoinRoot.lift_mk,
    ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_ltK C f hf Q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordsK, ← IsScalarTower.algebraMap_apply]

omit [Fact (Irreducible C.toPolyK)] in
/-- **Their sheet expansion is the sheet map.** -/
theorem sheetExp_coordsσ (σ₀ : K →+* ℚ_[p]) (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (xA : K) (Y : PowerSeries ℚ_[p]) (hY : Y ^ C.n = shiftQpσ σ₀ f xA) (Q : K[X][X]) :
    sheetExpσ σ₀ xA Y (coordsK C Q) = sheetHomσ C σ₀ f hf xA Y hY (AdjoinRoot.mk C.toPoly Q) := by
  rw [mk_eq_modK, sheetHomσ, AdjoinRoot.lift_mk,
    ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_ltK C f hf Q), sheetExpσ]
  rfl

end Risch.G5.K
