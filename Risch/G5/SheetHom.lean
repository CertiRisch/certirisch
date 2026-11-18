import Risch.G5.DiscKernel

/-!
# ADR 0038 P2: sheet expansions as ring maps

`sheetHom`: on a branch `Y` (`Yⁿ = f(x_A + t)`), `ℚ[x][Y]/(Yⁿ − f) → ℚ_p⟦t⟧`, `x ↦ x_A + t`,
`Y ↦ Y`. `toFF` maps the same ring into `FF C` (`Y ↦ y`). For `Q ∈ ℚ[x][Y]`, the coordinates of
`Q` (the coefficients of `Q mod (Yⁿ − f)`, `coords`) are coordinates of `toFF Q` (`inR_coords`), and
their sheet expansion is `sheetHom Q` (`sheetExp_coords`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- `q(x) ↦ q(x_A + t)` as a power series over `ℚ_p`. -/
noncomputable def shHom (xA : ℚ) : ℚ[X] →+* PowerSeries ℚ_[p] :=
  (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.compRingHom (X + Polynomial.C ((xA : ℚ) : ℚ_[p])))).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))

lemma shHom_apply (xA : ℚ) (q : ℚ[X]) :
    shHom (p := p) xA q = (((q.map (algebraMap ℚ ℚ_[p])).comp
      (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) : ℚ_[p][X]) : PowerSeries ℚ_[p]) := rfl

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **The sheet map.** -/
noncomputable def sheetHom (f : PQ) (hf : superF C = some f) (xA : ℚ) (Y : PowerSeries ℚ_[p])
    (hY : Y ^ C.n = shiftQp p f xA) : AdjoinRoot C.toPoly →+* PowerSeries ℚ_[p] :=
  AdjoinRoot.lift (shHom xA) Y (by
    rw [toPoly_of_superF C hf, eval₂_sub, eval₂_X_pow, eval₂_C, hY, shiftQp, shHom_apply, qpPoly,
      sub_self])

/-- `ℚ[x][Y]/(Yⁿ − f) → FF C`, `Y ↦ y`. -/
noncomputable def toFF : AdjoinRoot C.toPoly →+* FF C :=
  AdjoinRoot.lift (algebraMap ℚ[X] (FF C)) (yF C) (by rw [← aeval_def]; exact aeval_yF_toPoly C)

/-- The coordinates of `Q` modulo `Yⁿ − f`. -/
noncomputable def coords (Q : ℚ[X][X]) : Fin C.n → ℚ[X] := fun j => (Q %ₘ C.toPoly).coeff j

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPoly : C.toPoly.natDegree = C.n := by
  unfold Curve.toPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  rw [degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hi

omit [Fact (Irreducible C.toPolyK)] in
lemma mk_eq_mod (Q : ℚ[X][X]) :
    AdjoinRoot.mk C.toPoly Q = AdjoinRoot.mk C.toPoly (Q %ₘ C.toPoly) := by
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨Q /ₘ C.toPoly, by
    have := modByMonic_add_div Q C.toPoly
    linear_combination -this⟩

omit [Fact (Irreducible C.toPolyK)] in
lemma sum_fin_eq_eval₂ {S : Type*} [CommSemiring S] (φ : ℚ[X] →+* S) (y : S) (R : ℚ[X][X])
    (hR : R.natDegree < C.n) :
    ∑ j : Fin C.n, φ (R.coeff j) * y ^ (j : ℕ) = R.eval₂ φ y := by
  rw [eval₂_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j => φ (R.coeff j) * y ^ j)]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hni => ?_).symm
  rw [Finset.mem_range, not_lt] at hni
  rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_mod_lt (f : PQ) (hf : superF C = some f) (Q : ℚ[X][X]) :
    (Q %ₘ C.toPoly).natDegree < C.n := by
  have hn : 2 ≤ C.n := two_le_n_of_superF hf
  rw [← natDegree_toPoly C]
  refine natDegree_modByMonic_lt _ (toPoly_monic C) fun h1 => ?_
  have := congrArg natDegree h1
  rw [natDegree_toPoly, natDegree_one] at this
  omega

/-- **The coordinates of `Q`.** -/
theorem inR_coords (f : PQ) (hf : superF C = some f) (Q : ℚ[X][X]) :
    InR C (toFF C (AdjoinRoot.mk C.toPoly Q)) (coords C Q) := by
  rw [InR, mk_eq_mod, toFF, AdjoinRoot.lift_mk, ← sum_fin_eq_eval₂ C _ _ _ (natDegree_mod_lt C f hf Q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coords, ← IsScalarTower.algebraMap_apply]

omit [Fact (Irreducible C.toPolyK)] in
/-- **Their sheet expansion is the sheet map.** -/
theorem sheetExp_coords (f : PQ) (hf : superF C = some f) (xA : ℚ) (Y : PowerSeries ℚ_[p])
    (hY : Y ^ C.n = shiftQp p f xA) (Q : ℚ[X][X]) :
    sheetExp xA Y (coords C Q) = sheetHom C f hf xA Y hY (AdjoinRoot.mk C.toPoly Q) := by
  rw [mk_eq_mod, sheetHom, AdjoinRoot.lift_mk,
    ← sum_fin_eq_eval₂ C _ _ _ (natDegree_mod_lt C f hf Q), sheetExp]
  rfl

end Risch.G5
