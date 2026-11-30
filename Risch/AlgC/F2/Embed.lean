import Risch.AlgC.F2.Norm
import Risch.NumField.Embed

/-!
# ADR 0056 stage F2b: the norm as a product over the roots of `m`

Over `L = SplittingField m`, each root `θ` of `m` gives `φ θ : NF P →+* L` (`α ↦ θ`, through
`NF.equivAdjoinRoot` and `AdjoinRoot.lift`), and
`(Norm b).map ι = Π_{θ ∈ roots} b^{φ θ}` (`normQ_map_eq_prod`), from F2-S1 by `resultant_map_map`
and `resultant_eq_prod_eval` (`m` monic and split over `L`).
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-- The splitting field of `m`. -/
abbrev LF (P : CompPoly.Extension.ExtensionParams ℚ) : Type := P.poly.SplittingField

local notation "ι" => algebraMap ℚ (LF P)

/-- The roots of `m` in `L`. -/
noncomputable def rts (P : CompPoly.Extension.ExtensionParams ℚ) : Multiset (LF P) :=
  (P.poly.map (algebraMap ℚ (LF P))).roots

lemma eval₂_of_mem_rts {θ : LF P} (h : θ ∈ rts P) : P.poly.eval₂ ι θ = 0 := by
  rw [rts, Polynomial.mem_roots (Polynomial.map_ne_zero P.monic_poly.ne_zero), Polynomial.IsRoot,
    Polynomial.eval_map] at h
  exact h

/-- The embedding `α ↦ θ`. -/
noncomputable def φ {θ : LF P} (h : θ ∈ rts P) : NF P →+* LF P :=
  (AdjoinRoot.lift ι θ (eval₂_of_mem_rts h)).comp (NF.equivAdjoinRoot P).toRingHom

lemma φ_apply {θ : LF P} (h : θ ∈ rts P) (x : NF P) : φ h x = (tp x.toCPoly).eval₂ ι θ := by
  simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_apply, AdjoinRoot.lift_mk]

lemma φ_gen {θ : LF P} (h : θ ∈ rts P) : φ h NF.gen = θ := by
  simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_gen, AdjoinRoot.lift_root]

lemma φ_ofRat {θ : LF P} (h : θ ∈ rts P) (q : ℚ) : φ h (NF.ofRat q) = ι q := by
  simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_ofRat, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

lemma φ_coord {θ : LF P} (h : θ ∈ rts P) (x : NF P) :
    φ h x = ∑ i : Fin P.d, ι (x.coord i) * θ ^ (i : ℕ) := by
  rw [φ_apply, toPoly_toCPoly, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

/-- `b(C θ, z)` (after mapping `ℚ → L`) is `b^{φ θ}`. -/
lemma eval_bivar_map {θ : LF P} (h : θ ∈ rts P) (b : Poly (NF P)) :
    ((bivar b).map (Polynomial.mapRingHom ι)).eval (Polynomial.C θ) = (tp b).map (φ h) := by
  rw [bivar, Polynomial.map_sum, Polynomial.eval_finset_sum]
  conv_rhs => rw [(tp b).as_sum_range' (b.natDegree + 1) (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_sum, Polynomial.eval_finset_sum, Polynomial.map_monomial, φ_coord,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.coe_mapRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.C_mul, Polynomial.C_pow, CPolynomial.coeff_toPoly]
  ring

lemma splits_map_C : ((P.poly.map ι).map (Polynomial.C : LF P →+* (LF P)[X])).Splits :=
  (Polynomial.SplittingField.splits P.poly).map _

/-- **The product formula.** `(Norm b).map ι = Π_{θ ∈ roots m} b^{φ θ}`. -/
theorem normQ_map_eq_prod (b : Poly (NF P)) :
    (tp (normQ b)).map ι = ((rts P).attach.map fun θ => (tp b).map (φ θ.2)).prod := by
  rw [toPoly_normQ, ← Polynomial.coe_mapRingHom, ← Polynomial.resultant_map_map, Polynomial.map_map]
  have hf : (Polynomial.mapRingHom ι).comp Polynomial.C = Polynomial.C.comp ι := by ext; simp
  rw [hf, ← Polynomial.map_map]
  have hdeg : ((P.poly.map ι).map (Polynomial.C : LF P →+* (LF P)[X])).natDegree =
      (P.poly.map Polynomial.C).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (LF P)).injective]
  rw [← hdeg, Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le splits_map_C,
    ((P.monic_poly.map ι).map Polynomial.C).leadingCoeff, one_pow, one_mul,
    (Polynomial.SplittingField.splits P.poly).roots_map, Multiset.map_map]
  rw [← rts]
  conv_lhs => rw [← Multiset.attach_map_val (rts P), Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun θ _ => eval_bivar_map θ.2 b

end Risch.AlgC.F2
