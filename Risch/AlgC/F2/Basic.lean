import Risch.AlgC.F2.Embed

/-!
# ADR 0056 stage F2b: the lift, the shift and the norm's multiplicativity

`liftQ` and `shiftNF` are Mathlib's `map (algebraMap ℚ (NF P))` and `comp (X − C (s·α))`;
under each `φ θ` they become `map ι` and `comp (X − C (s·θ))`. From the product formula: the norm is
multiplicative (`toPoly_normQ_mul`), `Norm(p) = pᵈ` for `p ∈ ℚ[z]` (`toPoly_normQ_liftQ`), and the
roots of `m` in `L` are `d` distinct ones (`card_rts`, `nodup_rts`).
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

local notation "ι" => algebraMap ℚ (LF P)

lemma ofRat_eq_algebraMap (q : ℚ) : (NF.ofRat q : NF P) = algebraMap ℚ (NF P) q := by
  rw [← ratCast_eq_ofRat, eq_ratCast]

lemma toPoly_liftQ (p : PQ) : tp (liftQ (P := P) p) = (tp p).map (algebraMap ℚ (NF P)) := by
  rw [liftQ, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
  conv_rhs => rw [((tp p).map (algebraMap ℚ (NF P))).as_sum_range' (p.natDegree + 1)
    (by rw [Polynomial.natDegree_map, ← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.toPoly_pow,
    CPolynomial.X_toPoly, Polynomial.coeff_map, CPolynomial.coeff_toPoly, ofRat_eq_algebraMap,
    Polynomial.C_mul_X_pow_eq_monomial]

lemma toPoly_shiftNF (s : ℚ) (b : Poly (NF P)) :
    tp (shiftNF s b) = (tp b).comp (Polynomial.X - Polynomial.C (NF.ofRat s * NF.gen)) := by
  rw [shiftNF, Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range,
    Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) (b.natDegree + 1)
      (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.toPoly_pow,
    CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly, CPolynomial.coeff_toPoly]

lemma φ_comp_algebraMap {θ : LF P} (h : θ ∈ rts P) : (φ h).comp (algebraMap ℚ (NF P)) = ι :=
  Subsingleton.elim _ _

lemma map_liftQ {θ : LF P} (h : θ ∈ rts P) (p : PQ) : (tp (liftQ (P := P) p)).map (φ h) = (tp p).map ι := by
  rw [toPoly_liftQ, Polynomial.map_map, φ_comp_algebraMap]

lemma map_shiftNF {θ : LF P} (h : θ ∈ rts P) (s : ℚ) (b : Poly (NF P)) :
    (tp (shiftNF s b)).map (φ h) = ((tp b).map (φ h)).comp (Polynomial.X - Polynomial.C (ι s * θ)) := by
  rw [toPoly_shiftNF, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_mul, φ_ofRat, φ_gen]

lemma card_rts : (rts P).card = P.d := by
  rw [rts, ← (Polynomial.SplittingField.splits P.poly).natDegree_eq_card_roots,
    Polynomial.natDegree_map, P.natDegree_poly]

lemma nodup_rts : (rts P).Nodup :=
  Polynomial.nodup_roots ((Fact.out : Irreducible P.poly).separable.map)

lemma map_injective_ι : Function.Injective (Polynomial.map ι) :=
  Polynomial.map_injective _ (algebraMap ℚ (LF P)).injective

/-- **The norm is multiplicative** (GCL p. 380). -/
theorem toPoly_normQ_mul (b c : Poly (NF P)) : tp (normQ (b * c)) = tp (normQ b) * tp (normQ c) := by
  apply map_injective_ι (P := P)
  rw [Polynomial.map_mul, normQ_map_eq_prod, normQ_map_eq_prod, normQ_map_eq_prod, ← Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl fun θ _ => by rw [CPolynomial.toPoly_mul, Polynomial.map_mul]

/-- **The norm of a rational polynomial** is its `d`-th power. -/
theorem toPoly_normQ_liftQ (p : PQ) : tp (normQ (liftQ (P := P) p)) = tp p ^ P.d := by
  apply map_injective_ι (P := P)
  rw [normQ_map_eq_prod, Polynomial.map_pow]
  rw [Multiset.map_congr rfl fun θ _ => map_liftQ θ.2 p, Multiset.map_const', Multiset.prod_replicate,
    Multiset.card_attach, card_rts]

end Risch.AlgC.F2
