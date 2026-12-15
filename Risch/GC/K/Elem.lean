import Risch.GC.K.Valuation
import Risch.GC.K.Sep

/-!
# The place check's element series (ADR 0025 S7, stage G2b)

`PlaceWK.elemSeries C B w T u` computes, for the element `z = Σⱼ uⱼ bⱼ` of the order (coordinates `u`
in the basis `B`), a numerator series and a denominator series: `z = num(x, y) / D(x)` with
`D = Π denⱼ` (`vecL_mul_den`). The numerator is computed with `y` truncated at `N` terms, so it is
exact to precision `N`; the denominator is exact to precision `T` (`approx_elem_num`,
`approx_elem_den`). `sord` reads off the `t`-order of an approximated series (`sord_spec`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W)

open CompPoly Polynomial

/-! ## The element as numerator over denominator -/

section Field

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B : OrderBasis K} {c : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma vecL_mul_den (h : BasisFacts C B c) (u : List (Poly K)) :
    vecL B C u * ιA (CPolynomial.toPoly (denExcept B C.n C.n)) = yval C (numPolyL B C.n u) := by
  have hof := h.order
  set D := ιA (CPolynomial.toPoly (denExcept B C.n C.n))
  rw [numPolyL, yval_foldl_ladd, vecL, Finset.sum_mul]
  rw [show (∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i * D) =
      ∑ i : Fin C.n, (fun j : ℕ => CPolynomial.toPoly (lget u j) • bE C B j * D) i from rfl,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => CPolynomial.toPoly (lget u j) • bE C B j * D)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn := Finset.mem_range.1 hj
  have hden : ιA (CPolynomial.toPoly (lget B.den j)) ≠ 0 := by
    intro h0
    apply hof.den_ne j hjn
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    exact algebraMap_injective C (h0.trans (map_zero _).symm)
  rw [yval_lscale, bE, Algebra.smul_def, show D = ιA (CPolynomial.toPoly (denExcept B C.n j)) *
      ιA (CPolynomial.toPoly (lget B.den j)) by rw [← map_mul, toPoly_denExcept_mul B C.n j hjn],
    CPolynomial.toPoly_mul, map_mul]
  field_simp

end Field

/-! ## `sord` -/

lemma sord_le (μ : (Poly K)) (T : ℕ) (s : List (Poly K)) : sord μ T s ≤ T := by
  unfold sord
  cases h : (List.range T).find? (fun k => nred μ (lget s k) != 0) with
  | none => simp
  | some m =>
    simp only [Option.getD_some]
    exact (List.mem_range.1 (List.find?_range_eq_some.1 h).2.1).le

lemma sord_spec (μ : (Poly K)) (T : ℕ) (s : List (Poly K)) :
    (∀ j < sord μ T s, nred μ (lget s j) = 0) ∧
      (sord μ T s < T → nred μ (lget s (sord μ T s)) ≠ 0) := by
  unfold sord
  cases h : (List.range T).find? (fun k => nred μ (lget s k) != 0) with
  | none =>
    simp only [Option.getD_none, lt_irrefl, false_imp_iff, and_true]
    intro j hj
    have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
    simpa using this
  | some m =>
    obtain ⟨hm, -, hlt⟩ := List.find?_range_eq_some.1 h
    simp only [Option.getD_some]
    refine ⟨fun j hj => ?_, fun _ => ?_⟩
    · simpa using hlt j hj
    · simpa using hm

section Approx

variable {μ : (Poly K)} (hμ : (CPolynomial.toPoly μ).Monic)

include hμ in
/-- A reduced residue is zero iff its value is. -/
lemma ev_nred_eq_zero (a : (Poly K)) : ev μ (nred μ a) = 0 ↔ nred μ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  rw [ev_apply, AdjoinRoot.mk_eq_zero] at h
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_zero]
  rw [nred, toPoly_mod_monic hμ] at h ⊢
  exact Polynomial.eq_zero_of_dvd_of_degree_lt h (EuclideanDomain.mod_lt _ hμ.ne_zero)

include hμ in
/-- `sord` against an approximated series: the coefficients below it vanish (within the precision),
and the coefficient at it does not (when it is below the precision). -/
lemma sord_approx {T' T : ℕ} {s : List (Poly K)} {S : PowerSeries (Kμ μ)} (hS : Approx μ T' s S) :
    (∀ j < sord μ T s, j < T' → PowerSeries.coeff j S = 0) ∧
      (sord μ T s < T → sord μ T s < T' → PowerSeries.coeff (sord μ T s) S ≠ 0) := by
  obtain ⟨h1, h2⟩ := sord_spec μ T s
  refine ⟨fun j hj hjT => ?_, fun hT hT' => ?_⟩
  · rw [← hS j hjT, ← ev_nred hμ, h1 j hj, map_zero]
  · rw [← hS _ hT', ← ev_nred hμ]
    intro h0
    exact h2 hT ((ev_nred_eq_zero hμ _).1 h0)

end Approx

/-! ## The element series -/

section ElemSeries

variable {C : Curve K} {B : OrderBasis K} {w : (PlaceWK K W)}

/-- `y`'s powers, as `elemSeries` computes them (with `y` truncated at `N` terms). -/
def ypowS (w : (PlaceWK K W)) (T i : ℕ) : List (Poly K) :=
  (List.range i).foldl (fun p _ => smul' w.μ T p ((List.range T).map (lget w.ys))) [1]

set_option maxHeartbeats 1000000 in
lemma elemSeries_eq (T : ℕ) (u : List (Poly K)) : w.elemSeries C B T u =
    ((List.range C.n).foldl (fun acc i => sadd T acc
      (smul' w.μ T (sevalQ w.μ T (lget (numPolyL B C.n u) i) (w.xs T)) (ypowS w T i))) [],
     sevalQ w.μ T (denExcept B C.n C.n) (w.xs T)) := rfl

variable (hμ : (CPolynomial.toPoly w.μ).Monic)

lemma approx_one (T : ℕ) : Approx w.μ T [1] 1 := by
  intro k _
  rcases k with _ | k <;> simp [lget]

include hμ in
lemma approx_ypowS {N T : ℕ} (hNT : N ≤ T) {Y : PowerSeries (Kμ w.μ)}
    (hY : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) (i : ℕ) :
    Approx w.μ N (ypowS w T i) (Y ^ i) := by
  have hy : Approx w.μ N ((List.range T).map (lget w.ys)) Y := fun k hk => by
    rw [lget_map_range _ (lt_of_lt_of_le hk hNT)]; exact hY k hk
  induction i with
  | zero => simpa [ypowS] using approx_one N
  | succ i ih =>
    rw [ypowS, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact approx_smul' hμ hNT ih hy

include hμ in
/-- The numerator series is exact to precision `N` (where `y`'s truncation is). -/
lemma approx_elem_num {N T : ℕ} (hNT : N ≤ T) {Y : PowerSeries (Kμ w.μ)}
    (hY : ∀ k < N, ev w.μ (lget w.ys k) = PowerSeries.coeff k Y) (u : List (Poly K)) :
    Approx w.μ N (w.elemSeries C B T u).1 (∑ i ∈ Finset.range C.n,
      Polynomial.aeval (xPS w) (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * Y ^ i) := by
  rw [elemSeries_eq]
  have := approx_foldl_sadd hNT _ (fun i => Polynomial.aeval (xPS w)
      (CPolynomial.toPoly (lget (numPolyL B C.n u) i)) * Y ^ i) (List.range C.n)
    (fun i _ => approx_smul' hμ hNT (approx_sevalQ hμ hNT _ (approx_mono hNT (approx_xs w T)))
      (approx_ypowS hμ hNT hY i)) (approx_zero N)
  rwa [zero_add, list_sum_range] at this

include hμ in
/-- The denominator series is exact to precision `T`. -/
lemma approx_elem_den (T : ℕ) (u : List (Poly K)) :
    Approx w.μ T (w.elemSeries C B T u).2
      (Polynomial.aeval (xPS w) (CPolynomial.toPoly (denExcept B C.n C.n))) := by
  rw [elemSeries_eq]
  exact approx_sevalQ hμ le_rfl _ (approx_xs w T)

end ElemSeries

end Risch.GC.K
