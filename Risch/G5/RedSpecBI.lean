import Risch.G5.RedGood
import Risch.JacK.NewtonPoly

/-!
# G5c milestone 2 (C2d/e): D-S1 at branch points and at `∞`, through norms

* `redP_eq_C_mul_finRed` (K6's `newton_poly`): an integral `Q` over `𝕂` with `Q̄ ≠ 0` reduces to a
  nonzero multiple of `∏_{‖α‖ ≤ 1} (X − ᾱ)` over its roots; so `Q̄`'s root multiplicity at `ξ̄` is the
  number of integral roots reducing to `ξ̄`, and `deg Q̄` the number of integral roots.
* `specialization_branch`: at a branch point `(ξ̄, 0)` of `C̄`, the order of `b̄` is the sum of `b`'s
  orders over the points of `C` reducing to it (all the points over the `x`-disc of `ξ̄`).
* `specialization_inf`: the same at `∞` (the points with `‖x‖ > 1`, and `∞`).
Both are D-S1 at those points; the norm is exact there (one place, totally ramified), so no disc
machinery is needed (ADR 0038 amendment D, C2d/e).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **The reduction of an integral polynomial** is a nonzero multiple of `finRed`. -/
theorem redP_eq_C_mul_finRed (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) :
    ∃ μ : 𝓀[𝕂], μ ≠ 0 ∧ redP Q = C μ * finRed Q := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl; apply h0; ext k
    rw [coeff_redP, coeff_zero, coeff_zero]
    exact (rd_eq_zero_iff (by rw [norm_zero]; exact zero_le_one)).2 (by rw [norm_zero]; exact zero_lt_one)
  set κ := Q.leadingCoeff
  have hκ : κ ≠ 0 := leadingCoeff_ne_zero.2 hQ0
  set U := C κ⁻¹ * Q
  have hU : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hκ)
  have hcoef : ∀ j, κ * U.coeff j = Q.coeff j := fun j => by
    rw [coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  set j0 := (redP Q).natDegree
  have hj0 : ‖κ * U.coeff j0‖ = 1 := by
    rw [hcoef]
    refine norm_eq_one_of_rd_ne_zero (hQ j0) ?_
    rw [← coeff_redP]; exact leadingCoeff_ne_zero.2 h0
  have habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1 := fun j hj => by
    rw [hcoef, ← rd_eq_zero_iff (hQ j), ← coeff_redP]
    exact coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨-, μ, hμ, hμc⟩ := newton_poly hU (κ := κ) (j0 := j0) (fun j => by rw [hcoef]; exact hQ j)
    hj0 habove
  have hroots : U.roots = Q.roots := roots_C_mul _ (inv_ne_zero hκ)
  have hfin : finRed U = finRed Q := by rw [finRed, finRed, finRoots, finRoots, hroots]
  refine ⟨μ, hμ, ?_⟩
  ext j
  rw [coeff_redP, coeff_C_mul, ← hfin, ← hμc, hcoef]

open Classical in
lemma rootMultiplicity_redP (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) (ξ : 𝓀[𝕂]) :
    (redP Q).rootMultiplicity ξ = ((finRoots Q).filter fun α => rd α = ξ).card := by
  classical
  obtain ⟨μ, hμ, hred⟩ := redP_eq_C_mul_finRed Q hQ h0
  rw [hred, ← count_roots, roots_C_mul _ hμ, finRed_roots, Multiset.count_map]
  congr 1
  exact Multiset.filter_congr fun α _ => eq_comm

lemma natDegree_redP (Q : 𝕂[X]) (hQ : IntPoly Q) (h0 : redP Q ≠ 0) :
    (redP Q).natDegree = (finRoots Q).card := by
  obtain ⟨μ, hμ, hred⟩ := redP_eq_C_mul_finRed Q hQ h0
  rw [hred, natDegree_C_mul hμ, finRed_natDegree]

/-! ### The data of D-S1 -/

section DS1

variable {n : ℕ} {f : PQ} {gw : GoodW} (hgood : goodRed5 p n f gw = true)
  (hgcd : Nat.gcd n f.natDegree = 1) (b : Fin n → Polynomial ℚ)
  (hb : ∀ k i, pInt p ((b k).coeff i) = true) (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
include hgood hgcd hb hb0

/-- The norms over `𝕂` and over `k` are nonzero, and the second is the reduction of the first. -/
lemma ds1_norms :
    nrmK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) ≠ 0 ∧
      nrmK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) ≠ 0 ∧
      redP (nrmK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))) =
        nrmK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) ∧
      IntPoly (nrmK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))) := by
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpack hgood
  have hn1 : 1 ≤ n := by have := two_le_of_mod n hmod; omega
  have hfi := qInt_toPoly (p := p) f hf
  have hbi : ∀ k, QInt p (b k) := fun k => qInt_of_pInt _ (hb k)
  obtain ⟨a, ha, ha2⟩ := exists_simple_root_K (p := p) hgood hgcd
  obtain ⟨ab, hab, hab2⟩ := exists_simple_root_red (p := p) hgood hgcd
  exact ⟨nrmK_ne_zero n hn1 _ a ha ha2 _ (toKK_ne_zero_of_pUnit b hb0),
    nrmK_ne_zero n hn1 _ ab hab hab2 _ (redPoly_ne_zero_of_pUnit b hb0),
    redP_nrmK n _ hfi b hbi, intPoly_nrmK n _ hfi b hbi⟩

/-- **D-S1 at a branch point `(ξ̄, 0)` of `C̄`.** -/
theorem specialization_branch (ξb : 𝓀[𝕂])
    (hPb : onCurveK n (redPoly (p := p) (CPolynomial.toPoly f)) (some (ξb, 0))) :
    ordK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) (some (ξb, 0)) =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK n (toKK (p := p) (CPolynomial.toPoly f)) P ∧
          redPt P = some (ξb, 0)),
        ordK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  classical
  obtain ⟨hmod, hf, -, -, -, -⟩ := goodRed5_unpack hgood
  have hn1 : 1 ≤ n := by have := two_le_of_mod n hmod; omega
  have hfi := qInt_toPoly (p := p) f hf
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_norms hgood hgcd b hb hb0
  set F := toKK (p := p) (CPolynomial.toPoly f)
  set N := nrmK n F (fun k => toKK (p := p) (b k))
  have hFi : IntPoly F := intPoly_toKK _ hfi
  have hFb : (redPoly (p := p) (CPolynomial.toPoly f)).eval ξb = 0 := by
    have := hPb; simp only [onCurveK] at this; rw [← this, zero_pow (by omega)]
  -- the points reducing to `(ξ̄, 0)` are those over the `x`-disc of `ξ̄`
  have hcond : ∀ ξ η : 𝕂, (onCurveK n F (some (ξ, η)) ∧ redPt (some (ξ, η)) = some (ξb, 0)) ↔
      (η ^ n = F.eval ξ ∧ (‖ξ‖ ≤ 1 ∧ rd ξ = ξb)) := by
    intro ξ η
    simp only [onCurveK, redPt]
    constructor
    · rintro ⟨hη, h⟩
      split_ifs at h with hξ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨hη, hξ, h.1⟩
    · rintro ⟨hη, hξ, hrd⟩
      refine ⟨hη, ?_⟩
      rw [if_pos hξ]
      have hev : rd (F.eval ξ) = 0 := by
        rw [rd_eval hFi hξ, hrd]; exact hFb
      have hFξ : ‖F.eval ξ‖ < 1 := (rd_eq_zero_iff (norm_eval_le_one hFi hξ)).1 hev
      have hη1 : ‖η‖ < 1 := by
        rw [← hη, norm_pow] at hFξ
        exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hFξ
      rw [(rd_eq_zero_iff hη1.le).2 hη1, hrd]
  rw [finsum_fullFibres n (natCast_ne_zero_K n hmod) F _ hN _ (fun ξ => ‖ξ‖ ≤ 1 ∧ rd ξ = ξb) hcond,
    if_neg (by simp [redPt]), zero_add, ordK_branch_eq n _ _ ξb hNb, ← hred,
    rootMultiplicity_redP N hNi (by rw [hred]; exact hNb)]
  simp only [finRoots, Multiset.filter_filter]
  congr 3
  exact Multiset.filter_congr fun a _ => and_comm

/-- **D-S1 at `∞`.** -/
theorem specialization_inf :
    ordK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) none =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK n (toKK (p := p) (CPolynomial.toPoly f)) P ∧ redPt P = none),
        ordK n (toKK (p := p) (CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  classical
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpack hgood
  obtain ⟨hN, hNb, hred, hNi⟩ := ds1_norms hgood hgcd b hb hb0
  set F := toKK (p := p) (CPolynomial.toPoly f)
  set N := nrmK n F (fun k => toKK (p := p) (b k))
  have hcond : ∀ ξ η : 𝕂, (onCurveK n F (some (ξ, η)) ∧ redPt (some (ξ, η)) = none) ↔
      (η ^ n = F.eval ξ ∧ ¬ ‖ξ‖ ≤ 1) := by
    intro ξ η
    simp only [onCurveK, redPt]
    split_ifs with hξ <;> simp [hξ]
  rw [finsum_fullFibres n (natCast_ne_zero_K n hmod) F _ hN _ (fun ξ => ¬ ‖ξ‖ ≤ 1) hcond,
    if_pos (by simp [onCurveK, redPt])]
  have hL : ordK n (redPoly (p := p) (CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) none =
      ((-((N.roots.filter fun α => ‖α‖ ≤ 1).card : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ordK, if_neg hNb, ← hred, natDegree_redP N hNi (by rw [hred]; exact hNb), finRoots]
  have hR : ordK n F (fun k => toKK (p := p) (b k)) none = ((-(N.roots.card : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ordK, if_neg (show nrmK n F (fun k => toKK (p := p) (b k)) ≠ 0 from hN),
      IsAlgClosed.card_roots_eq_natDegree]
  have hsplit : (N.roots.card : ℤ) = ((N.roots.filter fun α => ‖α‖ ≤ 1).card : ℤ) +
      ((N.roots.filter fun α => ¬ ‖α‖ ≤ 1).card : ℤ) := by
    rw [← Nat.cast_add, ← Multiset.card_add, Multiset.filter_add_not]
  rw [hL, hR, ← WithTop.coe_add]
  congr 1
  have h' : ((Multiset.filter (fun ξ => ¬‖ξ‖ ≤ 1) (nrmK n F fun k => toKK (p := p) (b k)).roots).card : ℤ) =
      ((N.roots.filter fun α => ¬ ‖α‖ ≤ 1).card : ℤ) := rfl
  omega

end DS1

end Risch.G5
