import Risch.AlgC.M4.P6.InfBoundP
import Risch.AlgC.M2.RB.PrinKOrd

/-!
# ADR 0062 P6-S6 (completeness): `prinOfP`'s rows at infinity are linear

`uStarP` reflects a monomial `xˡyᵏ` (`k + l ≤ M`) to `t^{M−k−l}·wᵏ` (`uStarP_monoUK`), so it maps `combUK` over `us` to
`combUK` over the reflected pairs (`uStarP_combUK`), and the conditions at infinity are linear (`linL_condInfP`):
milestone 2's `condVecK_combUK` on `C.atInf`, with the expansions of the support's places at infinity.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K CompPoly Risch.AlgC.M2
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

omit [CharZero K] in
lemma tp_recip_coeff (a : Poly K) (k j : ℕ) :
    (tp (recip a k)).coeff j = if j ≤ k then (tp a).coeff (k - j) else 0 := by
  rw [Risch.GC.K.toPoly_recip, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (Ne.symm hb)])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl]
  · exact Finset.sum_eq_zero fun b hb => by
      rw [if_neg]; rintro rfl; exact hj (by have := Finset.mem_range.1 hb; omega)

lemma tp_injective' : Function.Injective (tp : Poly K → K[X]) := CPolynomial.toPoly_injective

lemma lget_eq_getElem' {l : List (Poly K)} {i : ℕ} (h : i < l.length) : lget l i = l[i] :=
  List.getD_eq_getElem _ _ h

/-- The reflected pairs: `(k, l) ↦ (k, M − k − l)`. -/
def remapP (M : ℕ) (us : List (ℕ × ℕ)) : List (ℕ × ℕ) := us.map fun p => (p.1, M - p.1 - p.2)

lemma uStarP_monoUK (n M k l : ℕ) (hkl : k + l ≤ M) :
    uStarP n M (monoUK (K := K) n k l) = monoUK n k (M - k - l) := by
  apply List.ext_getElem (by simp [uStarP, length_monoUK])
  intro i hi hi2
  have hi' : i < n := by simpa [uStarP] using hi
  rw [← lget_eq_getElem' hi, ← lget_eq_getElem' hi2]
  apply tp_injective'
  rw [uStarP, Risch.GC.K.lget_map_range _ hi']
  ext j
  rw [tp_recip_coeff, lget_monoUK _ _ _ _ hi', lget_monoUK _ _ _ _ hi']
  by_cases hik : i = k
  · subst hik
    simp only [if_pos rfl]
    split_ifs <;> simp only [Polynomial.coeff_X_pow] <;> split_ifs <;> first | rfl | omega
  · simp [hik]

lemma uStarP_combUK (n M : ℕ) (us : List (ℕ × ℕ)) (v : ℕ → K)
    (hus : ∀ c < us.length, (us.getD c (0, 0)).1 + (us.getD c (0, 0)).2 ≤ M) :
    uStarP n M (combUK n us v) = combUK n (remapP M us) v := by
  apply List.ext_getElem (by simp [uStarP, length_combUK])
  intro i hi hi2
  have hi' : i < n := by simpa [uStarP] using hi
  rw [← lget_eq_getElem' hi, ← lget_eq_getElem' hi2]
  apply tp_injective'
  rw [uStarP, Risch.GC.K.lget_map_range _ hi', lget_combUK, lget_combUK]
  ext j
  rw [tp_recip_coeff]
  have hlen : (remapP M us).length = us.length := by simp [remapP]
  rw [hlen]
  have htp : ∀ (f : ℕ → Poly K) (S : Finset ℕ), tp (∑ c ∈ S, f c) = ∑ c ∈ S, tp (f c) := fun f S =>
    map_sum (CPolynomial.ringEquiv (R := K)) f S
  rw [htp, htp, finsetSum_coeff]
  split_ifs with hj
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    have hr : (remapP M us).getD c (0, 0) = ((us.getD c (0, 0)).1, M - (us.getD c (0, 0)).1 - (us.getD c (0, 0)).2) := by
      simp [remapP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
    rw [hr, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul, lget_monoUK _ _ _ _ hi', lget_monoUK _ _ _ _ hi']
    have hb := hus c hc'
    split_ifs with hk
    · simp only [pCK, CPolynomial.C_toPoly, coeff_C_mul_X_pow]
      split_ifs <;> first | rfl | omega
    · simp
  · symm
    simp only [finsetSum_coeff]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    have hr : (remapP M us).getD c (0, 0) = ((us.getD c (0, 0)).1, M - (us.getD c (0, 0)).1 - (us.getD c (0, 0)).2) := by
      simp [remapP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
    rw [hr, CPolynomial.toPoly_mul, lget_monoUK _ _ _ _ hi']
    split_ifs
    · simp only [pCK, CPolynomial.C_toPoly, coeff_C_mul_X_pow]
      split_ifs <;> first | rfl | omega
    · simp

/-- **The conditions at infinity are linear** in the unknowns (`k + l ≤ M` for every pair), on any `SuppFacts`
support, when each place's band fits its precision. -/
lemma linL_condInfP {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {s : WSuppK K W} (hs : SuppFacts S C B mc Bi mci s)
    {mcI : MaxCert K} (hmaxI : BasisFacts C.atInf (powBK C.atInf.n) mcI) (m : Mults) (M dδ : ℕ)
    (hp : ∀ wm ∈ s.inf.places.zip m.inf, ((M : ℤ) - dδ + wm.2).toNat ≤ wm.1.ys.length)
    (us : List (ℕ × ℕ)) (hus : ∀ c < us.length, (us.getD c (0, 0)).1 + (us.getD c (0, 0)).2 ≤ M) :
    M2.LinLK C.n us (condInfP C s m M dδ) := by
  refine M2.LinLK.flatMap _ _ fun wm hwm => ⟨fun u u' => by
    rw [M2.length_condVecK, M2.length_condVecK], fun v r => ?_⟩
  have hw := (List.of_mem_zip hwm).1
  have hc : checkPlaceK S C.atInf Bi s.inf.π wm.1 = true := (checkFibre_spec hs.fibInf).1 _ hw
  have pc := placeCheck_of (S := S) (C := C.atInf) (B := Bi) (π := s.inf.π) (w := wm.1) hc
  obtain ⟨Q, ε, hε, -⟩ := Risch.G5.K.placeIs_of_check C.atInf Bi mci hs.inf hc
  have : Fact (Irreducible (tp wm.1.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  beta_reduce
  rw [uStarP_combUK C.n M us v hus]
  have h := M2.condVecK_combUK hmaxI wm.1 (monic_of_lc pc.μlc) hε _ (hp wm hwm) (remapP M us) v r
  erw [h]
  rw [show (remapP M us).length = us.length by simp [remapP]]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.1 hc
  have hr : (remapP M us).getD c (0, 0) = ((us.getD c (0, 0)).1, M - (us.getD c (0, 0)).1 - (us.getD c (0, 0)).2) := by
    simp [remapP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
  rw [hr, uStarP_monoUK C.n M _ _ (hus c hc')]
  rfl

end Risch.AlgC.M4.P6
