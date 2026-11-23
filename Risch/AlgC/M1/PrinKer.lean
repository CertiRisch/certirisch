import Risch.AlgC.M1.PrinReadFin

/-!
# ADR 0054 stage M1e: `prinOf`'s kernel and the orders (for M1-S11's completeness)

`condVec_zero_iff`: at a checked place, the conditions vanish iff the first `t` coefficients of the
element's true series do. `flatMap_zero_iff`: a concatenation is zero iff each block is.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

lemma flatMap_zero_iff {ι : Type*} (L : List ι) (f : ι → List ℚ) :
    (∀ r, (L.flatMap f).getD r 0 = 0) ↔ ∀ i ∈ L, ∀ r, (f i).getD r 0 = 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨fun r => ?_, ih.1 fun r => ?_⟩
      · by_cases hr : r < (f i).length
        · have := h r; rwa [List.getD_append _ _ _ _ hr] at this
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · have := h ((f i).length + r)
        rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
    · rintro ⟨h1, h2⟩ r
      by_cases hr : r < (f i).length
      · rw [List.getD_append _ _ _ _ hr]; exact h1 r
      · rw [List.getD_append_right _ _ _ _ (by omega)]; exact ih.2 h2 _

section Place
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- **The conditions at a checked place vanish iff the first `t` coefficients of the true series
do** (below the precision). -/
lemma condVec_zero_iff (hS : superM1 C = true) (w : PlaceW) (π : PQ)
    (hw : checkPlace C (powB C.n) π w = true) [Fact (Irreducible (tp w.μ))]
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (t : ℕ) (ht : t ≤ w.ys.length) (u : List PQ) :
    (∀ r, (condVec C w t u).getD r 0 = 0) ↔
      ∀ k < t, PowerSeries.coeff k (numTrue (checkC01_basis (checkC01_mcPow C hS)) hε u) = 0 := by
  have pc := placeCheck_of hw
  have hμm := monic_of_checkIrrQZ pc.μIrr
  have hd : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (Fact.out : Irreducible (tp w.μ)).natDegree_pos
  set hmax := checkC01_basis (checkC01_mcPow C hS)
  have happ := approx_num hmax hμm hε u
  -- `nred μ p = 0` iff its coordinates vanish
  have hnred : ∀ p : PQ, nred w.μ p = 0 ↔ ∀ q < w.μ.natDegree, (nred w.μ p).coeff q = 0 := by
    intro p
    refine ⟨fun h q _ => by rw [h, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero],
      fun h => ?_⟩
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    ext q
    rw [Polynomial.coeff_zero, ← CPolynomial.coeff_toPoly]
    by_cases hq : q < w.μ.natDegree
    · exact h q hq
    · rw [CPolynomial.coeff_toPoly, toPoly_nred hμm]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have := Polynomial.natDegree_modByMonic_lt (tp p) hμm (fun h1 =>
        (Fact.out : Irreducible (tp w.μ)).not_isUnit (h1 ▸ isUnit_one))
      rw [← CPolynomial.natDegree_toPoly] at this
      omega
  rw [condVec_eq_map C w t u hd]
  constructor
  · intro h k hk
    rw [← happ k (by omega), ← ev_nred hμm, (hnred _).2 fun q hq => ?_, map_zero]
    have := h (k * w.μ.natDegree + q)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by nlinarith),
      Option.map_some, Option.getD_some, show (k * w.μ.natDegree + q) / w.μ.natDegree = k by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt hq, zero_add],
      show (k * w.μ.natDegree + q) % w.μ.natDegree = q by
        rw [show k * w.μ.natDegree + q = q + w.μ.natDegree * k by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hq]] at this
    exact this
  · intro h r
    by_cases hr : r < t * w.μ.natDegree
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      have hk : r / w.μ.natDegree < t := (Nat.div_lt_iff_lt_mul hd).2 hr
      have h0 : nred w.μ (lget (w.elemSeries C (powB C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
          (r / w.μ.natDegree)) = 0 := by
        rw [← ev_nred_eq_zero hμm, ev_nred hμm, happ _ (by omega)]; exact h _ hk
      rw [h0, CPolynomial.coeff_toPoly, CPolynomial.toPoly_zero, Polynomial.coeff_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

end Place

end Risch.AlgC.M1
