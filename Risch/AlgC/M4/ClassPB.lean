import Risch.AlgC.M4.ClassPBRows
import Risch.AlgC.M4.GoodRed
import Risch.AlgC.M3.CharpolyU3
import Risch.Rational.Squarefree
import Risch.Rational.RatFn

/-!
# ADR 0062 `classPB_iff`

`classPB C = true ↔ ClassP C` (M4-S0b): the shape, H2 (`gcd(F_n(1, Y), F_n′(1, Y)) = 1` iff `F_n(1, Y)` separable),
smoothness at infinity (from H2), and affine smoothness over `ℚ̄` iff the monic gcd of the `n × n` minors of
`smoothRows` is `1` (`ClassPBCore`: (A) a singular point kills every minor at its `x`; (B), (C) a common zero `ξ`
of the minors gives a singular point over `x = ξ`).
-/

open Polynomial Risch.GC Risch.GC.K CompPoly

namespace Risch.AlgC.M4.PB

/-! ### The gcd fold -/

section Fold

variable {α : Type*} (m : α → PQ)

theorem fold_dvd : ∀ (l : List α) (g : PQ),
    CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g) ∣ CPolynomial.toPoly g ∧
      ∀ S ∈ l, CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g) ∣ CPolynomial.toPoly (m S) := by
  intro l
  induction l with
  | nil => intro g; simp
  | cons S l ih =>
    intro g
    obtain ⟨h1, h2⟩ := ih (CPolynomial.gcdMonic g (m S))
    rw [List.foldl_cons]
    rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at h1
    refine ⟨h1.trans ((normalize_dvd_iff).2 (EuclideanDomain.gcd_dvd_left _ _)), fun S' hS' => ?_⟩
    rcases List.mem_cons.1 hS' with rfl | h
    · exact h1.trans ((normalize_dvd_iff).2 (EuclideanDomain.gcd_dvd_right _ _))
    · exact h2 S' h

theorem fold_eval {L : Type*} [CommRing L] (φ : ℚ[X] →+* L) : ∀ (l : List α) (g : PQ),
    φ (CPolynomial.toPoly g) = 0 → (∀ S ∈ l, φ (CPolynomial.toPoly (m S)) = 0) →
      φ (CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g)) = 0 := by
  intro l
  induction l with
  | nil => intro g hg _; simpa using hg
  | cons S l ih =>
    intro g hg hl
    rw [List.foldl_cons]
    refine ih _ ?_ fun S' hS' => hl S' (List.mem_cons_of_mem _ hS')
    rw [CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, normalize_apply, map_mul,
      EuclideanDomain.gcd_eq_gcd_ab, map_add, map_mul, map_mul, hg, hl S (List.mem_cons_self ..)]
    ring

end Fold

/-! ### The rows at `x = ξ` -/

section Eval

variable {L : Type} [Field L] [Algebra ℚ L] (C : Curve)

/-- `q ↦ q(ξ)`. -/
noncomputable abbrev evξ (ξ : L) : ℚ[X] →+* L := eval₂RingHom (algebraMap ℚ L) ξ

/-- The `(k, t)` entry of `smoothRows` at `x = ξ`. -/
noncomputable def rowAt (ξ : L) (k t : ℕ) : L := evξ ξ (CPolynomial.toPoly (lget ((smoothRows C).getD k []) t))

theorem rowAt_eq (hv : C.low.length = C.n) (ξ : L) (k t : ℕ) (hk : k < 2 * C.n) :
    rowAt C ξ k t = ((X ^ (k / 2) * (if k % 2 = 0 then (dXL C.toPoly).map (evξ ξ) else
      (derivative C.toPoly).map (evξ ξ))) %ₘ C.toPoly.map (evξ ξ)).coeff t := by
  rw [rowAt, ← Risch.GC.K.coeff_toPolyY, toPolyY_row C hv k hk, ← coeff_map,
    map_modByMonic _ (Risch.GC.K.toPoly_monic C), Polynomial.map_mul, Polynomial.map_pow, map_X]
  split_ifs <;> rfl

/-- A minor of `smoothRows`, at `x = ξ`. -/
theorem minor_eval (ξ : L) (S : List ℕ) (hS : S.length = C.n) :
    evξ ξ (CPolynomial.toPoly (mdet (S.map fun r => (smoothRows C).getD r []) C.n)) =
      (Matrix.of fun i j : Fin C.n => rowAt C ξ (S.getD i 0) j).det := by
  rw [Risch.GC.K.toPoly_mdet, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Risch.GC.K.toMat, Matrix.of_apply, rowAt, mget, lget]
  have hi : (i : ℕ) < S.length := by rw [hS]; exact i.2
  have h1 : (S.map fun r => (smoothRows C).getD r []).getD i [] = (smoothRows C).getD (S.getD i 0) [] := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem S 0 hi]
  rw [h1]

end Eval

/-! ### Affine smoothness -/

section Affine

abbrev Qb := AlgebraicClosure ℚ

theorem fold_normalize {α : Type*} (m : α → PQ) : ∀ (l : List α) (g : PQ), l ≠ [] →
    ∃ x, CPolynomial.toPoly (l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) g) = normalize x := by
  intro l
  induction l with
  | nil => intro g h; exact absurd rfl h
  | cons S l ih =>
    intro g _
    rw [List.foldl_cons]
    rcases eq_or_ne l [] with rfl | hl
    · exact ⟨_, by rw [List.foldl_nil, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]⟩
    · exact ih _ hl

theorem evalAt_map_Qb (P : ℚ[X][X]) (ξ η : Qb) :
    evalAt (P.map (mapRingHom (algebraMap ℚ Qb))) ξ η = (P.map (evξ ξ)).eval η := by
  rw [evalAt, Polynomial.map_map]
  congr 2
  refine RingHom.ext fun q => ?_
  simp [eval_map]

/-- **Affine smoothness over `ℚ̄` iff the minors' gcd is `1`.** -/
theorem affine_iff (C : Curve) (hv : C.low.length = C.n) (hn : 1 ≤ C.n) :
    (∀ ξ η : Qb, evalAt (C.toPoly.map (mapRingHom (algebraMap ℚ Qb))) ξ η = 0 →
      evalAt (dXL (C.toPoly.map (mapRingHom (algebraMap ℚ Qb)))) ξ η ≠ 0 ∨
        evalAt (derivative (C.toPoly.map (mapRingHom (algebraMap ℚ Qb)))) ξ η ≠ 0) ↔ minorsGcd C = 1 := by
  classical
  set n := C.n
  have hFm := Risch.GC.K.toPoly_monic C
  have hFn : C.toPoly.natDegree = n := Risch.GC.K.natDegree_curve C hv
  have hsing : ∀ ξ η : Qb, (evalAt (C.toPoly.map (mapRingHom (algebraMap ℚ Qb))) ξ η = 0 ∧
      evalAt (dXL (C.toPoly.map (mapRingHom (algebraMap ℚ Qb)))) ξ η = 0 ∧
        evalAt (derivative (C.toPoly.map (mapRingHom (algebraMap ℚ Qb)))) ξ η = 0) ↔
      ((C.toPoly.map (evξ ξ)).IsRoot η ∧ ((dXL C.toPoly).map (evξ ξ)).IsRoot η ∧
        ((derivative C.toPoly).map (evξ ξ)).IsRoot η) := fun ξ η => by
    rw [dXL_map, derivative_map, evalAt_map_Qb, evalAt_map_Qb, evalAt_map_Qb]; rfl
  have hfm : ∀ ξ : Qb, (C.toPoly.map (evξ ξ)).Monic := fun ξ => hFm.map _
  have hfn : ∀ ξ : Qb, (C.toPoly.map (evξ ξ)).natDegree = n := fun ξ => by rw [hFm.natDegree_map, hFn]
  set l := (List.range (2 * n)).sublistsLen n
  set m : List ℕ → PQ := fun S => mdet (S.map fun r => (smoothRows C).getD r []) n
  have hmg : minorsGcd C = l.foldl (fun g S => CPolynomial.gcdMonic g (m S)) 0 := rfl
  have hSlen : ∀ S ∈ l, S.length = n := fun S hS => (List.mem_sublistsLen.1 hS).2
  have hSlt : ∀ S ∈ l, ∀ i : Fin n, S.getD i 0 < 2 * n := fun S hS i => by
    have hi : (i : ℕ) < S.length := by rw [hSlen S hS]; exact i.2
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_range.1 ((List.mem_sublistsLen.1 hS).1.subset (List.getElem_mem hi))
  constructor
  · -- smooth ⇒ the gcd is `1`
    intro hsm
    by_contra hg
    set g := CPolynomial.toPoly (minorsGcd C)
    have hl : l ≠ [] := by
      intro h0
      have : List.range n ∈ l := List.mem_sublistsLen.2
        ⟨(List.range_sublist).2 (by omega), List.length_range⟩
      rw [h0] at this; exact List.not_mem_nil this
    obtain ⟨x, hx⟩ := fold_normalize m l 0 hl
    have hgx : g = normalize x := by rw [← hx, ← hmg]
    have hgu : ¬ IsUnit g := by
      intro hu
      rw [hgx] at hu
      have hxu : IsUnit x := by rw [normalize_apply] at hu; exact isUnit_of_mul_isUnit_left hu
      apply hg
      apply CPolynomial.toPoly_injective
      rw [CPolynomial.toPoly_one]
      change g = 1
      rw [hgx]; exact normalize_eq_one.2 hxu
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Qb, evξ ξ g = 0 := by
      rcases eq_or_ne g 0 with h0 | h0
      · exact ⟨0, by rw [h0, map_zero]⟩
      · have hdeg : (g.map (algebraMap ℚ Qb)).degree ≠ 0 := by
          rw [degree_map]; exact fun h => hgu (isUnit_iff_degree_eq_zero.2 h)
        obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root _ hdeg
        exact ⟨ξ, by rw [IsRoot, eval_map] at hξ; exact hξ⟩
    -- every minor vanishes at `ξ`
    have hmin : ∀ S ∈ l, evξ ξ (CPolynomial.toPoly (m S)) = 0 := fun S hS => by
      obtain ⟨q, hq⟩ := (fold_dvd m l 0).2 S hS
      rw [← hmg] at hq
      change CPolynomial.toPoly (m S) = g * q at hq
      rw [hq, map_mul, hξ, zero_mul]
    set M : Matrix (Fin (2 * n)) (Fin n) Qb := Matrix.of fun k t => rowAt C ξ k t
    have hker : ¬ ∀ v, M.mulVec v = 0 → v = 0 := by
      intro hinj
      obtain ⟨o, ho⟩ := exists_minor_ne_zero M hinj
      have hS := ofFn_mem_sublistsLen o
      apply ho
      rw [← hmin _ hS, minor_eval C ξ _ (by rw [List.length_ofFn])]
      congr 1
      ext i j
      simp [M, List.getD_eq_getElem?_getD, i.isLt]
    push Not at hker
    obtain ⟨v, hMv, hv0⟩ := hker
    set w : ℕ → Qb := fun t => if h : t < n then v ⟨t, h⟩ else 0
    have hrow : ∀ k (hk : k < 2 * n), ∑ t ∈ Finset.range n, rowAt C ξ k t * w t = 0 := fun k hk => by
      have := congrFun hMv ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply] at this
      rw [← Fin.sum_univ_eq_sum_range (fun t => rowAt C ξ k t * w t)]
      simpa [w] using this
    by_cases hcr : ∃ η, (C.toPoly.map (evξ ξ)).IsRoot η ∧ ((dXL C.toPoly).map (evξ ξ)).IsRoot η ∧
        ((derivative C.toPoly).map (evξ ξ)).IsRoot η
    · obtain ⟨η, hη⟩ := hcr
      obtain ⟨h1, h2, h3⟩ := (hsing ξ η).2 hη
      rcases hsm ξ η h1 with h | h
      · exact h h2
      · exact h h3
    · push Not at hcr
      have hw := orth_zero _ _ _ (hfm ξ) n (hfn ξ) hn (fun η hη => hcr η hη.1 hη.2.1 hη.2.2) w
        (fun i hi => by
          have := hrow (2 * i) (by omega)
          simp only [rowAt_eq C hv ξ _ _ (show 2 * i < 2 * n by omega)] at this
          simpa [Nat.mul_mod_right, Nat.mul_div_cancel_left i two_pos] using this)
        (fun i hi => by
          have := hrow (2 * i + 1) (by omega)
          simp only [rowAt_eq C hv ξ _ _ (show 2 * i + 1 < 2 * n by omega)] at this
          have h1 : (2 * i + 1) / 2 = i := by omega
          have h2 : (2 * i + 1) % 2 = 1 := by omega
          simpa [h1, h2] using this)
      apply hv0
      funext t
      have := hw t t.2
      simpa [w] using this
  · -- the gcd is `1` ⇒ smooth
    intro hg ξ η h0
    by_contra hb
    push Not at hb
    obtain ⟨hf, ha, hb'⟩ := (hsing ξ η).1 ⟨h0, hb.1, hb.2⟩
    have hmin : ∀ S ∈ l, evξ ξ (CPolynomial.toPoly (m S)) = 0 := fun S hS => by
      rw [minor_eval C ξ S (hSlen S hS), ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun j => η ^ (j : ℕ), fun h => ?_, ?_⟩
      · have := congrFun h ⟨0, hn⟩; simp at this
      · funext i
        have hk := hSlt S hS i
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        simp only [Matrix.of_apply]
        rw [Fin.sum_univ_eq_sum_range (fun t => rowAt C ξ (S.getD i 0) t * η ^ t)]
        simp only [rowAt_eq C hv ξ _ _ hk]
        split_ifs
        · exact orth_of_root _ _ (hfm ξ) n (hfn ξ) hn η hf ha _
        · exact orth_of_root _ _ (hfm ξ) n (hfn ξ) hn η hf hb' _
    have := fold_eval m (evξ ξ) l 0 (by rw [CPolynomial.toPoly_zero, map_zero]) hmin
    rw [← hmg, hg, CPolynomial.toPoly_one, map_one] at this
    exact one_ne_zero this

end Affine

/-! ### The shape, H2 and infinity -/

section Assembly

theorem shape_iff (C : Curve) (hv : C.low.length = C.n) :
    (∀ i ∈ List.range C.n, (lget C.low i).natDegree + i ≤ C.n) ↔
      ∀ i j, (C.toPoly.coeff i).coeff j ≠ 0 → i + j ≤ C.n := by
  constructor
  · intro h i j hij
    rw [Risch.GC.K.coeff_toPoly_curve C hv] at hij
    split_ifs at hij with hi
    · rw [coeff_one] at hij; split_ifs at hij with hj
      · omega
      · exact absurd rfl hij
    · by_cases hlt : i < C.n
      · have := h i (List.mem_range.2 hlt)
        have hj := le_natDegree_of_ne_zero hij
        rw [CPolynomial.natDegree_toPoly] at this
        omega
      · rw [Risch.GC.K.lget_eq_zero (by omega), CPolynomial.toPoly_zero, Polynomial.coeff_zero] at hij
        exact absurd rfl hij
  · intro h i hi
    have hlt := List.mem_range.1 hi
    rw [CPolynomial.natDegree_toPoly]
    by_cases h0 : CPolynomial.toPoly (lget C.low i) = 0
    · rw [h0, natDegree_zero]; omega
    · have := h i (CPolynomial.toPoly (lget C.low i)).natDegree (by
        rw [Risch.GC.K.coeff_toPoly_curve C hv, ite_eq_right (by omega)]
        exact mt leadingCoeff_eq_zero.1 h0)
      omega

theorem toPoly_topB (C : Curve) (hv : C.low.length = C.n) : CPolynomial.toPoly (topB C) = topF C.n C.toPoly := by
  rw [topB, ← CPolynomial.ringEquiv_apply, map_list_sum, List.map_map, Risch.GC.list_sum_range, topF]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, CPolynomial.ringEquiv_apply, Risch.NumField.toPoly_pC,
    Risch.AlgC.M1.toPoly_pX]
  rw [← C_mul_X_pow_eq_monomial, CPolynomial.coeff_toPoly, ← Risch.GC.K.coeff_toPolyY, toPolyY_fList C hv]

theorem h2_iff (C : Curve) (hv : C.low.length = C.n) :
    CPolynomial.gcdMonic (topB C) (CPolynomial.derivative (topB C)) = 1 ↔ (topF C.n C.toPoly).Separable := by
  rw [Polynomial.Separable, ← toPoly_topB C hv, ← CPolynomial.derivative_toPoly]
  exact ⟨Risch.Poly.isCoprime_of_gcdMonic_eq_one, Risch.Poly.gcdMonic_eq_one_of_isCoprime⟩

/-- H2 gives smoothness at infinity. -/
theorem smooth_inf (C : Curve) (h2 : (topF C.n C.toPoly).Separable) (β : Qb)
    (hβ : (topF C.n (C.toPoly.map (mapRingHom (algebraMap ℚ Qb)))).IsRoot β) :
    (derivative (topF C.n (C.toPoly.map (mapRingHom (algebraMap ℚ Qb))))).eval β ≠ 0 := by
  rw [topF_map] at hβ ⊢
  have hs := h2.map (f := algebraMap ℚ Qb)
  have := hs.aeval_derivative_ne_zero (x := β) (by rw [coe_aeval_eq_eval]; exact hβ)
  rwa [coe_aeval_eq_eval] at this

/-- **M4-S0b.** -/
theorem classPB_iff_main (C : Curve) : classPB C = true ↔ ClassP C := by
  unfold classPB ClassP ClassPShape
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hn, hv⟩, hsh⟩, hgcd⟩, hmin⟩
    have h2 := (h2_iff C hv).1 hgcd
    refine ⟨⟨hn, hv, (shape_iff C hv).1 hsh⟩, h2, (affine_iff C hv (by omega)).2 hmin, fun β hβ => ?_⟩
    exact Or.inl (smooth_inf C h2 β hβ)
  · rintro ⟨⟨hn, hv, hsh⟩, h2, hsm⟩
    exact ⟨⟨⟨⟨hn, hv⟩, (shape_iff C hv).2 hsh⟩, (h2_iff C hv).2 h2⟩, (affine_iff C hv (by omega)).1 hsm.1⟩

end Assembly

end Risch.AlgC.M4.PB
