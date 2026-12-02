import Risch.Roots.FQ.Code
import Mathlib.Data.List.Indexes

/-!
# ADR 0059 stage 59-F2: the representation layer

`toMQ` is `denK` cast to `ℚ` through `polyRingEquiv` (`toMQ_spec`); `clearQ` is `clearZ` cast
(`clearQ_spec`); the specialization `specQ` at an integer point is the cast of the evaluation of the
cleared polynomial over `ℤ[c]` (`polyZ`).
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section FQ
variable {k : ℕ}

/-- `CMvPolynomial (k+1) ℚ ≃+* MvPolynomial (Fin (k+1)) ℚ`. -/
noncomputable abbrev Φ (k : ℕ) : MQ k ≃+* MvPolynomial (Fin (k + 1)) ℚ := CPoly.polyRingEquiv

/-- The cast `ℤ[c] → ℚ[c]`. -/
noncomputable abbrev ZQ (k : ℕ) : MvPolynomial (Fin (k + 1)) ℤ →+* MvPolynomial (Fin (k + 1)) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

/-- The substitution of `denK`. -/
noncomputable def σK (k : ℕ) (v : ℕ) : MvPolynomial (Fin (k + 1)) ℤ :=
  if h : v < k + 1 then MvPolynomial.X (⟨v, h⟩ : Fin (k + 1)) else 0

theorem denK_eq (x : SP) : denK k x = MvPolynomial.aeval (σK k) (SP.den x) := rfl

theorem Φ_varQ (v : ℕ) : Φ k (varQ k v) = ZQ k (σK k v) := by
  unfold varQ σK
  split
  · rw [CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_X, MvPolynomial.map_X]
  · rw [map_zero, map_zero]

mutual
/-- **R-S12's first half: `toMQ` is `denK` cast to `ℚ`.** -/
theorem toMQ_spec : (x : SP) → Φ k (toMQ k x) = ZQ k (denK k x)
  | .c a => by
    rw [denK_eq]
    simp [toMQ, SP.den, CPoly.coe_polyRingEquiv, CPoly.CMvPolynomial.fromCMvPolynomial_C]
  | .p v ts => by
    rw [denK_eq]
    show Φ k (toMQ.toMQT k v ts) = _
    rw [toMQT_spec v ts]
    rfl
theorem toMQT_spec (v : ℕ) : (ts : List (ℕ × SP)) →
    Φ k (toMQ.toMQT k v ts) = ZQ k (MvPolynomial.aeval (σK k) (SP.den.denT v ts))
  | [] => by simp [toMQ.toMQT, SP.den.denT]
  | (e, a) :: ts => by
    rw [toMQ.toMQT, SP.den.denT, map_add, map_mul, map_pow, toMQ_spec a, toMQT_spec v ts,
      Φ_varQ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, map_add, map_mul, map_pow, denK_eq]
end

/-! ### Clearing denominators -/

/-- The meaning of `clearQ` over `ℤ[c]`. -/
noncomputable def clearZ (ps : List (FQpair k)) : List (MvPolynomial (Fin (k + 1)) ℤ) :=
  ps.mapIdx fun i p =>
    denK k p.n.val * ((ps.mapIdx fun j q => if i = j then 1 else denK k q.d.val).prod)

theorem length_clearQ (ps : List (FQpair k)) : (clearQ ps).length = ps.length := by
  simp [clearQ]
theorem length_clearZ (ps : List (FQpair k)) : (clearZ ps).length = ps.length := by
  simp [clearZ]

/-- **`clearQ` is `clearZ` cast to `ℚ`.** -/
theorem clearQ_spec (ps : List (FQpair k)) : (clearQ ps).map (Φ k) = (clearZ ps).map (ZQ k) := by
  refine List.ext_getElem (by simp [length_clearQ, length_clearZ]) fun i h1 h2 => ?_
  simp only [List.getElem_map, clearQ, clearZ, List.getElem_mapIdx, map_mul, map_list_prod,
    toMQ_spec]
  congr 2
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_map, List.getElem_mapIdx]
  split_ifs
  · simp
  · exact toMQ_spec _

/-! ### A polynomial from its coefficient list -/

/-- `Σ lᵢ zⁱ`. -/
noncomputable def polyOf {R : Type*} [Semiring R] (l : List R) : Polynomial R :=
  ∑ i ∈ Finset.range l.length, Polynomial.monomial i (l.getD i 0)

theorem coeff_polyOf {R : Type*} [Semiring R] (l : List R) (i : ℕ) :
    (polyOf l).coeff i = l.getD i 0 := by
  rw [polyOf, Polynomial.finsetSum_coeff]
  by_cases hi : i < l.length
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Polynomial.coeff_monomial, if_neg hj])
      (fun h => absurd (Finset.mem_range.2 hi) h), Polynomial.coeff_monomial, if_pos rfl]
  · rw [Finset.sum_eq_zero fun j hj => by
      rw [Polynomial.coeff_monomial, if_neg (fun h : j = i => hi (h ▸ Finset.mem_range.1 hj))]]
    rw [List.getD_eq_default _ _ (by omega)]

theorem map_polyOf {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List R) :
    (polyOf l).map f = polyOf (l.map f) := by
  ext i
  rw [Polynomial.coeff_map, coeff_polyOf, coeff_polyOf, ← map_zero f, List.getD_map]

/-- The cleared polynomial over `ℤ[c]`. -/
noncomputable def polyZ (ps : List (FQpair k)) : Polynomial (MvPolynomial (Fin (k + 1)) ℤ) :=
  polyOf (clearZ ps)

/-! ### The specialization -/

/-- **The specialization of the cleared polynomial at an integer point** is the cast of the
evaluation of `polyZ`. -/
theorem toPoly_specQ_clearQ (ps : List (FQpair k)) (a : Fin (k + 1) → ℤ) :
    CPolynomial.toPoly (specQ (clearQ ps) a) =
      ((polyZ ps).map (MvPolynomial.eval a)).map (Int.castRingHom ℚ) := by
  ext i
  rw [← CPolynomial.coeff_toPoly, specQ, CPolynomial.coeff_ofArray, Polynomial.coeff_map,
    Polynomial.coeff_map, polyZ, coeff_polyOf]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  have key : ((clearQ ps)[i]?).map (Φ k) = ((clearZ ps)[i]?).map (ZQ k) := by
    rw [← List.getElem?_map, ← List.getElem?_map, clearQ_spec]
  rcases hz : (clearZ ps)[i]? with _ | z
  · rw [hz, Option.map_none, Option.map_eq_none_iff] at key
    rw [key]; simp
  · rw [hz, Option.map_some, Option.map_eq_some_iff] at key
    obtain ⟨s, hs, hsz⟩ := key
    rw [hs]
    simp only [Option.map_some, Option.getD_some]
    rw [CPoly.eval_equiv, ← CPoly.coe_polyRingEquiv]
    change MvPolynomial.eval _ (Φ k s) = _
    rw [hsz, MvPolynomial.eval_map, MvPolynomial.eval₂_comp]
    rfl

/-! ### The cleared polynomial in the fraction field -/

/-- The product of the denominators' images. -/
noncomputable def Δ (ps : List (FQpair k)) : FQpair.Fk k := (ps.map fun q => FQpair.ι q.d).prod

theorem Δ_ne_zero (ps : List (FQpair k)) : Δ ps ≠ 0 := by
  rw [Δ]
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨q, -, hq⟩ := List.mem_map.1 h
  exact FQpair.ι_ne_zero q.hd hq

/-- A product with one factor left out, times that factor. -/
theorem prod_ite_mul {M : Type*} [CommMonoid M] (l : List M) (i : ℕ) (hi : i < l.length) :
    (l.mapIdx fun j x => if i = j then 1 else x).prod * l[i] = l.prod := by
  rw [List.mapIdx_eq_ofFn, List.prod_ofFn]
  conv_rhs => rw [← List.ofFn_getElem (xs := l), List.prod_ofFn]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin l.length => l[(j : ℕ)])
      (Finset.mem_univ ⟨i, hi⟩),
    ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin l.length => if i = (j : ℕ) then 1 else l.get j) (Finset.mem_univ ⟨i, hi⟩)]
  rw [if_pos rfl, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h.symm))]
  rfl

/-- **The cleared polynomial is `Δ · S`** in the fraction field, for checked representatives. -/
theorem polyZ_map_frac (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) :
    (polyZ ps).map (algebraMap _ (FQpair.Fk k)) =
      Polynomial.C (Δ ps) * (CPolynomial.toPoly S).map toFracHom := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, polyZ, coeff_polyOf,
    ← CPolynomial.coeff_toPoly]
  obtain ⟨hlen, hrep⟩ := hps
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem _ _ (by rw [length_clearZ]; exact hi), ← hrep i hi,
      List.getD_eq_getElem _ _ hi]
    simp only [clearZ, List.getElem_mapIdx, map_mul, map_list_prod]
    change FQpair.ι _ * _ = Δ ps * FQpair.value _
    rw [FQpair.value, Δ, ← prod_ite_mul (ps.map fun q => FQpair.ι q.d) i (by simpa using hi)]
    have hd := FQpair.ι_ne_zero (ps[i]).hd
    rw [List.getElem_map]
    field_simp
    congr 1
    refine congrArg List.prod (List.ext_getElem (by simp) fun j _ _ => ?_)
    simp only [List.getElem_map, List.getElem_mapIdx]
    split_ifs <;> simp [FQpair.ι]
  · rw [List.getD_eq_default _ _ (by rw [length_clearZ]; omega), map_zero,
      CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [← CPolynomial.natDegree_toPoly]; omega), map_zero, mul_zero]

end FQ

end Risch.Roots
