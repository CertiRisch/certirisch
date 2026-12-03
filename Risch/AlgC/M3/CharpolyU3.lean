import Risch.AlgC.M3.InfDefs

/-!
# ADR 0060 stage S3: `charpolyU` vanishes at `β(u)` (`uᵍ = c ≠ 0`) — M3-D6b's correctness

**Cyclic-specific** (the algebra `ℚ[u]/(uᵍ − c)`). With `ω` any root of `uᵍ = c`, `evalU β ω = Σ βₘωᵐ`:
* `evalU_uMul`, `evalU_uPow`: `uMul`/`uPow` compute in `ℚ[u]/(uᵍ − c)`;
* `sum_evalU`: over the roots `ζⁱ·u` (`ζ` a primitive `g`-th root), `Σᵢ evalU l (ζⁱu) = g·l₀`, so `p_k`
  (charpolyU's power sums) are `Σᵢ β(ζⁱu)ᵏ`;
* Newton's identities (`MvPolynomial.mul_esymm_eq_sum`): charpolyU's `es` are the elementary symmetric
  functions of the `β(ζⁱu)`; Vieta: `charpolyU = Πᵢ (Z − β(ζⁱu))`.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.G5

variable {Ck : Type} [Field Ck] [CharZero Ck]

/-- `Σ_{m<g} lₘ ωᵐ`. -/
noncomputable def evalU (g : ℕ) (l : List ℚ) (ω : Ck) : Ck :=
  ∑ m ∈ Finset.range g, algebraMap ℚ Ck (sget l m) * ω ^ m

lemma sget_uMul (g : ℕ) (c : ℚ) (a b : List ℚ) {k : ℕ} (hk : k < g) :
    sget (uMul g c a b) k = ∑ i ∈ Finset.range g, ∑ j ∈ Finset.range g,
      (if i + j = k then sget a i * sget b j else if i + j = k + g then c * sget a i * sget b j else 0) := by
  rw [uMul, sget, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    Risch.GC.list_sum_range]
  exact Finset.sum_congr rfl fun i _ => Risch.GC.list_sum_range _ _

/-- **`uMul` multiplies in `ℚ[u]/(uᵍ − c)`.** -/
lemma evalU_uMul (g : ℕ) (c : ℚ) (a b : List ℚ) (ω : Ck) (hω : ω ^ g = algebraMap ℚ Ck c) :
    evalU g (uMul g c a b) ω = evalU g a ω * evalU g b ω := by
  classical
  rw [evalU, evalU, evalU, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun k hk => by rw [sget_uMul g c a b (Finset.mem_range.1 hk)]]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  by_cases hij : i + j < g
  · rw [Finset.sum_eq_single (i + j)]
    · rw [if_pos rfl, map_mul, pow_add]; ring
    · intro k _ hk; rw [if_neg (Ne.symm hk), if_neg (by omega), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hij) h
  · rw [Finset.sum_eq_single (i + j - g)]
    · rw [if_neg (by omega), if_pos (by omega), map_mul, map_mul, ← hω]
      have h : ω ^ i * ω ^ j = ω ^ g * ω ^ (i + j - g) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (-(algebraMap ℚ Ck (sget a i) * algebraMap ℚ Ck (sget b j))) * h
    · intro k hk' hk
      have := Finset.mem_range.1 hk'
      rw [if_neg (by omega), if_neg (by omega), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma uPow_succ (g : ℕ) (c : ℚ) (a : List ℚ) (k : ℕ) : uPow g c a (k + 1) = uMul g c (uPow g c a k) a := by
  rw [uPow, uPow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma evalU_one (g : ℕ) (hg : 1 ≤ g) (ω : Ck) : evalU g (1 :: List.replicate (g - 1) 0) ω = 1 := by
  rw [evalU, Finset.sum_eq_single 0]
  · simp [sget]
  · intro m hm hm0
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have : sget (1 :: List.replicate (g - 1) (0 : ℚ)) (m' + 1) = 0 := by
      simp only [sget, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    rw [this, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **`uPow` powers in `ℚ[u]/(uᵍ − c)`.** -/
lemma evalU_uPow (g : ℕ) (hg : 1 ≤ g) (c : ℚ) (a : List ℚ) (ω : Ck) (hω : ω ^ g = algebraMap ℚ Ck c) (k : ℕ) :
    evalU g (uPow g c a k) ω = evalU g a ω ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact evalU_one g hg ω
  | succ k ih => rw [uPow_succ, evalU_uMul g c _ _ ω hω, ih, pow_succ]

/-- **The trace:** over the roots `ζⁱu` of `uᵍ = c`, `Σᵢ evalU l (ζⁱu) = g·l₀`. -/
lemma sum_evalU (g : ℕ) (hg : 1 ≤ g) {ζ : Ck} (hζ : IsPrimitiveRoot ζ g) (u : Ck) (l : List ℚ) :
    ∑ i ∈ Finset.range g, evalU g l (ζ ^ i * u) = (g : Ck) * algebraMap ℚ Ck (sget l 0) := by
  simp only [evalU]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro m hm hm0
    have hm' := Finset.mem_range.1 hm
    rw [← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range g, (ζ ^ i * u) ^ m = u ^ m * ∑ i ∈ Finset.range g, (ζ ^ m) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m]; ring
    have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hm'
    have h2 : ∑ i ∈ Finset.range g, (ζ ^ m) ^ i = 0 := by
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    rw [h1, h2, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- charpolyU's step on the `es` list. -/
def esStep (pk : ℕ → ℚ) (es : List ℚ) (k : ℕ) : List ℚ :=
  es ++ [((List.range (k + 1)).map fun i => (-1 : ℚ) ^ i * sget es (k - i) * pk (i + 1)).sum / ((k : ℚ) + 1)]

def esF (pk : ℕ → ℚ) (K : ℕ) : List ℚ := (List.range K).foldl (esStep pk) [1]

lemma esF_succ (pk : ℕ → ℚ) (K : ℕ) : esF pk (K + 1) = esStep pk (esF pk K) K := by
  rw [esF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

lemma length_esF (pk : ℕ → ℚ) (K : ℕ) : (esF pk K).length = K + 1 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [esF_succ, esStep, List.length_append, ih]; rfl

lemma sget_esF_succ_lt (pk : ℕ → ℚ) (K i : ℕ) (hi : i ≤ K) : sget (esF pk (K + 1)) i = sget (esF pk K) i := by
  rw [esF_succ, esStep, sget, sget, List.getD_append _ _ _ _ (by rw [length_esF]; omega)]

lemma sget_esF_mono (pk : ℕ → ℚ) (i K : ℕ) (hi : i ≤ K) : ∀ K', K ≤ K' → sget (esF pk K') i = sget (esF pk K) i := by
  intro K' hK'
  induction K' with
  | zero => obtain rfl : K = 0 := by omega
            rfl
  | succ K' ih =>
    rcases Nat.eq_or_lt_of_le hK' with h | h
    · rw [h]
    · rw [sget_esF_succ_lt pk K' i (by omega), ih (by omega)]

lemma sget_esF_zero (pk : ℕ → ℚ) (K : ℕ) : sget (esF pk K) 0 = 1 := by
  rw [sget_esF_mono pk 0 0 le_rfl K (Nat.zero_le _)]; rfl

lemma sget_esF_new (pk : ℕ → ℚ) (k : ℕ) :
    sget (esF pk (k + 1)) (k + 1) =
      ((List.range (k + 1)).map fun i => (-1 : ℚ) ^ i * sget (esF pk k) (k - i) * pk (i + 1)).sum / ((k : ℚ) + 1) := by
  rw [esF_succ, esStep, sget, List.getD_append_right _ _ _ _ (by rw [length_esF]), length_esF, Nat.sub_self]
  rfl

/-- **Newton's identities read through `b`:** the `es` list's entries are `b`'s elementary symmetric
functions, when its power sums are `pk`. -/
lemma esF_esymm {n : ℕ} (b : Fin n → Ck) (pk : ℕ → ℚ)
    (hp : ∀ k, 1 ≤ k → algebraMap ℚ Ck (pk k) = ∑ i, b i ^ k) :
    ∀ k K, k ≤ K → algebraMap ℚ Ck (sget (esF pk K) k) = (Finset.univ.val.map b).esymm k := by
  classical
  have hE : ∀ j, MvPolynomial.eval b (MvPolynomial.esymm (Fin n) Ck j) = (Finset.univ.val.map b).esymm j :=
    fun j => MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) Ck j b
  have hP : ∀ j, MvPolynomial.eval b (MvPolynomial.psum (Fin n) Ck j) = ∑ i, b i ^ j := fun j => by
    simp [MvPolynomial.psum]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro K hK
    rcases k with _ | k
    · rw [sget_esF_zero, map_one, Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
        Multiset.prod_zero, Multiset.sum_singleton]
    rw [sget_esF_mono pk (k + 1) (k + 1) le_rfl K hK, sget_esF_new, map_div₀, map_list_sum, List.map_map,
      Risch.GC.list_sum_range]
    have hN := congrArg (MvPolynomial.eval b) (MvPolynomial.mul_esymm_eq_sum (Fin n) Ck (k + 1))
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hE, hP] at hN
    rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      if_neg (by omega), add_zero] at hN
    have hk1 : ((k : Ck) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hc : algebraMap ℚ Ck ((k : ℚ) + 1) = ((k + 1 : ℕ) : Ck) := by push_cast; ring
    rw [hc, div_eq_iff (by push_cast; exact hk1), mul_comm, hN, Finset.mul_sum]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [if_pos (by simp only; omega), Function.comp_apply, map_mul, map_mul, map_pow, map_neg, map_one,
      show k - (k + 1 - 1 - i) = i by omega, show k + 1 - 1 - i + 1 = k + 1 - i by omega,
      show k + 1 - 1 - i = k - i by omega, ih i (by omega) k (by omega), hp (k + 1 - i) (by omega)]
    simp only
    have hsign : ((-1 : Ck) ^ (k + 1 + 1)) * (-1) ^ i = (-1) ^ (k - i) := by
      rw [← pow_add, show k + 1 + 1 + i = (k - i) + 2 * (i + 1) by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [← hsign]; ring

section Root

variable [IsAlgClosed Ck]

lemma cval_ofList (z : Ck) (cs : List ℚ) :
    Risch.AlgC.cval z (Risch.GC.ofList cs) = ∑ i ∈ Finset.range cs.length, algebraMap ℚ Ck (cs.getD i 0) * z ^ i := by
  rw [Risch.AlgC.M2.cval_hom, Risch.GC.ofList, map_list_sum, map_list_sum, List.map_map, List.map_map,
    Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, map_mul, map_pow, CPolynomial.ringEquiv_apply, Risch.NumField.toPoly_pC,
    Risch.AlgC.M1.toPoly_pX, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-- **M3-D6b's correctness:** `charpolyU g c β` vanishes at `β(u) = Σ βₘuᵐ` for every `u` with `uᵍ = c`.
Cyclic-specific. -/
theorem charpolyU_root (g : ℕ) (hg : 1 ≤ g) (c : ℚ) (β : List ℚ) (u : Ck) (hu : u ^ g = algebraMap ℚ Ck c) :
    Risch.AlgC.cval (evalU g β u) (charpolyU g c β) = 0 := by
  classical
  haveI : NeZero (g : Ck) := ⟨by exact_mod_cast (show g ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck g
  set b : Fin g → Ck := fun i => evalU g β (ζ ^ (i : ℕ) * u) with hb
  have hroot : ∀ i : ℕ, (ζ ^ i * u) ^ g = algebraMap ℚ Ck c := fun i => by
    rw [mul_pow, ← pow_mul, mul_comm i g, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hu]
  set pk : ℕ → ℚ := fun k => (g : ℚ) * sget (uPow g c β k) 0 with hpk
  have hp : ∀ k, 1 ≤ k → algebraMap ℚ Ck (pk k) = ∑ i, b i ^ k := fun k _ => by
    rw [hpk, map_mul, map_natCast, ← sum_evalU g hg hζ u, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => evalU_uPow g hg c β _ (hroot i) k
  set P : Ck[X] := ((Finset.univ.val.map b).map fun t => Polynomial.X - Polynomial.C t).prod with hP
  have hcard : Multiset.card (Finset.univ.val.map b) = g := by simp
  have hcoef : ∀ j, j ≤ g → algebraMap ℚ Ck ((-1 : ℚ) ^ (g - j) * sget (esF pk g) (g - j)) = P.coeff j := by
    intro j hj
    rw [hP, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hj), hcard, map_mul, map_pow, map_neg, map_one,
      esF_esymm b pk hp (g - j) g (by omega)]
  have hPdeg : P.natDegree = g := by
    rw [hP, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  change Risch.AlgC.cval (evalU g β u)
    (Risch.GC.ofList ((List.range (g + 1)).map fun j => (-1 : ℚ) ^ (g - j) * sget (esF pk g) (g - j))) = 0
  rw [cval_ofList, List.length_map, List.length_range]
  have h1 : ∑ i ∈ Finset.range (g + 1), algebraMap ℚ Ck
      (((List.range (g + 1)).map fun j => (-1 : ℚ) ^ (g - j) * sget (esF pk g) (g - j)).getD i 0) *
        evalU g β u ^ i = P.eval (evalU g β u) := by
    rw [Polynomial.eval_eq_sum_range' (n := g + 1) (by rw [hPdeg]; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simp; have := Finset.mem_range.1 hi; omega), List.getElem_map, List.getElem_range,
      hcoef i (by have := Finset.mem_range.1 hi; omega)]
  rw [h1, hP, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero]
  rw [Multiset.map_map, Multiset.mem_map]
  refine ⟨b ⟨0, by omega⟩, Multiset.mem_map.2 ⟨⟨0, by omega⟩, by simp, rfl⟩, ?_⟩
  simp [hb]

end Root

end Risch.AlgC.M3
