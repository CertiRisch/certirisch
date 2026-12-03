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

end Risch.AlgC.M3
