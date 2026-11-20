import Risch.GCInt5b.Defs

/-!
# GI5b (ADR 0043): `ℚ[x][z]` arithmetic at a root of `R`

For a ring map `φ : ℚ[x] → A` and `t ∈ A`, a `ZX` (a polynomial in `z` with `ℚ[x]` coefficients)
is read as the polynomial `zP φ a ∈ A[X]`. `rzAdd`, `rzMul` and scaling are `+`, `·` and `C`-scaling
there (`zP_rzAdd`, `zP_rzMul`, `zP_scale`), and reduction modulo `R` (`rzRed`) keeps the value at
every root `t` of `R` (`eval_zP_rzRed`). These are the algebraic half of GI5b-S1.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

section ZEv

variable {A : Type*} [CommRing A] (φ : PQ →+* A)

/-- `a ∈ ℚ[x][z]` as a polynomial over `A` (coefficients through `φ`). -/
noncomputable def zP (a : ZX) : A[X] :=
  ∑ i ∈ Finset.range a.length, monomial i (φ (rzGet a i))

lemma rzGet_of_le {a : ZX} {i : ℕ} (h : a.length ≤ i) : rzGet a i = 0 := by
  simp [rzGet, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma zP_coeff (a : ZX) (k : ℕ) : (zP φ a).coeff k = φ (rzGet a k) := by
  simp only [zP, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [rzGet_of_le (by simpa using h), map_zero]

lemma zP_ext {a b : ZX} (h : ∀ k, φ (rzGet a k) = φ (rzGet b k)) : zP φ a = zP φ b := by
  ext k; rw [zP_coeff, zP_coeff, h]

@[simp] lemma zP_nil : zP φ [] = 0 := by simp [zP]

lemma rzGet_rzAdd (a b : ZX) (k : ℕ) : rzGet (rzAdd a b) k = rzGet a k + rzGet b k := by
  by_cases hk : k < max a.length b.length
  · simp [rzAdd, rzGet, List.getD_eq_getElem?_getD, hk]
  · rw [rzGet_of_le (by simpa [rzAdd] using hk), rzGet_of_le (by omega), rzGet_of_le (by omega),
      add_zero]

lemma zP_rzAdd (a b : ZX) : zP φ (rzAdd a b) = zP φ a + zP φ b := by
  ext k; rw [coeff_add, zP_coeff, zP_coeff, zP_coeff, rzGet_rzAdd, map_add]

lemma list_sum_range_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma rzGet_rzMul (a b : ZX) (k : ℕ) :
    rzGet (rzMul a b) k = ∑ i ∈ Finset.range (k + 1), rzGet a i * rzGet b (k - i) := by
  by_cases hk : k < a.length + b.length - 1
  · simp only [rzMul, rzGet, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    exact list_sum_range_map _ _
  · rw [rzGet_of_le (by simpa [rzMul] using hk)]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases ha : i < a.length
    · rw [rzGet_of_le (a := b) (by omega), mul_zero]
    · rw [rzGet_of_le (by omega), zero_mul]

lemma zP_rzMul (a b : ZX) : zP φ (rzMul a b) = zP φ a * zP φ b := by
  ext k
  rw [zP_coeff, rzGet_rzMul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, zP_coeff, zP_coeff]

lemma zP_scale (a : ZX) (c : PQ) : zP φ (a.map (· * c)) = zP φ a * C (φ c) := by
  ext k
  rw [coeff_mul_C, zP_coeff, zP_coeff]
  by_cases hk : k < a.length
  · simp [rzGet, List.getD_eq_getElem?_getD, hk]
  · rw [rzGet_of_le (by simpa using hk), rzGet_of_le (by simpa using hk), map_zero, zero_mul]

lemma zP_foldl_rzAdd (l : List ZX) (acc : ZX) :
    zP φ (l.foldl rzAdd acc) = zP φ acc + (l.map (zP φ)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, zP_rzAdd, List.map_cons, List.sum_cons, add_assoc]

/-! ### Reduction modulo `R` -/

/-- `R / lc(R)` over `A` (coefficients through `φ ∘ pC`). -/
noncomputable def rMonic (R : PQ) : A[X] :=
  ∑ j ∈ Finset.range (R.natDegree + 1), monomial j (φ (pC (R.coeff j / R.leadingCoeff)))

lemma rMonic_coeff (R : PQ) (j : ℕ) :
    (rMonic φ R).coeff j = if j ≤ R.natDegree then φ (pC (R.coeff j / R.leadingCoeff)) else 0 := by
  simp only [rMonic, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma rzGet_rzStep (R : PQ) (a : ZX) (k i : ℕ) :
    rzGet (rzStep R a k) i = rzGet a i -
      (if k - R.natDegree ≤ i ∧ i ≤ k then
        pC (R.coeff (i - (k - R.natDegree)) / R.leadingCoeff) * rzGet a k else 0) := by
  by_cases hi : i < max a.length (k + 1)
  · simp only [rzStep, rzGet, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs <;> simp
  · rw [rzGet_of_le (by simpa [rzStep] using hi), rzGet_of_le (by omega), ite_eq_right (by omega),
      sub_zero]

lemma zP_rzStep (R : PQ) (a : ZX) (k : ℕ) (hk : R.natDegree ≤ k) :
    zP φ (rzStep R a k) =
      zP φ a - C (φ (rzGet a k)) * X ^ (k - R.natDegree) * rMonic φ R := by
  ext i
  rw [coeff_sub, zP_coeff, zP_coeff, rzGet_rzStep, map_sub, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  congr 1
  by_cases h1 : k - R.natDegree ≤ i
  · rw [ite_eq_left h1, rMonic_coeff]
    by_cases h2 : i ≤ k
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), map_mul, mul_comm]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, mul_zero]
  · rw [ite_eq_right (by omega), ite_eq_right h1, map_zero, mul_zero]

lemma eval_zP_foldl_rzStep (R : PQ) (t : A) (hR : (rMonic φ R).eval t = 0) (ks : List ℕ)
    (hks : ∀ k ∈ ks, R.natDegree ≤ k) (a : ZX) :
    (zP φ (ks.foldl (rzStep R) a)).eval t = (zP φ a).eval t := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')),
      zP_rzStep φ R a k (hks k List.mem_cons_self), eval_sub, eval_mul, hR, mul_zero, sub_zero]

lemma pC_one : pC (1 : ℚ) = 1 := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_one]
  simp [pC]

lemma rzGet_rzStep_self (R : PQ) (hR : R.natDegree ≠ 0) (a : ZX) (k : ℕ) (hk : R.natDegree ≤ k) :
    rzGet (rzStep R a k) k = 0 := by
  rw [rzGet_rzStep, ite_eq_left ⟨Nat.sub_le _ _, le_rfl⟩, show k - (k - R.natDegree) = R.natDegree by omega]
  have hlc : R.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly, Ne, Polynomial.leadingCoeff_eq_zero]
    intro h0
    apply hR
    rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero]
  have hco : R.coeff R.natDegree = R.leadingCoeff := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly, CPolynomial.leadingCoeff_toPoly]
    rfl
  rw [hco, div_self hlc, pC_one, one_mul, sub_self]

lemma rzGet_rzStep_above (R : PQ) (a : ZX) (k i : ℕ) (hi : k < i) :
    rzGet (rzStep R a k) i = rzGet a i := by
  rw [rzGet_rzStep, ite_eq_right (by omega), sub_zero]

/-- The descending fold leaves no coefficient at index `≥ deg R`. -/
lemma rzGet_foldl_rzStep (R : PQ) (hR : R.natDegree ≠ 0) (n : ℕ) (a : ZX)
    (ha : ∀ i, n ≤ i → rzGet a i = 0) (i : ℕ) (hi : R.natDegree ≤ i) :
    rzGet (((List.range n).reverse.filter (R.natDegree ≤ ·)).foldl (rzStep R) a) i = 0 := by
  induction n generalizing a with
  | zero => simpa using ha i (Nat.zero_le _)
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons]
    by_cases hn : R.natDegree ≤ n
    · rw [ite_eq_left (by simpa using hn), List.foldl_cons]
      refine ih _ (fun j hj => ?_)
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact rzGet_rzStep_self R hR a _ hn
      · rw [rzGet_rzStep_above R a n j hlt]; exact ha j hlt
    · rw [ite_eq_right (by simpa using hn)]
      have hnil : (List.range n).reverse.filter (R.natDegree ≤ ·) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        simp only [List.mem_reverse, List.mem_range] at hk
        simp only [decide_eq_true_eq]
        omega
      rw [hnil, List.foldl_nil]
      exact ha i (by omega)

/-- **Reduction keeps the value at a root of `R`.** -/
theorem eval_zP_rzRed (R : PQ) (hR : R.natDegree ≠ 0) (t : A) (hroot : (rMonic φ R).eval t = 0)
    (a : ZX) : (zP φ (rzRed R a)).eval t = (zP φ a).eval t := by
  set ks := (List.range a.length).reverse.filter (R.natDegree ≤ ·) with hks
  have hmem : ∀ k ∈ ks, R.natDegree ≤ k := fun k hk => by
    rw [hks, List.mem_filter] at hk; simpa using hk.2
  rw [← eval_zP_foldl_rzStep φ R t hroot ks hmem a]
  have e : rzRed R a = (List.range R.natDegree).map (rzGet (ks.foldl (rzStep R) a)) := by
    unfold rzRed
    dsimp only
    rw [ite_eq_right hR]
  rw [e]
  congr 1
  apply zP_ext
  intro k
  by_cases hk : k < R.natDegree
  · simp [rzGet, List.getD_eq_getElem?_getD, hk]
  · rw [rzGet_of_le (by simpa using hk),
      rzGet_foldl_rzStep R hR a.length a (fun i hi => rzGet_of_le hi) k (by omega)]

end ZEv

end Risch.GCInt

/-! ## In a realization -/

namespace Risch.GCInt

open Risch.GC

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p ↦ p(x)` as a ring map `ℚ[x] → L`. -/
noncomputable def GReal.vxH (R : GReal inp Ck L) : PQ →+* L :=
  (Polynomial.eval₂RingHom (algebraMap ℚ L) R.x).comp CPolynomial.toPolyRingHom

lemma GReal.vxH_apply (R : GReal inp Ck L) (p : PQ) : R.vxH p = R.vx p := by
  simp [GReal.vxH, GReal.vx]

lemma GReal.vx_pC (R : GReal inp Ck L) (q : ℚ) : R.vx (pC q) = algebraMap ℚ L q := by
  simp [GReal.vx, pC, CPolynomial.C_toPoly]

/-- `vz` is evaluation of `zP` at `α`. -/
lemma GReal.vz_eq (R : GReal inp Ck L) (a : ZX) (α : Ck) :
    R.vz a α = (zP R.vxH a).eval (algebraMap Ck L α) := by
  simp only [GReal.vz, zP, eval_finsetSum, eval_monomial, R.vxH_apply]

/-- A root of `R` (in `Ck`) is a root of `R / lc(R)` read in `L`. -/
lemma GReal.rMonic_root (R : GReal inp Ck L) {P : PQ} {α : Ck} (hα : α ∈ rootsZ Ck P) :
    (rMonic R.vxH P).eval (algebraMap Ck L α) = 0 := by
  classical
  unfold rootsZ at hα
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', IsRoot.def] at hα
  obtain ⟨hne, hroot⟩ := hα
  set p := CPolynomial.toPoly P with hp
  have hdeg : (p.map (algebraMap ℚ Ck)).natDegree < P.natDegree + 1 := by
    rw [natDegree_map, hp, ← CPolynomial.natDegree_toPoly]; omega
  rw [eval_eq_sum_range' hdeg] at hroot
  simp only [rMonic, eval_finsetSum, eval_monomial, R.vxH_apply, R.vx_pC]
  have : ∑ j ∈ Finset.range (P.natDegree + 1),
      algebraMap ℚ L (P.coeff j / P.leadingCoeff) * algebraMap Ck L α ^ j =
      algebraMap Ck L (algebraMap ℚ Ck (P.leadingCoeff)⁻¹ *
        ∑ j ∈ Finset.range (P.natDegree + 1), (p.map (algebraMap ℚ Ck)).coeff j * α ^ j) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, hp, ← CPolynomial.coeff_toPoly, map_mul, map_mul, map_pow, map_inv₀,
      IsScalarTower.algebraMap_apply ℚ Ck L, div_eq_mul_inv, map_mul, map_mul, map_inv₀]
    ring
  rw [this, hroot, mul_zero, map_zero]

end Risch.GCInt
