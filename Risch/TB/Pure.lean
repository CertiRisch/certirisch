import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Risch.Lint.DroppedHyp

/-!
# ADR 0055 stage 2b-ii: L2, purity over one level of rational functions

The one-level facts behind L5's purity (b5 spike §4.2, step 4: an `M`-th power of a radical
product forces integral exponents on pure radicals):

* `const_of_pow_eq_C`: in `RatFunc F`, an element with a constant `M`-th power is a constant;
* `pow_eq_C_mul_X_zpow`: if `y^M = C a · Xᵇ` (`a ≠ 0`) then `M ∣ b` and `y = C a' · X^{b/M}`;
* `base_pure`: over an algebraically closed field, if `y^M = C c · Π Pᵢ^{eᵢ}` with the `Pᵢ` pairwise
  coprime, separable and nonconstant, then `M ∣ eᵢ` for every `i`.
-/

namespace Risch.TB.Pure

open Polynomial

section OneLevel

variable {F : Type*} [Field F]

theorem intDegree_pow {y : RatFunc F} (hy : y ≠ 0) : ∀ M : ℕ, (y ^ M).intDegree = M * y.intDegree
  | 0 => by simp
  | M + 1 => by
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy) hy, intDegree_pow hy M]; push_cast; ring

theorem intDegree_zpow {y : RatFunc F} (hy : y ≠ 0) (z : ℤ) : (y ^ z).intDegree = z * y.intDegree := by
  rcases Int.eq_nat_or_neg z with ⟨M, rfl | rfl⟩
  · rw [zpow_natCast, intDegree_pow hy]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, intDegree_pow hy]; ring

/-- An element of `RatFunc F` with a constant `M`-th power (`M ≥ 1`) is a constant. -/
theorem const_of_pow_eq_C {y : RatFunc F} {M : ℕ} (hM : M ≠ 0) {a : F} (h : y ^ M = RatFunc.C a) :
    ∃ a', y = RatFunc.C a' := by
  set p := y.num
  set q := y.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero y
  have hy : y = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    (RatFunc.num_div_denom y).symm
  have hqa : algebraMap F[X] (RatFunc F) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hq0
  -- `pᴹ = C a · qᴹ` as polynomials
  have hpoly : p ^ M = C a * q ^ M := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_C, ← h, hy, div_pow]
    field_simp
  have hcop : IsCoprime (q ^ M) (p ^ M) := (RatFunc.isCoprime_num_denom y).symm.pow
  have hdvd : q ^ M ∣ p ^ M := ⟨C a, by rw [hpoly, mul_comm]⟩
  have hu : IsUnit (q ^ M) := hcop.isUnit_of_dvd' (dvd_refl _) hdvd
  have hq1 : q = 1 := by
    have := (isUnit_pow_iff hM).mp hu
    exact Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom y)
      (Polynomial.natDegree_eq_zero_of_isUnit this)
  rw [hq1, one_pow, mul_one] at hpoly
  have hdeg : p.natDegree = 0 := by
    have := congrArg natDegree hpoly
    rw [natDegree_pow, natDegree_C] at this
    exact (mul_eq_zero.mp this).resolve_left hM
  refine ⟨p.coeff 0, ?_⟩
  rw [hy, hq1, map_one, div_one, Polynomial.eq_C_of_natDegree_eq_zero hdeg, RatFunc.algebraMap_C, coeff_C_zero]

/-- If `y^M = C a · Xᵇ` with `a ≠ 0`, then `M ∣ b` and `y = C a' · X^{b/M}`. -/
theorem pow_eq_C_mul_X_zpow {y : RatFunc F} {M : ℕ} (hM : M ≠ 0) {a : F} (ha : a ≠ 0) {b : ℤ}
    (h : y ^ M = RatFunc.C a * RatFunc.X ^ b) :
    ∃ k : ℤ, b = M * k ∧ ∃ a', y = RatFunc.C a' * RatFunc.X ^ k := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hCa : RatFunc.C a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hM] at h
    exact mul_ne_zero hCa (zpow_ne_zero _ hX) h.symm
  have hd := congrArg RatFunc.intDegree h
  rw [intDegree_pow hy, RatFunc.intDegree_mul hCa (zpow_ne_zero _ hX), RatFunc.intDegree_C,
    intDegree_zpow hX, RatFunc.intDegree_X, mul_one, zero_add] at hd
  refine ⟨y.intDegree, hd.symm, ?_⟩
  have hz : (y * RatFunc.X ^ (-y.intDegree)) ^ M = RatFunc.C a := by
    rw [mul_pow, h, ← zpow_natCast, ← zpow_mul, ← hd]
    rw [mul_assoc, ← zpow_add₀ hX]
    have : (M : ℤ) * y.intDegree + -y.intDegree * M = 0 := by ring
    rw [show -y.intDegree * (M : ℤ) = - (M * y.intDegree) by ring, add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨a', ha'⟩ := const_of_pow_eq_C hM hz
  refine ⟨a', ?_⟩
  rw [← ha', mul_assoc, ← zpow_add₀ hX, neg_add_cancel, zpow_zero, mul_one]

end OneLevel

section Base

variable {F : Type*} [Field F]

theorem rootMultiplicity_prod_pow {m : ℕ} (P : Fin m → F[X]) (hP : ∀ i, P i ≠ 0) (n : Fin m → ℕ)
    (α : F) : ∀ s : Finset (Fin m),
      (∏ i ∈ s, P i ^ n i) ≠ 0 ∧
        rootMultiplicity α (∏ i ∈ s, P i ^ n i) = ∑ i ∈ s, n i * rootMultiplicity α (P i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h0, h1⟩ := ih
    have hpow : ∀ k : ℕ, P a ^ k ≠ 0 ∧ rootMultiplicity α (P a ^ k) = k * rootMultiplicity α (P a) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        refine ⟨pow_ne_zero _ (hP a), ?_⟩
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero ihk.1 (hP a)), ihk.2]; ring
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨mul_ne_zero (hpow _).1 h0, ?_⟩
    rw [rootMultiplicity_mul (mul_ne_zero (hpow _).1 h0), (hpow _).2, h1]

/-- **Purity at the base** (over an algebraically closed field): if `y^M = C c · Π Pᵢ^{eᵢ}` with the
`Pᵢ` pairwise coprime, separable and nonconstant, and `c ≠ 0`, then `M ∣ eᵢ` for every `i`. -/
theorem base_pure [IsAlgClosed F] {m : ℕ} (P : Fin m → F[X]) (hcop : Pairwise fun i j => IsCoprime (P i) (P j))
    (hsep : ∀ i, (P i).Separable) (hdeg : ∀ i, (P i).natDegree ≠ 0) (e : Fin m → ℤ) {M : ℕ}
    (hM : M ≠ 0) {c : F} (hc : c ≠ 0) {y : RatFunc F}
    (h : y ^ M = RatFunc.C c * ∏ i, algebraMap F[X] (RatFunc F) (P i) ^ e i) :
    ∀ i, (M : ℤ) ∣ e i := by
  intro i₀
  have hP0 : ∀ i, P i ≠ 0 := fun i h0 => hdeg i (by rw [h0, natDegree_zero])
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  set A := ∏ i, P i ^ (e i).toNat
  set B := ∏ i, P i ^ (-e i).toNat
  have hA := rootMultiplicity_prod_pow P hP0 (fun i => (e i).toNat)
  have hB := rootMultiplicity_prod_pow P hP0 (fun i => (-e i).toNat)
  have hA0 : A ≠ 0 := (hA 0 Finset.univ).1
  have hB0 : B ≠ 0 := (hB 0 Finset.univ).1
  have hprod : ∏ i, algebraMap F[X] (RatFunc F) (P i) ^ e i =
      algebraMap F[X] (RatFunc F) A / algebraMap F[X] (RatFunc F) B := by
    rw [eq_div_iff ((map_ne_zero_iff _ hinj).mpr hB0), map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hPi : algebraMap F[X] (RatFunc F) (P i) ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hP0 i)
    rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hPi]
    congr 1
    have := Int.toNat_sub_toNat_neg (e i)
    omega
  -- clear denominators: `pᴹ · B = C c · A · qᴹ`
  set p := y.num
  set q := y.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero y
  have hy : y = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    (RatFunc.num_div_denom y).symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hM, hprod] at h
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (div_ne_zero ((map_ne_zero_iff _ hinj).mpr hA0)
      ((map_ne_zero_iff _ hinj).mpr hB0)) h.symm
  have hp0 : p ≠ 0 := fun h0 => hy0 (by rw [hy, h0, map_zero, zero_div])
  have hpoly : p ^ M * B = C c * A * q ^ M := by
    apply hinj
    have hqa : algebraMap F[X] (RatFunc F) q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq0
    have hBa : algebraMap F[X] (RatFunc F) B ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB0
    rw [hprod, hy, div_pow] at h
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C]
    field_simp at h
    linear_combination h
  -- a root of `P i₀`, simple, and a root of no other piece
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (P i₀) (by
    rw [degree_eq_natDegree (hP0 i₀)]; exact_mod_cast hdeg i₀)
  have hμ : ∀ i, rootMultiplicity α (P i) = if i = i₀ then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      exact le_antisymm (rootMultiplicity_le_one_of_separable (hsep i) α)
        ((rootMultiplicity_pos (hP0 i)).mpr hα)
    · apply rootMultiplicity_eq_zero
      intro hr
      obtain ⟨u, v, huv⟩ := hcop hi
      have := congrArg (eval α) huv
      rw [eval_add, eval_mul, eval_mul, hr.eq_zero, hα.eq_zero, mul_zero, mul_zero, add_zero,
        eval_one] at this
      exact zero_ne_one this
  have hsum : ∀ n : Fin m → ℕ, ∑ i, n i * rootMultiplicity α (P i) = n i₀ := by
    intro n
    simp only [hμ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm := congrArg (rootMultiplicity α) hpoly
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp0) hB0),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hA0) (pow_ne_zero _ hq0)),
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hA0), rootMultiplicity_C,
    (hA α Finset.univ).2, (hB α Finset.univ).2, hsum, hsum] at hm
  have hpow : ∀ (r : F[X]), r ≠ 0 → ∀ k : ℕ, rootMultiplicity α (r ^ k) = k * rootMultiplicity α r := by
    intro r hr k
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hr) hr), ihk]; ring
  rw [hpow p hp0, hpow q hq0] at hm
  refine ⟨(rootMultiplicity α p : ℤ) - rootMultiplicity α q, ?_⟩
  have h1 := Int.toNat_sub_toNat_neg (e i₀)
  have hm' : (M : ℤ) * rootMultiplicity α p + ((-e i₀).toNat : ℤ) =
      ((e i₀).toNat : ℤ) + M * rootMultiplicity α q := by rw [zero_add] at hm; exact_mod_cast hm
  rw [mul_sub]
  linarith

end Base

section Nested

variable {F : Type*} [Field F] {m : ℕ} (P : Fin m → F[X])

/-- **Purity of a field over the base**: an `M`-th power of `C c · Π Pᵢ^{bᵢ} · Π gⱼ^{aⱼ}` (the base
pieces through `ι`, the generators `g`) forces every exponent to be a multiple of `M`. -/
def PureAt (K : Type*) [Field K] (ι : RatFunc F →+* K) {n : ℕ} (g : Fin n → K) : Prop :=
  ∀ (M : ℕ), M ≠ 0 → ∀ (c : F), c ≠ 0 → ∀ (b : Fin m → ℤ) (a : Fin n → ℤ) (Y : K),
    Y ^ M = ι (RatFunc.C c * ∏ i, algebraMap F[X] (RatFunc F) (P i) ^ b i) * ∏ j, g j ^ a j →
    (∀ i, (M : ℤ) ∣ b i) ∧ ∀ j, (M : ℤ) ∣ a j

variable {P}

/-- The base: `RatFunc F` itself, no generators. -/
theorem pureAt_base [IsAlgClosed F] (hcop : Pairwise fun i j => IsCoprime (P i) (P j))
    (hsep : ∀ i, (P i).Separable) (hdeg : ∀ i, (P i).natDegree ≠ 0) :
    PureAt P (RatFunc F) (RingHom.id _) (Fin.elim0 : Fin 0 → RatFunc F) := by
  intro M hM c hc b a Y h
  refine ⟨base_pure P hcop hsep hdeg b hM hc (y := Y) ?_, fun j => Fin.elim0 j⟩
  simpa using h

/-- **One more level**: purity passes to `RatFunc K` with the new variable as a generator. -/
theorem pureAt_step {K : Type*} [Field K] {ι : RatFunc F →+* K} {n : ℕ} {g : Fin n → K}
    (hP0 : ∀ i, P i ≠ 0) (hg : ∀ j, g j ≠ 0) (h : PureAt P K ι g) :
    PureAt P (RatFunc K) ((RatFunc.C : K →+* RatFunc K).comp ι)
      (Fin.snoc (fun j => RatFunc.C (g j)) RatFunc.X) := by
  intro M hM c hc b a Y hY
  set W : K := ι (RatFunc.C c * ∏ i, algebraMap F[X] (RatFunc F) (P i) ^ b i) *
    ∏ j : Fin n, g j ^ a j.castSucc with hW
  have hsplit : ∏ j : Fin (n + 1), (Fin.snoc (fun j => RatFunc.C (g j)) RatFunc.X : Fin (n + 1) → RatFunc K) j ^ a j =
      RatFunc.C (∏ j : Fin n, g j ^ a j.castSucc) * RatFunc.X ^ a (Fin.last n) := by
    rw [Fin.prod_univ_castSucc, map_prod]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zpow₀]
  have hY' : Y ^ M = RatFunc.C W * RatFunc.X ^ a (Fin.last n) := by
    rw [hY, hsplit, hW]
    simp only [RingHom.comp_apply, map_mul]
    ring
  have hW0 : W ≠ 0 := by
    rw [hW]
    refine mul_ne_zero ((_root_.map_ne_zero _).mpr (mul_ne_zero ((_root_.map_ne_zero _).mpr hc)
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ ?_)))
      (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j))
    exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (hP0 i)
  obtain ⟨k, hk, Y', hYk⟩ := pow_eq_C_mul_X_zpow hM hW0 hY'
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hY'M : Y' ^ M = W := by
    apply RatFunc.C_injective (K := K)
    have := hY'
    rw [hYk, mul_pow, ← zpow_natCast (RatFunc.X ^ k), ← zpow_mul, hk, mul_comm (k : ℤ) M] at this
    rw [map_pow]
    exact mul_right_cancel₀ (zpow_ne_zero _ hX) this
  obtain ⟨hb, ha⟩ := h M hM c hc b (fun j => a j.castSucc) Y' hY'M
  exact ⟨hb, fun j => Fin.lastCases ⟨k, hk⟩ (fun i => ha i) j⟩

end Nested

end Risch.TB.Pure
