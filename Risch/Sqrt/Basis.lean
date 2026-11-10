import Risch.Sqrt.Sound

/-!
# ADR 0016 S3: the multiquadratic basis of a realization

`F = ψ(C(x)) ⊆ L`. Every element of `F⟮y₀, …, y_{m−1}⟯` is an `F`-combination of the products
`y_S` (`S` a bitmask below `2ᵐ`): the adjoin of algebraic elements is the algebra they generate,
and `y_S·y_T = ev(R_{S∩T})·y_{S△T}`. With `m = k`, this is all of `L`. The degree lemma (the `y_S`
are linearly independent over `F`) follows by induction on `m` together with the square lemma
(`z² ∈ F` forces `z = c·y_T`), using Q1 for `y_m ∉ F⟮y₀, …, y_{m−1}⟯`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Sqrt

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SqInput} (R : SqRealization inp C L)

/-! ## `x`, `ψ : C(X) → L`, `F` -/

/-- The coordinate `x`. -/
def SqRealization.x : L := R.ev (Lvl.x 0)

lemma SqRealization.x_transcendental : Transcendental C R.x := by
  intro halg
  have hint : IsIntegral C R.x := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C R.x hdeg
  have h := R.x_deriv
  rw [← SqRealization.x, ← hc, R.const] at h
  exact zero_ne_one h

/-- `C(X) → L`, `X ↦ x`. -/
noncomputable def SqRealization.psi : RatFunc C →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval R.x).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => R.x_transcendental ⟨_, hp, h⟩

lemma SqRealization.psi_algebraMap (p : C[X]) :
    R.psi (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval R.x p := by
  rw [SqRealization.psi, ← div_one (algebraMap C[X] (RatFunc C) p), ← map_one (algebraMap C[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

lemma SqRealization.psi_X : R.psi RatFunc.X = R.x := by
  rw [← RatFunc.algebraMap_X, R.psi_algebraMap, aeval_X]

lemma SqRealization.psi_C (c : C) : R.psi (RatFunc.C c) = algebraMap C L c := by
  rw [← RatFunc.algebraMap_C, R.psi_algebraMap, aeval_C]

lemma SqRealization.ev_eq (g : Lvl 0) : R.ev g = R.psi (iota g) := by
  have h : R.ev = R.psi.comp iota := by
    apply ringHom_eq_of_adjoin (F := ℚ) (Lvl.adjoin_gens 0)
    · intro q; simp
    · rintro s ⟨i, rfl⟩
      simp [Lvl.gens, LvlK.gens, iota_x, R.psi_X, SqRealization.x]
  rw [h, RingHom.comp_apply]

/-- `F = ψ(C(x))`. -/
noncomputable def SqRealization.F : Subfield L := R.psi.fieldRange

lemma SqRealization.ev_mem_F (g : Lvl 0) : R.ev g ∈ R.F := by
  rw [R.ev_eq]; exact ⟨_, rfl⟩

lemma SqRealization.algebraMap_mem_F (c : C) : algebraMap C L c ∈ R.F := by
  rw [← R.psi_C]; exact ⟨_, rfl⟩

/-! ## Products of `F`-combinations -/

/-- The product formula: `(Σ f_a y_a)(Σ g_b y_b) = Σ_n (Σ_a f_a g_{a⊕n} ev(R_{a∧(a⊕n)})) y_n`. -/
lemma SqRealization.sum_mul_sum (m : ℕ) (f g : ℕ → L) :
    (∑ a ∈ Finset.range (2 ^ m), f a * R.yS a) * (∑ b ∈ Finset.range (2 ^ m), g b * R.yS b) =
      ∑ n ∈ Finset.range (2 ^ m), (∑ a ∈ Finset.range (2 ^ m),
        f a * g (a ^^^ n) * R.ev (radProd inp.P (a &&& (a ^^^ n)))) * R.yS n := by
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have haN : a < 2 ^ m := Finset.mem_range.mp ha
  refine Finset.sum_nbij' (fun n => a ^^^ n) (fun b => a ^^^ b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hn))
  · intro b hb
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow haN (Finset.mem_range.mp hb))
  · intro n _; simp [← Nat.xor_assoc]
  · intro b _; simp [← Nat.xor_assoc]
  · intro b _
    have h := R.yS_mul a b
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    linear_combination (f a * g b) * h

/-! ## The span description -/

/-- The first `m` roots. -/
def SqRealization.Ys (m : ℕ) : Set L := (fun i => R.y i) '' {i | i < m}

/-- `F`-combinations of `y_n`, `n < 2ᵐ`. -/
def SqRealization.IsComb (m : ℕ) (z : L) : Prop :=
  ∃ f : ℕ → L, (∀ n, f n ∈ R.F) ∧ z = ∑ n ∈ Finset.range (2 ^ m), f n * R.yS n

lemma SqRealization.isComb_add {m : ℕ} {z w : L} (hz : R.IsComb m z) (hw : R.IsComb m w) :
    R.IsComb m (z + w) := by
  obtain ⟨f, hf, rfl⟩ := hz; obtain ⟨g, hg, rfl⟩ := hw
  exact ⟨fun n => f n + g n, fun n => add_mem (hf n) (hg n), by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring⟩

lemma SqRealization.isComb_mul {m : ℕ} {z w : L} (hz : R.IsComb m z) (hw : R.IsComb m w) :
    R.IsComb m (z * w) := by
  obtain ⟨f, hf, rfl⟩ := hz; obtain ⟨g, hg, rfl⟩ := hw
  refine ⟨fun n => ∑ a ∈ Finset.range (2 ^ m),
    f a * g (a ^^^ n) * R.ev (radProd inp.P (a &&& (a ^^^ n))), fun n => ?_, R.sum_mul_sum m f g⟩
  exact sum_mem fun a _ => mul_mem (mul_mem (hf a) (hg _)) (R.ev_mem_F _)

lemma SqRealization.isComb_of_mem_F {m : ℕ} {c : L} (hc : c ∈ R.F) : R.IsComb m c := by
  refine ⟨fun n => if n = 0 then c else 0, fun n => by by_cases h : n = 0 <;> simp [h, hc], ?_⟩
  rw [Finset.sum_eq_single 0]
  · simp [R.yS_zero]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos m)) h

lemma SqRealization.isComb_y {m i : ℕ} (hi : i < m) (hk : i < inp.P.length) :
    R.IsComb m (R.y i) := by
  refine ⟨fun n => if n = 2 ^ i then 1 else 0, fun n => by
    by_cases h : n = 2 ^ i <;> simp [h, one_mem, zero_mem], ?_⟩
  rw [Finset.sum_eq_single (2 ^ i)]
  · simp [R.yS_two_pow hk]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.pow_lt_pow_right (by norm_num) hi)) h

lemma SqRealization.y_algebraic {i : ℕ} (hi : i < inp.P.length) : IsAlgebraic R.F (R.y i) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨R.ev (inp.P.getD i 1), R.ev_mem_F _⟩, ?_, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
  · simp [Polynomial.aeval_def, R.rad i hi]
    exact sub_self _

/-- **The span description.** Every element of `F⟮y₀, …, y_{m−1}⟯` is an `F`-combination of the
`y_n`, `n < 2ᵐ`. -/
lemma SqRealization.isComb_of_mem_adjoin {m : ℕ} (hm : m ≤ inp.P.length) {z : L}
    (hz : z ∈ IntermediateField.adjoin R.F (R.Ys m)) : R.IsComb m z := by
  have h := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := R.F) (S := R.Ys m)
    (fun w hw => by
      obtain ⟨i, hi, rfl⟩ := hw
      exact R.y_algebraic (lt_of_lt_of_le hi hm))
  have hz' : z ∈ Algebra.adjoin R.F (R.Ys m) := by
    rw [← h]; exact hz
  clear hz h
  induction hz' using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    exact R.isComb_y hi (lt_of_lt_of_le hi hm)
  | algebraMap c => exact R.isComb_of_mem_F c.2
  | add a b _ _ ha hb => exact R.isComb_add ha hb
  | mul a b _ _ ha hb => exact R.isComb_mul ha hb

/-- **Every element of `L`** is an `F`-combination of the `y_n`, `n < 2ᵏ`. -/
lemma SqRealization.isComb_all (z : L) : R.IsComb inp.P.length z := by
  let A := IntermediateField.adjoin R.F (R.Ys inp.P.length)
  have hgen := congrArg IntermediateField.toSubfield R.gen
  rw [IntermediateField.adjoin_toSubfield] at hgen
  have hle : Subfield.closure (Set.range (algebraMap C L) ∪
      (Set.range R.ev ∪ (fun i => R.y i) '' {i | i < inp.P.length})) ≤ A.toSubfield := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨g, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact A.algebraMap_mem ⟨_, R.algebraMap_mem_F c⟩
    · exact A.algebraMap_mem ⟨_, R.ev_mem_F g⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
  rw [hgen] at hle
  exact R.isComb_of_mem_adjoin le_rfl (hle (Subfield.mem_top z))

/-! ## The degree lemma and the square lemma -/

lemma bits_of_lt {m n : ℕ} (hn : n < 2 ^ m) : n &&& 2 ^ m = 0 ∧ n ^^^ 2 ^ m = 2 ^ m + n := by
  have hb : ∀ j, (2 ^ m + n).testBit j = (n.testBit j || decide (j = m)) := by
    intro j
    rcases lt_trichotomy j m with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj]; simp [Nat.ne_of_lt hj]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]; simp
    · have h1 : 2 ^ m + n < 2 ^ j := by
        calc 2 ^ m + n < 2 ^ m + 2 ^ m := by omega
          _ = 2 ^ (m + 1) := by ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      rw [Nat.testBit_lt_two_pow h1,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hj.le))]
      simp [Nat.ne_of_gt hj]
  constructor
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h : m = j
    · subst h; rw [Nat.testBit_lt_two_pow hn]; simp
    · simp [h]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow, hb]
    by_cases h : m = j
    · subst h; rw [Nat.testBit_lt_two_pow hn]; simp
    · simp [h, Ne.symm h]

lemma SqRealization.yS_two_pow_add {m n : ℕ} (hm : m < inp.P.length) (hn : n < 2 ^ m) :
    R.yS (2 ^ m + n) = R.yS n * R.y m := by
  have h := R.yS_mul n (2 ^ m)
  obtain ⟨h1, h2⟩ := bits_of_lt hn
  rw [h1, h2, R.yS_two_pow hm] at h
  rw [h]; simp [radProd]

/-- `F⟮y₀, …, y_{m−1}⟯`. -/
noncomputable def SqRealization.V (m : ℕ) : IntermediateField R.F L :=
  IntermediateField.adjoin R.F (R.Ys m)

lemma SqRealization.yS_mem_V {m n : ℕ} (hn : n < 2 ^ m) :
    R.yS n ∈ R.V m := by
  unfold SqRealization.yS
  apply list_prod_mem
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  split_ifs with hb
  · have him : i < m := by
      by_contra hge
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hge)))] at hb
      cases hb
    exact IntermediateField.subset_adjoin _ _ ⟨i, him, rfl⟩
  · exact one_mem _

lemma SqRealization.mem_V_of_isComb {m : ℕ} {z : L} (hz : R.IsComb m z) :
    z ∈ R.V m := by
  obtain ⟨f, hf, rfl⟩ := hz
  refine sum_mem fun n hn => mul_mem ?_ (R.yS_mem_V (Finset.mem_range.mp hn))
  exact (R.V m).algebraMap_mem ⟨f n, hf n⟩

/-- The split at the root `y_m`. -/
lemma SqRealization.sum_split {m : ℕ} (hm : m < inp.P.length) (f : ℕ → L) :
    ∑ n ∈ Finset.range (2 ^ (m + 1)), f n * R.yS n =
      ∑ n ∈ Finset.range (2 ^ m), f n * R.yS n +
        (∑ n ∈ Finset.range (2 ^ m), f (2 ^ m + n) * R.yS n) * R.y m := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [R.yS_two_pow_add hm (Finset.mem_range.mp hn)]
  ring

/-- Q1's conclusion over `C` (with `a = 1`): no non-empty subset product is a square in `C(x)`. -/
def NoSq (C : Type u) [Field C] [CharZero C] (P : List (Lvl 0)) : Prop :=
  ∀ n, n ≠ 0 → n < 2 ^ P.length → ∀ f : RatFunc C, f ^ 2 ≠ iota (radProd P n)

lemma noSq_of_checkIndep {P : List (Lvl 0)} {ci : IndepCert} (hi : checkIndep P ci = true) :
    NoSq C P := fun n hn0 hn f h =>
  checkIndep_sound_univ hi hn0 hn C (a := 1) one_ne_zero f (by rw [h, map_one, one_mul])

/-- **The degree lemma and the square lemma**, by induction on `m ≤ k`. -/
theorem SqRealization.indep_and_square (hq : NoSq C inp.P) :
    ∀ m ≤ inp.P.length,
      (∀ f : ℕ → L, (∀ n, f n ∈ R.F) → ∑ n ∈ Finset.range (2 ^ m), f n * R.yS n = 0 →
        ∀ n < 2 ^ m, f n = 0) ∧
      (∀ z ∈ R.V m, z ^ 2 ∈ R.F → ∃ c ∈ R.F, ∃ T < 2 ^ m, z = c * R.yS T) := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun f _ h n hn => ?_, fun z hz _ => ?_⟩
    · simp only [pow_zero, Finset.range_one, Finset.sum_singleton, R.yS_zero, mul_one] at h
      rw [show n = 0 by simpa using hn]; exact h
    · have : z ∈ (⊥ : IntermediateField R.F L) := by
        rw [← IntermediateField.adjoin_empty]
        simpa [SqRealization.V, SqRealization.Ys] using hz
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp this
      exact ⟨c, c.2, 0, by norm_num, by rw [R.yS_zero, mul_one]; rfl⟩
  | succ m ih =>
    intro hm
    have hmk : m < inp.P.length := hm
    obtain ⟨ihI, ihS⟩ := ih (le_of_lt hmk)
    -- y_m ∉ V m (Q1)
    have hnot : R.y m ∉ R.V m := by
      intro hy
      have hsq : R.y m ^ 2 ∈ R.F := by rw [R.rad m hmk]; exact R.ev_mem_F _
      obtain ⟨c, hc, T, hT, hcT⟩ := ihS _ hy hsq
      obtain ⟨g, rfl⟩ := hc
      have hnT : 2 ^ m + T < 2 ^ inp.P.length := by
        calc 2 ^ m + T < 2 ^ m + 2 ^ m := by omega
          _ = 2 ^ (m + 1) := by ring
          _ ≤ 2 ^ inp.P.length := Nat.pow_le_pow_right (by norm_num) hmk
      have key : R.ev (radProd inp.P (2 ^ m + T)) = (R.psi g * R.ev (radProd inp.P T)) ^ 2 := by
        rw [← R.yS_sq, R.yS_two_pow_add hmk hT, hcT, ← R.yS_sq T]; ring
      apply hq _ (by omega) hnT (g * iota (radProd inp.P T))
      apply R.psi.injective
      simp only [map_pow, map_mul, ← R.ev_eq]
      exact key.symm
    -- independence at m + 1
    have hI : ∀ f : ℕ → L, (∀ n, f n ∈ R.F) →
        ∑ n ∈ Finset.range (2 ^ (m + 1)), f n * R.yS n = 0 → ∀ n < 2 ^ (m + 1), f n = 0 := by
      intro f hf h n hn
      rw [R.sum_split hmk] at h
      set A := ∑ n ∈ Finset.range (2 ^ m), f n * R.yS n
      set B := ∑ n ∈ Finset.range (2 ^ m), f (2 ^ m + n) * R.yS n
      have hA : A ∈ R.V m := R.mem_V_of_isComb ⟨f, hf, rfl⟩
      have hB : B ∈ R.V m := R.mem_V_of_isComb ⟨fun n => f (2 ^ m + n), fun n => hf _, rfl⟩
      have hB0 : B = 0 := by
        by_contra hB0
        apply hnot
        have : R.y m = -A / B := by field_simp; linear_combination h
        rw [this]
        exact div_mem (neg_mem hA) hB
      have hA0 : A = 0 := by rw [hB0, zero_mul, add_zero] at h; exact h
      by_cases hlt : n < 2 ^ m
      · exact ihI f hf hA0 n hlt
      · obtain ⟨j, rfl⟩ : ∃ j, n = 2 ^ m + j := ⟨n - 2 ^ m, by omega⟩
        exact ihI (fun n => f (2 ^ m + n)) (fun n => hf _) hB0 j (by rw [pow_succ] at hn; omega)
    refine ⟨hI, fun z hz hz2 => ?_⟩
    -- the square lemma at m + 1
    obtain ⟨f, hf, rfl⟩ := R.isComb_of_mem_adjoin hm hz
    rw [R.sum_split hmk] at hz2 ⊢
    set A := ∑ n ∈ Finset.range (2 ^ m), f n * R.yS n
    set B := ∑ n ∈ Finset.range (2 ^ m), f (2 ^ m + n) * R.yS n
    have hA : A ∈ R.V m := R.mem_V_of_isComb ⟨f, hf, rfl⟩
    have hB : B ∈ R.V m := R.mem_V_of_isComb ⟨fun n => f (2 ^ m + n), fun n => hf _, rfl⟩
    have hP : R.y m ^ 2 = R.ev (inp.P.getD m 1) := R.rad m hmk
    have hPF : R.ev (inp.P.getD m 1) ∈ R.F := R.ev_mem_F _
    have hAB : A * B = 0 := by
      by_contra hAB
      apply hnot
      have h2 : (2 : L) * (A * B) ≠ 0 := mul_ne_zero two_ne_zero hAB
      have : R.y m = ((A + B * R.y m) ^ 2 - A ^ 2 - B ^ 2 * R.ev (inp.P.getD m 1)) /
          (2 * (A * B)) := by
        rw [eq_div_iff h2]; linear_combination (-B ^ 2) * hP
      rw [this]
      refine div_mem (sub_mem (sub_mem ((R.V m).algebraMap_mem ⟨_, hz2⟩) (pow_mem hA 2))
        (mul_mem (pow_mem hB 2) ((R.V m).algebraMap_mem ⟨_, hPF⟩))) (mul_mem ?_ (mul_mem hA hB))
      exact ofNat_mem (R.V m) 2
    rcases mul_eq_zero.mp hAB with hA0 | hB0
    · -- z = B·y_m: B² ∈ F
      have hPm : R.ev (inp.P.getD m 1) ≠ 0 := by
        rw [← hP]; intro h0
        have hy0 : R.y m = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
        exact hnot (hy0 ▸ zero_mem _)
      have hB2 : B ^ 2 ∈ R.F := by
        have : B ^ 2 = (A + B * R.y m) ^ 2 / R.ev (inp.P.getD m 1) := by
          rw [hA0, zero_add, mul_pow, hP]; field_simp
        rw [this]; exact div_mem hz2 hPF
      obtain ⟨c, hc, T, hT, hcT⟩ := ihS B hB hB2
      refine ⟨c, hc, 2 ^ m + T, by rw [pow_succ]; omega, ?_⟩
      rw [hA0, zero_add, hcT, R.yS_two_pow_add hmk hT]; ring
    · obtain ⟨c, hc, T, hT, hcT⟩ := ihS A hA (by rw [hB0, zero_mul, add_zero] at hz2; exact hz2)
      exact ⟨c, hc, T, by rw [pow_succ]; omega, by rw [hB0, zero_mul, add_zero, hcT]⟩

end Risch.Sqrt
