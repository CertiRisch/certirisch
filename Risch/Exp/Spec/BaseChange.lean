import Risch.Exp.Spec.OracleNo
import Risch.Tower.Realization
import Risch.Tower.Invariance
import Risch.Tower.Uniqueness

/-!
# P11a item (3): RDE solvability under the constants' base change (U3), and the exp step's
regularity in the model (I-3)

* `rde_baseChange` (signed off, P11 draft): a solution of `Dy + f·y = g` in the model `MO C n`
  descends to `Lvl n`. A model solution is a finite sum `Σ algC cⱼ · emb aⱼ` (`inR_of_sol`: a
  minimal-length denominator is a constant), then a ℚ-linear functional `λ : C → ℚ` with
  `λ 1 = 1` maps it to a solution in `Lvl n` (`sum_functional_eq_zero`, linear disjointness from
  regularity).
* `not_isLogDerivRadical_emb` (signed off, I-3): `θᴺ/v` would be a constant of `MO C (n+1)`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

universe u

section Rep

variable (C : Type u) [Field C] [CharZero C] (n : ℕ)

/-- `z = ∑ⱼ cⱼ·emb aⱼ` with `m` terms (an element of the image of `Lvl n ⊗ C`). -/
def Rep (m : ℕ) (z : MO C n) : Prop :=
  ∃ (a : Fin m → Lvl n) (c : Fin m → C), z = ∑ j, algC C n (c j) * emb C n (a j)

def InR (z : MO C n) : Prop := ∃ m, Rep C n m z

variable {C n}

theorem rep_zero : Rep C n 0 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩

theorem rep_add {m k : ℕ} {z w : MO C n} (hz : Rep C n m z) (hw : Rep C n k w) :
    Rep C n (m + k) (z + w) := by
  obtain ⟨a, c, rfl⟩ := hz
  obtain ⟨a', c', rfl⟩ := hw
  refine ⟨Fin.append a a', Fin.append c c', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem rep_smul {m : ℕ} {z : MO C n} (u : Lvl n) (γ : C) (hz : Rep C n m z) :
    Rep C n m (algC C n γ * emb C n u * z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨fun j => u * a j, fun j => γ * c j, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul]; ring

theorem rep_neg {m : ℕ} {z : MO C n} (hz : Rep C n m z) : Rep C n m (-z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨a, fun j => -c j, ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_neg]; ring

theorem rep_MD (T : Tower n) {m : ℕ} {z : MO C n} (hz : Rep C n m z) :
    Rep C n m (MD C T z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨fun j => T.D (a j), c, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, MD_algC, smul_zero, add_zero, smul_eq_mul, emb_D]

theorem inR_add {z w : MO C n} (hz : InR C n z) (hw : InR C n w) : InR C n (z + w) := by
  obtain ⟨m, hm⟩ := hz; obtain ⟨k, hk⟩ := hw; exact ⟨_, rep_add hm hk⟩

theorem inR_smul {z : MO C n} (u : Lvl n) (γ : C) (hz : InR C n z) :
    InR C n (algC C n γ * emb C n u * z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, rep_smul u γ hm⟩

theorem inR_neg {z : MO C n} (hz : InR C n z) : InR C n (-z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, rep_neg hm⟩

theorem inR_MD (T : Tower n) {z : MO C n} (hz : InR C n z) : InR C n (MD C T z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, rep_MD T hm⟩

theorem inR_one : InR C n 1 :=
  ⟨1, fun _ => 1, fun _ => 1, by simp⟩

theorem inR_emb_mul {z : MO C n} (u : Lvl n) (hz : InR C n z) : InR C n (emb C n u * z) := by
  have := inR_smul u 1 hz
  rwa [map_one, one_mul] at this

theorem inR_algC_mul {z : MO C n} (γ : C) (hz : InR C n z) : InR C n (algC C n γ * z) := by
  have := inR_smul 1 γ hz
  rwa [map_one, mul_one] at this

theorem inR_mul {z w : MO C n} (hz : InR C n z) (hw : InR C n w) : InR C n (z * w) := by
  obtain ⟨m, a, c, rfl⟩ := hz
  rw [Finset.sum_mul]
  refine Finset.sum_induction _ (InR C n) (fun _ _ => inR_add) ⟨0, rep_zero⟩ fun j _ => ?_
  exact inR_smul _ _ hw

theorem inR_of_mem_adjoin {z : MO C n} (hz : z ∈ Algebra.adjoin C (Set.range (emb C n))) :
    InR C n z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have := inR_emb_mul a (inR_one (C := C) (n := n))
    rwa [mul_one] at this
  | algebraMap r =>
    have := inR_algC_mul r (inR_one (C := C) (n := n))
    rwa [mul_one] at this
  | add x y _ _ hx hy => exact inR_add hx hy
  | mul x y _ _ hx hy => exact inR_mul hx hy

end Rep

/-- **Denominators.** A solution in the model of `Dy + f·y = g` (`f, g` from the level) lies in
the image of `Lvl n ⊗ C`: the denominator ideal is a nonzero differential ideal, and a nonzero
element of minimal length in it is, after normalization, a nonzero constant. -/
theorem inR_of_sol {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [CharZero C] (f g : Lvl n) {y : MO C n}
    (hy : MD C T y + emb C n f * y = emb C n g) : InR C n y := by
  classical
  have hy' : y ∈ IntermediateField.adjoin C (Set.range (emb C n)) := by rw [emb_gen]; trivial
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp hy'
  by_cases hs0 : s = 0
  · rw [hrs, hs0, div_zero]; exact ⟨0, rep_zero⟩
  have hex : ∃ m, ∃ z : MO C n, z ≠ 0 ∧ Rep C n m z ∧ InR C n (z * y) := by
    obtain ⟨m, hm⟩ := inR_of_mem_adjoin hs
    refine ⟨m, s, hs0, hm, ?_⟩
    rw [hrs, mul_div_cancel₀ _ hs0]
    exact inR_of_mem_adjoin hr
  obtain ⟨z, hz0, hzr, hzy⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  revert hz0 hzr hzy hmin
  generalize Nat.find hex = m
  intro hz0 hzr hzy hmin
  obtain ⟨a, c, hz⟩ := hzr
  cases m with
  | zero => exact absurd (by rw [hz]; simp) hz0
  | succ k =>
    rw [Fin.sum_univ_succ] at hz
    have h0 : algC C n (c 0) * emb C n (a 0) ≠ 0 := by
      intro h
      refine hmin k (Nat.lt_succ_self k) ⟨z, hz0, ⟨fun j => a j.succ, fun j => c j.succ, ?_⟩, hzy⟩
      rw [hz, h, zero_add]
    have hc0 : c 0 ≠ 0 := fun h => h0 (by rw [h, map_zero, zero_mul])
    have ha0 : a 0 ≠ 0 := fun h => h0 (by rw [h, map_zero, mul_zero])
    obtain ⟨w, hw⟩ : ∃ w, w = algC C n (c 0)⁻¹ * emb C n (a 0)⁻¹ * z := ⟨_, rfl⟩
    have hwy : InR C n (w * y) := by rw [hw, mul_assoc]; exact inR_smul _ _ hzy
    have hwR : InR C n w := by
      rw [hw]
      refine inR_smul _ _ ⟨k + 1, a, c, ?_⟩
      rw [Fin.sum_univ_succ]; exact hz
    have hMDy : MD C T y = emb C n g - emb C n f * y := eq_sub_of_add_eq hy
    have hMDwy : InR C n (MD C T w * y) := by
      have e : MD C T w * y = MD C T (w * y) + -(emb C n g * w) + emb C n f * (w * y) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hMDy]; ring
      rw [e]
      exact inR_add (inR_add (inR_MD T hwy) (inR_neg (inR_emb_mul _ hwR))) (inR_emb_mul _ hwy)
    have hMDw : MD C T w = 0 := by
      by_contra hne
      refine hmin k (Nat.lt_succ_self k) ⟨MD C T w, hne,
        ⟨fun j => T.D ((a 0)⁻¹ * a j.succ), fun j => (c 0)⁻¹ * c j.succ, ?_⟩, hMDwy⟩
      have ew : w = algC C n ((c 0)⁻¹ * c 0) * emb C n ((a 0)⁻¹ * a 0) +
          ∑ j : Fin k, algC C n ((c 0)⁻¹ * c j.succ) * emb C n ((a 0)⁻¹ * a j.succ) := by
        rw [hw, hz, mul_add, Finset.mul_sum]
        congr 1
        · rw [map_mul, map_mul]; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul]; ring
      rw [ew, inv_mul_cancel₀ hc0, inv_mul_cancel₀ ha0, map_one, map_one, one_mul,
        Derivation.map_add, Derivation.map_one_eq_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, MD_algC, smul_zero, add_zero, smul_eq_mul, emb_D]
    obtain ⟨γ, hγ⟩ := MO_constants C T hreg w hMDw
    have hw0 : w ≠ 0 := by
      rw [hw]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hc0))
        ((_root_.map_ne_zero _).mpr (inv_ne_zero ha0))) hz0
    have hγ0 : algC C n γ ≠ 0 := by rw [← algebraMap_MO, hγ]; exact hw0
    have : y = algC C n γ⁻¹ * (w * y) := by
      rw [← mul_assoc, map_inv₀, ← algebraMap_MO, hγ, inv_mul_cancel₀ hw0, one_mul]
    rw [this]
    exact inR_algC_mul _ hwy

/-- **Linear disjointness** of `Lvl n` and `C` over `ℚ` (regular tower), in the form needed: a
`ℚ`-linear functional `λ : C → ℚ` applied coefficientwise respects relations
`∑ⱼ cⱼ·emb aⱼ = 0`. Through the constant-independence lemma `eq_zero_of_sum_const_mul`. -/
theorem sum_functional_eq_zero {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u)
    [Field C] [CharZero C] (l : C →ₗ[ℚ] ℚ) {m : ℕ} (a : Fin m → Lvl n) (c : Fin m → C)
    (h : ∑ j, algC C n (c j) * emb C n (a j) = 0) :
    ∑ j, ((l (c j) : ℚ) : Lvl n) * a j = 0 := by
  classical
  let B := lvlBasis n
  let S := Finset.univ.biUnion fun j => (B.repr (a j)).support
  have ha : ∀ j, a j = ∑ i ∈ S, (B.repr (a j) i) • B i := fun j => by
    conv_lhs => rw [← B.linearCombination_repr (a j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun j => (B.repr (a j)).support) (Finset.mem_univ j))
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])
  let d : _ → C := fun i => ∑ j, ((B.repr (a j) i : ℚ) : C) * c j
  have e1 : ∀ j, algC C n (c j) * emb C n (a j) =
      ∑ i ∈ S, algC C n (((B.repr (a j) i : ℚ) : C) * c j) * emb C n (B i) := fun j => by
    conv_lhs => rw [ha j]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [emb_qsmul, Algebra.smul_def, algebraMap_MO, map_mul]; ring
  have hsum : ∑ i ∈ S, algC C n (d i) * emb C n (B i) = 0 := by
    rw [← h, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
  have hd : ∀ i ∈ S, d i = 0 := by
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MD C T⟩
    let _ : Algebra (Lvl n) (MO C n) := (emb C n).toAlgebra
    have : DifferentialAlgebra (Lvl n) (MO C n) := ⟨fun a => (emb_D C T a).symm⟩
    have hsum' : ∑ i : S, algC C n (d i) * algebraMap (Lvl n) (MO C n) (lvlBasis n i) = 0 := by
      rw [← hsum, ← Finset.sum_coe_sort S]; rfl
    intro i hi
    have hz := eq_zero_of_sum_const_mul (linearIndependent_constants T hreg S)
      (fun i : S => algC C n (d i)) (fun i => MD_algC C T _) hsum' ⟨i, hi⟩
    exact (algC C n).injective (by rw [hz, map_zero])
  have e2 : ∀ j, ((l (c j) : ℚ) : Lvl n) * a j =
      ∑ i ∈ S, ((l (c j) * B.repr (a j) i : ℚ) : Lvl n) * B i := fun j => by
    conv_lhs => rw [ha j]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def, Rat.cast_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.sum_mul, ← Rat.cast_sum]
  have : ∑ j, l (c j) * B.repr (a j) i = l (d i) := by
    simp only [d, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [this, hd i hi, map_zero, Rat.cast_zero, zero_mul]

/-- A `ℚ`-linear functional on `C` with `λ 1 = 1`. -/
theorem exists_functional_one (C : Type u) [Field C] [CharZero C] :
    ∃ l : C →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ C, φ 1 ≠ 0 := by
    by_contra hne
    push Not at hne
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : C)).mp hne)
  exact ⟨(φ 1)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩

theorem rde_baseChange {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (f g : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩
      ∃ y : MO C n, (y)′ + emb C n f * y = emb C n g) ↔ ∃ y : Lvl n, T.D y + f * y = g := by
  constructor
  · rintro ⟨y, hy⟩
    have hy : MD C T y + emb C n f * y = emb C n g := hy
    obtain ⟨m, a, c, rfl⟩ := inR_of_sol T hreg C f g hy
    obtain ⟨l, hl⟩ := exists_functional_one C
    refine ⟨∑ j, ((l (c j) : ℚ) : Lvl n) * a j, ?_⟩
    have hrel : ∑ j : Fin (m + 1), algC C n ((Fin.cons (-1) c : Fin (m + 1) → C) j) *
        emb C n ((Fin.cons g (fun j => T.D (a j) + f * a j) : Fin (m + 1) → Lvl n) j) = 0 := by
      rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, map_neg, map_one, ← hy, map_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [Fin.cons_succ]
      rw [neg_one_mul, neg_add_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, MD_algC, smul_zero, add_zero, smul_eq_mul, map_add, map_mul,
        emb_D]
      ring
    have h := sum_functional_eq_zero T hreg C l _ _ hrel
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero] at h
    simp only [Fin.cons_succ] at h
    rw [map_neg, hl] at h
    rw [map_sum, Finset.mul_sum]
    have hD : ∀ j, T.D (((l (c j) : ℚ) : Lvl n) * a j) = ((l (c j) : ℚ) : Lvl n) * T.D (a j) :=
      fun j => by
        rw [Derivation.leibniz, derivation_ratCast, smul_zero, add_zero, smul_eq_mul]
    simp only [hD]
    rw [← Finset.sum_add_distrib]
    have e : ∑ j, (((l (c j) : ℚ) : Lvl n) * T.D (a j) + f * (((l (c j) : ℚ) : Lvl n) * a j)) =
        ∑ j, ((l (c j) : ℚ) : Lvl n) * (T.D (a j) + f * a j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    push_cast at h
    linear_combination h
  · rintro ⟨y, hy⟩
    refine ⟨emb C n y, ?_⟩
    show MD C T (emb C n y) + emb C n f * emb C n y = emb C n g
    rw [← emb_D, ← map_mul, ← map_add, hy]

theorem not_isLogDerivRadical_emb {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ IsLogDerivRadical (emb C n (T.D b)) := by
  letI : Differential (MO C n) := ⟨MD C T⟩
  rintro ⟨N, v, hN, hv, h⟩
  obtain ⟨M, w, hM, hw, hMw⟩ : ∃ (M : ℕ) (w : MO C n), 0 < M ∧ w ≠ 0 ∧
      (M : MO C n) * emb C n (T.D b) = MD C T w / w := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · refine ⟨N.natAbs, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = -(N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← Int.cast_natCast, e, Int.cast_neg]
      have h2 := Risch.Exp.OracleSpec.logDeriv_inv' v
      simp only [Differential.logDeriv] at h2 h
      rw [h1, neg_mul, h]; exact h2.symm
    · refine ⟨N.natAbs, v, by omega, hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : MO C n) = (N : MO C n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = N := by omega
        rw [← Int.cast_natCast, e]
      rw [h1]; exact h
  letI : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b))⟩
  let Xm : MO C (n + 1) := (RatFunc.X : RatFunc (MO C n))
  let Cw : MO C (n + 1) := (RatFunc.C w⁻¹ : RatFunc (MO C n))
  have hX : Xm ≠ 0 := RatFunc.X_ne_zero
  have hCw : Cw ≠ 0 := (_root_.map_ne_zero (RatFunc.C (K := MO C n))).mpr (inv_ne_zero hw)
  have hW0 : Differential.logDeriv (Xm ^ M * Cw) = 0 := by
    have hm := Differential.logDeriv_mul (Xm ^ M) Cw (pow_ne_zero M hX) hCw
    have hp := Differential.logDeriv_pow M Xm
    rw [hm, hp]
    have e1 : Differential.logDeriv Xm = (RatFunc.C (emb C n (T.D b)) : RatFunc (MO C n)) := by
      show MD C (T.snoc (.exp b)) Xm / Xm = _
      rw [show MD C (T.snoc (.exp b)) Xm = (RatFunc.C (MD C T (emb C n b)) : RatFunc (MO C n)) *
        (RatFunc.X : RatFunc (MO C n)) from MD_exp_t C T b, ← emb_D]
      exact mul_div_cancel_right₀ (M₀ := MO C (n + 1)) _ hX
    have e2 : Differential.logDeriv Cw = (RatFunc.C (MD C T w⁻¹ / w⁻¹) : RatFunc (MO C n)) := by
      show MD C (T.snoc (.exp b)) Cw / Cw = _
      rw [show MD C (T.snoc (.exp b)) Cw = (RatFunc.C (MD C T w⁻¹) : RatFunc (MO C n))
        from MD_up C T _ _]
      exact (map_div₀ (RatFunc.C (K := MO C n)) _ _).symm
    have e3 : MD C T w⁻¹ / w⁻¹ = -(MD C T w / w) := by
      have := Risch.Exp.OracleSpec.logDeriv_inv' (F := MO C n) w
      simp only [Differential.logDeriv] at this
      exact this
    rw [e1, e2, e3, ← hMw]
    show (M : RatFunc (MO C n)) * _ + _ = 0
    rw [map_neg, map_mul, map_natCast]
    ring
  have hDW : MD C (T.snoc (.exp b)) (Xm ^ M * Cw) = 0 :=
    (Differential.logDeriv_eq_zero _).mp hW0
  obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc (.exp b)) hreg _ hDW
  have hq' : (RatFunc.X ^ M : RatFunc (MO C n)) = RatFunc.C (algC C n γ * w) := by
    have : (RatFunc.X ^ M * RatFunc.C w⁻¹ : RatFunc (MO C n)) * RatFunc.C w =
        RatFunc.C (algC C n γ * w) := by
      rw [map_mul]
      exact congrArg (· * RatFunc.C w) hγ.symm
    rw [← this, mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, mul_one]
  rw [← RatFunc.algebraMap_X, ← map_pow, ← RatFunc.algebraMap_C] at hq'
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ hq')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h4
  omega

end Risch.Exp


