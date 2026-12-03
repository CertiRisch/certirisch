import Risch.Const.ModelK
import Risch.StructureK.CCBridgeK
import Risch.Run.Question

/-!
# ADR 0051 (S2b), stage E2-b: descent to the level over `K₀`

`K₀` copies of P11b's descent (`Risch.Exp.inR_of_sol`, `Risch.Exp.sum_functional_eq_zero`,
`Risch.P11b.homog_descent`, `Risch.P11b.isExpLogDerivElt_emb_iff`), over `TowerK K₀ n` and the model
`MO C n` with `MDK C κ`, `embK C κ`. The `ℚ`-basis of the level becomes a `K₀`-basis (through
`LvlK.cst`), and the `ℚ`-linear functional `C → ℚ` a `κ`-semilinear one `C → K₀`. Only regularity
over `K₀` (`IsRegularTowerK`) is used: `MOK_constants` and `linearIndependent_constantsK`.

* `inR_of_solK`: a model solution of `Dy + f·y = g` is a finite sum `Σ cⱼ·embK aⱼ`.
* `sum_functional_eq_zeroK`: a `κ`-semilinear functional applied coefficientwise respects relations
  `Σ cⱼ·embK aⱼ = 0` (linear disjointness).
* `homog_descentK`: a nonzero model solution of `Dz = β·z` gives a nonzero one in the level.
* `isExpLogDerivElt_embK_iff`: `α = m·η + Dz/z` is solvable in the model iff in the level.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section Rep

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C) (n : ℕ)

/-- `z = ∑ⱼ cⱼ·embK aⱼ` with `m` terms (`Risch.Exp.Rep`). -/
def RepK (m : ℕ) (z : MO C n) : Prop :=
  ∃ (a : Fin m → LvlK K₀ n) (c : Fin m → C), z = ∑ j, algC C n (c j) * embK C κ n (a j)

/-- `Risch.Exp.InR`. -/
def InRK (z : MO C n) : Prop := ∃ m, RepK C κ n m z

variable {C κ n}

theorem repK_zero : RepK C κ n 0 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩

theorem repK_add {m k : ℕ} {z w : MO C n} (hz : RepK C κ n m z) (hw : RepK C κ n k w) :
    RepK C κ n (m + k) (z + w) := by
  obtain ⟨a, c, rfl⟩ := hz
  obtain ⟨a', c', rfl⟩ := hw
  refine ⟨Fin.append a a', Fin.append c c', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem repK_smul {m : ℕ} {z : MO C n} (u : LvlK K₀ n) (γ : C) (hz : RepK C κ n m z) :
    RepK C κ n m (algC C n γ * embK C κ n u * z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨fun j => u * a j, fun j => γ * c j, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul]; ring

theorem repK_neg {m : ℕ} {z : MO C n} (hz : RepK C κ n m z) : RepK C κ n m (-z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨a, fun j => -c j, ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_neg]; ring

theorem repK_MDK (T : TowerK K₀ n) {m : ℕ} {z : MO C n} (hz : RepK C κ n m z) :
    RepK C κ n m (MDK C κ T z) := by
  obtain ⟨a, c, rfl⟩ := hz
  refine ⟨fun j => T.D (a j), c, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, MDK_algC, smul_zero, add_zero, smul_eq_mul, embK_D]

theorem inRK_add {z w : MO C n} (hz : InRK C κ n z) (hw : InRK C κ n w) : InRK C κ n (z + w) := by
  obtain ⟨m, hm⟩ := hz; obtain ⟨k, hk⟩ := hw; exact ⟨_, repK_add hm hk⟩

theorem inRK_smul {z : MO C n} (u : LvlK K₀ n) (γ : C) (hz : InRK C κ n z) :
    InRK C κ n (algC C n γ * embK C κ n u * z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, repK_smul u γ hm⟩

theorem inRK_neg {z : MO C n} (hz : InRK C κ n z) : InRK C κ n (-z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, repK_neg hm⟩

theorem inRK_MDK (T : TowerK K₀ n) {z : MO C n} (hz : InRK C κ n z) :
    InRK C κ n (MDK C κ T z) := by
  obtain ⟨m, hm⟩ := hz; exact ⟨_, repK_MDK T hm⟩

theorem inRK_one : InRK C κ n 1 :=
  ⟨1, fun _ => 1, fun _ => 1, by simp⟩

theorem inRK_embK_mul {z : MO C n} (u : LvlK K₀ n) (hz : InRK C κ n z) :
    InRK C κ n (embK C κ n u * z) := by
  have := inRK_smul u 1 hz
  rwa [map_one, one_mul] at this

theorem inRK_algC_mul {z : MO C n} (γ : C) (hz : InRK C κ n z) : InRK C κ n (algC C n γ * z) := by
  have := inRK_smul 1 γ hz
  rwa [map_one, mul_one] at this

theorem inRK_mul {z w : MO C n} (hz : InRK C κ n z) (hw : InRK C κ n w) : InRK C κ n (z * w) := by
  obtain ⟨m, a, c, rfl⟩ := hz
  rw [Finset.sum_mul]
  refine Finset.sum_induction _ (InRK C κ n) (fun _ _ => inRK_add) ⟨0, repK_zero⟩ fun j _ => ?_
  exact inRK_smul _ _ hw

theorem inRK_of_mem_adjoin {z : MO C n}
    (hz : z ∈ Algebra.adjoin C (Set.range (embK C κ n))) : InRK C κ n z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have := inRK_embK_mul a (inRK_one (C := C) (κ := κ) (n := n))
    rwa [mul_one] at this
  | algebraMap r =>
    have := inRK_algC_mul r (inRK_one (C := C) (κ := κ) (n := n))
    rwa [mul_one] at this
  | add x y _ _ hx hy => exact inRK_add hx hy
  | mul x y _ _ hx hy => exact inRK_mul hx hy

end Rep

section Descent

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)

/-- **Denominators over `K₀`** (`Risch.Exp.inR_of_sol`): on a tower regular over `K₀`, a model
solution of `Dy + f·y = g` (`f, g` from the level) is a finite sum `Σ cⱼ·embK aⱼ`. -/
theorem inR_of_solK {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f g : LvlK K₀ n)
    {y : MO C n} (hy : MDK C κ T y + embK C κ n f * y = embK C κ n g) : InRK C κ n y := by
  classical
  have hy' : y ∈ IntermediateField.adjoin C (Set.range (embK C κ n)) := by
    rw [embK_gen]; trivial
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp hy'
  by_cases hs0 : s = 0
  · rw [hrs, hs0, div_zero]; exact ⟨0, repK_zero⟩
  have hex : ∃ m, ∃ z : MO C n, z ≠ 0 ∧ RepK C κ n m z ∧ InRK C κ n (z * y) := by
    obtain ⟨m, hm⟩ := inRK_of_mem_adjoin hs
    refine ⟨m, s, hs0, hm, ?_⟩
    rw [hrs, mul_div_cancel₀ _ hs0]
    exact inRK_of_mem_adjoin hr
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
    have h0 : algC C n (c 0) * embK C κ n (a 0) ≠ 0 := by
      intro h
      refine hmin k (Nat.lt_succ_self k) ⟨z, hz0, ⟨fun j => a j.succ, fun j => c j.succ, ?_⟩, hzy⟩
      rw [hz, h, zero_add]
    have hc0 : c 0 ≠ 0 := fun h => h0 (by rw [h, map_zero, zero_mul])
    have ha0 : a 0 ≠ 0 := fun h => h0 (by rw [h, map_zero, mul_zero])
    obtain ⟨w, hw⟩ : ∃ w, w = algC C n (c 0)⁻¹ * embK C κ n (a 0)⁻¹ * z := ⟨_, rfl⟩
    have hwy : InRK C κ n (w * y) := by rw [hw, mul_assoc]; exact inRK_smul _ _ hzy
    have hwR : InRK C κ n w := by
      rw [hw]
      refine inRK_smul _ _ ⟨k + 1, a, c, ?_⟩
      rw [Fin.sum_univ_succ]; exact hz
    have hMDy : MDK C κ T y = embK C κ n g - embK C κ n f * y := eq_sub_of_add_eq hy
    have hMDwy : InRK C κ n (MDK C κ T w * y) := by
      have e : MDK C κ T w * y =
          MDK C κ T (w * y) + -(embK C κ n g * w) + embK C κ n f * (w * y) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hMDy]; ring
      rw [e]
      exact inRK_add (inRK_add (inRK_MDK T hwy) (inRK_neg (inRK_embK_mul _ hwR)))
        (inRK_embK_mul _ hwy)
    have hMDw : MDK C κ T w = 0 := by
      by_contra hne
      refine hmin k (Nat.lt_succ_self k) ⟨MDK C κ T w, hne,
        ⟨fun j => T.D ((a 0)⁻¹ * a j.succ), fun j => (c 0)⁻¹ * c j.succ, ?_⟩, hMDwy⟩
      have ew : w = algC C n ((c 0)⁻¹ * c 0) * embK C κ n ((a 0)⁻¹ * a 0) +
          ∑ j : Fin k, algC C n ((c 0)⁻¹ * c j.succ) * embK C κ n ((a 0)⁻¹ * a j.succ) := by
        rw [hw, hz, mul_add, Finset.mul_sum]
        congr 1
        · rw [map_mul, map_mul]; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul]; ring
      rw [ew, inv_mul_cancel₀ hc0, inv_mul_cancel₀ ha0, map_one, map_one, one_mul,
        Derivation.map_add, Derivation.map_one_eq_zero, zero_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, MDK_algC, smul_zero, add_zero, smul_eq_mul, embK_D]
    obtain ⟨γ, hγ⟩ := MOK_constants C κ T hreg w hMDw
    have hw0 : w ≠ 0 := by
      rw [hw]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hc0))
        ((_root_.map_ne_zero _).mpr (inv_ne_zero ha0))) hz0
    have : y = algC C n γ⁻¹ * (w * y) := by
      rw [← mul_assoc, map_inv₀, ← algebraMap_MO, hγ, inv_mul_cancel₀ hw0, one_mul]
    rw [this]
    exact inRK_algC_mul _ hwy

/-- The expansion of a finite family in a `K₀`-basis of the level, shared by the descent lemmas:
`aⱼ = Σ_{i∈S} rᵢⱼ·Bᵢ` over a common finite support `S`, and `Σ cⱼ·embK aⱼ = Σ_{i∈S} dᵢ·embK Bᵢ`
with `dᵢ = Σⱼ κ(rᵢⱼ)·cⱼ`; a `κ`-semilinear `l` gives `Σ l(cⱼ)·aⱼ = Σ_{i∈S} l(dᵢ)·Bᵢ`. -/
theorem basis_expandK (n : ℕ) [Algebra K₀ (LvlK K₀ n)]
    (hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n) {ι : Type} (B : Module.Basis ι K₀ (LvlK K₀ n))
    {m : ℕ} (a : Fin m → LvlK K₀ n) (c : Fin m → C) :
    ∃ S : Finset ι,
      ∑ j, algC C n (c j) * embK C κ n (a j) =
        ∑ i ∈ S, algC C n (∑ j, κ (B.repr (a j) i) * c j) * embK C κ n (B i) ∧
      ∀ (l : C →+ K₀), (∀ q x, l (κ q * x) = q * l x) →
        ∑ j, LvlK.cst n (l (c j)) * a j =
          ∑ i ∈ S, LvlK.cst n (l (∑ j, κ (B.repr (a j) i) * c j)) * B i := by
  classical
  let S := Finset.univ.biUnion fun j => (B.repr (a j)).support
  have ha : ∀ j, a j = ∑ i ∈ S, (B.repr (a j) i) • B i := fun j => by
    conv_lhs => rw [← B.linearCombination_repr (a j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun j => (B.repr (a j)).support) (Finset.mem_univ j))
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])
  refine ⟨S, ?_, fun l hl => ?_⟩
  · have e1 : ∀ j, algC C n (c j) * embK C κ n (a j) =
        ∑ i ∈ S, algC C n (κ (B.repr (a j) i) * c j) * embK C κ n (B i) := fun j => by
      conv_lhs => rw [ha j]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [embK_smul C κ n hA, Algebra.smul_def, algebraMap_MO, map_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
  · have e2 : ∀ j, LvlK.cst n (l (c j)) * a j =
        ∑ i ∈ S, LvlK.cst n (l (c j) * B.repr (a j) i) * B i := fun j => by
      conv_lhs => rw [ha j]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, hA, map_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, map_sum l, ← map_sum (LvlK.cst n)]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [hl, mul_comm]

/-- **Linear disjointness over `K₀`** (`Risch.Exp.sum_functional_eq_zero`): on a tower regular
over `K₀`, a `κ`-semilinear functional `l : C → K₀` applied coefficientwise respects relations
`Σ cⱼ·embK aⱼ = 0`. -/
theorem sum_functional_eq_zeroK {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T)
    (l : C →+ K₀) (hl : ∀ q x, l (κ q * x) = q * l x) {m : ℕ} (a : Fin m → LvlK K₀ n)
    (c : Fin m → C) (h : ∑ j, algC C n (c j) * embK C κ n (a j) = 0) :
    ∑ j, LvlK.cst n (l (c j)) * a j = 0 := by
  classical
  let _ : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra
  have hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n := rfl
  let B := Module.Basis.ofVectorSpace K₀ (LvlK K₀ n)
  obtain ⟨S, hsum, hl'⟩ := basis_expandK C κ n hA B a c
  rw [h] at hsum
  have hd : ∀ i ∈ S, (∑ j, κ (B.repr (a j) i) * c j) = 0 := by
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    let _ : Algebra (LvlK K₀ n) (MO C n) := (embK C κ n).toAlgebra
    have : DifferentialAlgebra (LvlK K₀ n) (MO C n) := ⟨fun a => (embK_D C κ T a).symm⟩
    have hsum' : ∑ i : S, algC C n (∑ j, κ (B.repr (a j) i) * c j) *
        algebraMap (LvlK K₀ n) (MO C n) (B i) = 0 := by
      rw [hsum, ← Finset.sum_coe_sort S]; rfl
    intro i hi
    have hz := eq_zero_of_sum_const_mul (linearIndependent_constantsK T hreg hA B S)
      (fun i : S => algC C n (∑ j, κ (B.repr (a j) i) * c j)) (fun i => MDK_algC C κ T _)
      hsum' ⟨i, hi⟩
    exact (algC C n).injective (by rw [hz, map_zero])
  rw [hl' l hl]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hd i hi, map_zero, map_zero, zero_mul]

/-- **A nonzero model solution of `Dz = β·z` descends over `K₀`** (`Risch.P11b.homog_descent`). -/
theorem homog_descentK {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (β : LvlK K₀ n)
    {z : MO C n} (hz0 : z ≠ 0) (hz : MDK C κ T z = embK C κ n β * z) :
    ∃ y : LvlK K₀ n, y ≠ 0 ∧ T.D y = β * y := by
  classical
  have hsol : MDK C κ T z + embK C κ n (-β) * z = embK C κ n 0 := by
    rw [hz, map_neg, map_zero]; ring
  obtain ⟨m, a, c, hzrep⟩ := inR_of_solK C κ T hreg (-β) 0 hsol
  let _ : Algebra K₀ (LvlK K₀ n) := (LvlK.cst n).toAlgebra
  have hA : algebraMap K₀ (LvlK K₀ n) = LvlK.cst n := rfl
  let B := Module.Basis.ofVectorSpace K₀ (LvlK K₀ n)
  obtain ⟨S, hzd, hy⟩ := basis_expandK C κ n hA B a c
  rw [← hzrep] at hzd
  set d : _ → C := fun i => ∑ j, κ (B.repr (a j) i) * c j with hd
  obtain ⟨i0, hi0, hd0⟩ : ∃ i0 ∈ S, d i0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [hzd]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : (∑ j, κ (B.repr (a j) i) * c j) = 0 := h i hi
    rw [hi', map_zero, zero_mul]
  -- a `κ`-semilinear functional nonzero at `d i0`
  obtain ⟨l, hl, hl0⟩ : ∃ l : C →+ K₀, (∀ q x, l (κ q * x) = q * l x) ∧ l (d i0) ≠ 0 := by
    let _ : Algebra K₀ C := κ.toAlgebra
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K₀ C, φ (d i0) ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hd0 ((Module.forall_dual_apply_eq_zero_iff K₀ (d i0)).mp hne)
    refine ⟨φ.toAddMonoidHom, fun q x => ?_, hφ⟩
    change φ (κ q * x) = q * φ x
    rw [← smul_eq_mul (a := q), ← map_smul]
    rfl
  set y : LvlK K₀ n := ∑ j, LvlK.cst n (l (c j)) * a j with hydef
  have hyS : y = ∑ i ∈ S, (l (d i)) • B i := by
    rw [hydef, hy l hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hA]
  refine ⟨y, fun h0 => ?_, ?_⟩
  · have hr := congrArg (fun v => B.repr v i0) (hyS.symm.trans h0)
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_smul, B.repr_self,
      Finsupp.smul_single, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply] at hr
    rw [Finset.sum_eq_single i0 (fun i _ hne => by simp [hne])
      (fun h => absurd hi0 h)] at hr
    simp at hr
    exact hl0 hr
  · -- the equation, through the functional
    have hrel : ∑ j, algC C n (c j) * embK C κ n (T.D (a j) + (-β) * a j) = 0 := by
      have : MDK C κ T z + embK C κ n (-β) * z = 0 := by rw [hsol, map_zero]
      rw [hzrep, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, MDK_algC, smul_zero, add_zero, smul_eq_mul, map_add, map_mul,
        embK_D]
      ring
    have h := sum_functional_eq_zeroK C κ T hreg l hl _ _ hrel
    have hD : ∀ j, T.D (LvlK.cst n (l (c j)) * a j) = LvlK.cst n (l (c j)) * T.D (a j) :=
      fun j => by
        rw [Derivation.leibniz, Risch.StructureK.D_cst, smul_zero, add_zero, smul_eq_mul]
    rw [hydef, map_sum, Finset.mul_sum]
    simp only [hD]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The element-form question descends from the model over `K₀`**
(`Risch.P11b.isExpLogDerivElt_emb_iff`): on a tower regular over `K₀`, `α = m·η + Dz/z` has a
solution `z ≠ 0` in the model `MO C n` iff it has one in `LvlK K₀ n`. -/
theorem isExpLogDerivElt_embK_iff {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T)
    (η α : LvlK K₀ n) :
    (letI : Differential (MO C n) := ⟨MDK C κ T⟩;
      IsExpLogDerivElt (embK C κ n η) (embK C κ n α)) ↔
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsExpLogDerivElt η α) := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  constructor
  · rintro ⟨m, z, hz0, hα⟩
    have hz : MDK C κ T z = embK C κ n (α - (m : LvlK K₀ n) * η) * z := by
      rw [map_sub, map_mul, map_intCast, hα]
      change z′ = _
      field_simp
      exact (add_sub_cancel_left _ _).symm
    obtain ⟨y, hy0, hy⟩ := homog_descentK C κ T hreg _ hz0 hz
    refine ⟨m, y, hy0, ?_⟩
    show α = (m : LvlK K₀ n) * η + T.D y / y
    rw [hy]; field_simp; ring
  · rintro ⟨m, z, hz0, hα⟩
    refine ⟨m, embK C κ n z, (map_ne_zero _).mpr hz0, ?_⟩
    show embK C κ n α = (m : MO C n) * embK C κ n η + MDK C κ T (embK C κ n z) / embK C κ n z
    rw [← embK_D, ← map_intCast (embK C κ n), ← map_mul, ← map_div₀, ← map_add]
    exact congrArg _ hα

end Descent

end Risch.S2b
