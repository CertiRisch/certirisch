import Risch.G0F.Total
import Risch.NonVac.Algebraic
import Risch.Tower.Realization

/-!
# ADR 0031 (G0-F), stage F2b: S10 `exists_g0fRealization` (non-vacuity, review H-1)

The nodes are adjoined one at a time. Stage `0` is v1's model of `Tower.base` (`C(x)` with
`d/dx`, constants `C`). Stage `m + 1` is the splitting field over stage `m` of `Y^q − bₘ`, where
`bₘ` is node `m`'s base read at stage `m` (it reads only the roots before `m`, `refs ≤ m`), with
Mathlib's unique extension of the derivation (finite, characteristic `0`); `rₘ` is a root of it
(`0` when `bₘ = 0`). The earlier roots are pushed forward, which keeps their equations
(`evalL_map`, `evalL_congr`), and the constants stay `C` (ADR 0030's `constants_of_algebraic`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Polynomial
open scoped Differential

universe u

/-- `evalL` commutes with field homomorphisms. -/
lemma RExpr.evalL_map {L K : Type u} [Field L] [Field K] (φ : L →+* K) (x : L) (r : ℕ → L) :
    ∀ e : RExpr, φ (e.evalL x r) = e.evalL (φ x) (fun i => φ (r i))
  | .x => rfl
  | .rat q => by simp [RExpr.evalL]
  | .add a b => by
    simp only [RExpr.evalL, map_add, RExpr.evalL_map φ x r a, RExpr.evalL_map φ x r b]
  | .neg a => by simp only [RExpr.evalL, map_neg, RExpr.evalL_map φ x r a]
  | .mul a b => by
    simp only [RExpr.evalL, map_mul, RExpr.evalL_map φ x r a, RExpr.evalL_map φ x r b]
  | .inv a => by simp only [RExpr.evalL, map_inv₀, RExpr.evalL_map φ x r a]
  | .pow a k => by simp only [RExpr.evalL, map_pow, RExpr.evalL_map φ x r a]
  | .root i => rfl

/-- `evalL` reads only the roots below `refs`. -/
lemma RExpr.evalL_congr {L : Type u} [Field L] (x : L) {r₁ r₂ : ℕ → L} :
    ∀ e : RExpr, (∀ j < e.refs, r₁ j = r₂ j) → e.evalL x r₁ = e.evalL x r₂
  | .x, _ => rfl
  | .rat _, _ => rfl
  | .add a b, h => by
    simp only [RExpr.evalL]
    rw [RExpr.evalL_congr x a fun j hj => h j (lt_max_of_lt_left hj),
      RExpr.evalL_congr x b fun j hj => h j (lt_max_of_lt_right hj)]
  | .neg a, h => by simp only [RExpr.evalL]; rw [RExpr.evalL_congr x a h]
  | .mul a b, h => by
    simp only [RExpr.evalL]
    rw [RExpr.evalL_congr x a fun j hj => h j (lt_max_of_lt_left hj),
      RExpr.evalL_congr x b fun j hj => h j (lt_max_of_lt_right hj)]
  | .inv a, h => by simp only [RExpr.evalL]; rw [RExpr.evalL_congr x a h]
  | .pow a k, h => by simp only [RExpr.evalL]; rw [RExpr.evalL_congr x a h]
  | .root i, h => h i (by simp [RExpr.refs])

/-- A stage: a differential field over `C` with `x′ = 1`, constants exactly `C`, and roots for
the first `m` nodes. -/
def StageP (inp : G0FInput) (C : Type u) [Field C] (m : ℕ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (ev : Lvl 0 →+* L)
    (r : ℕ → L), (ev (Lvl.x 0))′ = 1 ∧
    (∀ i < m, r i ^ (inp.nodes.getD i default).q =
      (inp.nodes.getD i default).base.evalL (ev (Lvl.x 0)) r) ∧
    (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range)

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

lemma stage_zero (inp : G0FInput) : StageP inp C 0 := by
  obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization Tower.base IsRegularTower.base C
  refine ⟨L, inferInstance, inferInstance, inferInstance, ρ.ρ, fun _ => 0, ?_,
    fun i hi => absurd hi (Nat.not_lt_zero i), ρ.const, ρ.constants⟩
  rw [← ρ.deriv]; simp

lemma stage_succ {inp : G0FInput} {m : ℕ} (hq : 0 < (inp.nodes.getD m default).q)
    (hrefs : ∀ i ≤ m, (inp.nodes.getD i default).base.refs ≤ i) (h : StageP inp C m) :
    StageP inp C (m + 1) := by
  obtain ⟨L, _, _, _, ev, r, hx, hrad, hconst, hcons⟩ := h
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  set nd := inp.nodes.getD m default with hnd
  set a := nd.base.evalL (ev (Lvl.x 0)) r with ha
  let p : L[X] := X ^ nd.q - Polynomial.C a
  letI : Differential (SplittingField p) :=
    Differential.differentialFiniteDimensional L (SplittingField p)
  haveI : DifferentialAlgebra L (SplittingField p) :=
    Differential.differentialAlgebraFiniteDimensional
  set φ := algebraMap L (SplittingField p) with hφ
  -- a root of `Y^q − a`
  obtain ⟨z, hz⟩ : ∃ z : SplittingField p, z ^ nd.q = φ a := by
    have hsp := SplittingField.splits p
    have hdeg : (p.map φ).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.degree_X_pow_sub_C hq]
      exact_mod_cast hq.ne'
    obtain ⟨z, hz⟩ := hsp.exists_eval_eq_zero hdeg
    exact ⟨z, by simpa [p, sub_eq_zero] using hz⟩
  let r' : ℕ → SplittingField p := fun i => if i = m then z else φ (r i)
  have hr' : ∀ i ≤ m, nd.base.refs ≤ m →
      ∀ j < (inp.nodes.getD i default).base.refs, (fun k => φ (r k)) j = r' j := by
    intro i hi _ j hj
    have : j ≠ m := by have := hrefs i hi; omega
    simp [r', this]
  refine ⟨SplittingField p, inferInstance, inferInstance, inferInstance, φ.comp ev, r', ?_, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, hφ, DifferentialAlgebra.deriv_algebraMap, hx, map_one]
  · intro i hi
    rw [RingHom.comp_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hne : i ≠ m := hi.ne
      simp only [r', hne, if_false]
      rw [← map_pow, hrad i hi, RExpr.evalL_map]
      exact RExpr.evalL_congr _ _ (hr' i hi.le (hrefs m le_rfl))
    · simp only [r', if_true]
      rw [hz, ha, RExpr.evalL_map]
      exact RExpr.evalL_congr _ _ (hr' i le_rfl (hrefs i le_rfl))
  · intro c
    rw [IsScalarTower.algebraMap_apply C L (SplittingField p), DifferentialAlgebra.deriv_algebraMap,
      hconst, map_zero]
  · intro y hy
    have := Risch.NonVac.constants_of_algebraic (algebraMap C L) hcons y hy
    rwa [← IsScalarTower.algebraMap_eq] at this

lemma stages {inp : G0FInput}
    (hwf : ∀ i < inp.nodes.length, 0 < (inp.nodes.getD i default).q ∧
      (inp.nodes.getD i default).base.refs ≤ i) :
    ∀ m ≤ inp.nodes.length, StageP inp C m
  | 0, _ => stage_zero inp
  | m + 1, hm =>
    stage_succ (hwf m (by omega)).1 (fun i hi => (hwf i (by omega)).2) (stages hwf m (by omega))

/-- **S10 (v2, review H-1: non-vacuity).** For every input that `checkG0F` accepts (with some
certificate) and every algebraically closed `C` of characteristic 0, a realization exists. (The
nodes adjoined one at a time as algebraic elements over `C(x)`, `r = 0` for a zero base; the
derivation extends uniquely; the constants stay `C`.) -/
theorem exists_g0fRealization {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (G0FRealization inp C L) := by
  have hwf : ∀ i < inp.nodes.length, 0 < (inp.nodes.getD i default).q ∧
      (inp.nodes.getD i default).base.refs ≤ i := by
    intro i hi
    unfold checkG0F at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    have := hc.1.1.1 i hi
    exact ⟨by have := this.1; simp only [qsOf] at this; omega, this.2⟩
  obtain ⟨L, _, _, _, ev, r, hx, hrad, hconst, hcons⟩ := stages (C := C) hwf _ le_rfl
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    ⟨{ ev := ev, x_deriv := hx, r := r, rad := hrad, const := hconst, constants := hcons }⟩⟩

end Risch.G0F
