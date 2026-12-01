import Risch.P11b.Spec.LiFromParam

/-!
# P11b: the RDE from the parametric driver (`rdeFromParam_spec`, H-3)

`Dy + f·y = g` is the parametric problem with the single right-hand side `g` and `c₀ = 1`. As
`liFromParam_spec`: a `sol` is a solution (the solve's `d` is constant, `solveSel_const_vec`); when
the solve is inconsistent, there is no solution in the model whenever the answer spans, i.e. when
its cited questions all fail (`Spans` and the inconsistency vector). An empty question list gives
an unconditional `no`.
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Rde Risch.Linear
open scoped Differential

universe u

/-- `Σⱼ aⱼ·(1; d)ⱼ = a₀ + Σⱼ a₁₊ⱼ·dⱼ`. -/
theorem rde_row_expand {L : Type*} [Field L] {r : ℕ} (a : Fin (1 + r) → L) (d : Fin r → L) :
    ∑ j, a j * Fin.append ![1] d j = a 0 + ∑ j : Fin r, a (Fin.natAdd 1 j) * d j := by
  rw [Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, mul_one]
  rfl

/-- **The RDE from the parametric driver** (statements v4 `rdeFromParam_spec`). -/
theorem rdeFromParam_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f g : Lvl n) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    match rdeFromParam P f g with
    | .sol y => T.D y + f * y = g
    | .no => ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g)
    | .err => True := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  unfold rdeFromParam rdeFromParamK
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · trivial
  dsimp only
  obtain ⟨hchkM, hspan⟩ := hP f 1 ![g] ans qs hans
  have hcheck : ans.Check f ![g] :=
    (ParamRdeAns.check_map_iff (emb C n) (fun x => emb_D C T x) f ![g] ans).mp hchkM
  set Am : Matrix (Fin ans.s) (Fin ans.r) (Lvl n) := fun l j => ans.A l (Fin.natAdd 1 j)
  set u : Fin ans.s → Lvl n := fun l => -ans.A l 0
  have hsol := (solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r
    (Arr.ofMatrix Am) (Array.ofFn u)).trans (solveArr_eq ans.s ans.r (Arr.ofMatrix Am) (Array.ofFn u))
  rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
  have hspec := solve_spec ans.s ans.r Am u
  cases hs : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r (Arr.ofMatrix Am)
      (Array.ofFn u) with
  | inl x =>
    dsimp only
    have hconst : ∀ j, (Arr.toVec ans.r x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r _ _
        (fun i j => by rw [Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    rw [hs] at hsol
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set d := Arr.toVec ans.r x with hd
    have hA : ∀ l, ∑ j, ans.A l j * Fin.append ![1] d j = 0 := by
      intro l
      rw [rde_row_expand]
      have hl := congrFun hspec l
      simp only [Matrix.mulVec, dotProduct, Am, u] at hl
      rw [hl, add_neg_cancel]
    have hc : IsConstVec (![1] : Fin 1 → Lvl n) := by
      intro i
      rw [Subsingleton.elim i 0]
      exact Derivation.map_one_eq_zero _
    have hsound := ParamRdeAns.sound f ![g] ans hcheck ![1] d hc (fun j => hconst j) hA
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hsound
    exact hsound
  | inr y =>
    dsimp only
    rw [hs] at hsol
    rw [← hsol] at hspec
    try simp only [Sum.map_inr] at hspec
    obtain ⟨hy0, hyu⟩ := hspec
    have hno : (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : MO C n, z′ + emb C n f * z = emb C n g := by
      intro hq
      rintro ⟨z, hz⟩
      obtain ⟨d, -, hA, -⟩ := hspan hq ![1] z
        (fun i => by
          rw [Subsingleton.elim i 0]
          show (1 : MO C n)′ = 0
          exact Derivation.map_one_eq_zero _)
        (by rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero, one_mul]; exact hz)
      have hrow : ∀ l, ∑ j, emb C n (Am l j) * d j = emb C n (u l) := by
        intro l
        have this : ∑ j : Fin (1 + ans.r), emb C n (ans.A l j) * Fin.append ![1] d j = 0 := hA l
        erw [rde_row_expand (fun j => emb C n (ans.A l j))] at this
        simp only [Am, u, map_neg]
        linear_combination this
      apply hyu
      apply (emb C n).injective
      rw [map_zero]
      have e1 : emb C n (Arr.toVec ans.s y ⬝ᵥ u) =
          ∑ l, emb C n (Arr.toVec ans.s y l) * emb C n (u l) := by
        simp [dotProduct, map_sum, map_mul]
      rw [e1]
      simp_rw [← hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ l, Arr.toVec ans.s y l * Am l j = 0 := by
        have := congrFun hy0 j
        simpa [Matrix.vecMul, dotProduct] using this
      calc ∑ l, emb C n (Arr.toVec ans.s y l) * (emb C n (Am l j) * d j)
          = emb C n (∑ l, Arr.toVec ans.s y l * Am l j) * d j := by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        _ = 0 := by rw [hj, map_zero, zero_mul]
    split_ifs with hq0
    · exact hno (by simp [hq0])
    · exact ⟨hq0, hno⟩

end Risch.P11b
