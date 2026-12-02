import Risch.P11b.Spec.SolveConst
import Risch.P11b.Spec.ExpLevel

/-!
# P11b: LimitedIntegrate from a parametric answer (`liFromParam_spec`, Cor. 7.2.1)

As P10's `limitedIntegrateX_sol`/`_no`, for any level-below driver `P` with the contract
`BelowSpec`: a `sol` is a solution with a constant `c` (`solveSel_const_vec`, the rows are constant by
`Check`); a `no` (the solve is inconsistent) is a true "no" in the model when the answer's
questions fail (`Spans`).
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Rde Risch.Linear
open scoped Differential

universe u

/-- **LimitedIntegrate from a parametric answer** (statements v4). -/
theorem liFromParam_spec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match liFromParam (P 0 2 ![f, -w]) with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  unfold liFromParam liFromParamK
  rcases hans : P 0 2 ![f, -w] with _ | ⟨ans, qs⟩
  · trivial
  dsimp only
  obtain ⟨hchkM, hspan⟩ := hP 0 2 ![f, -w] ans qs hans
  have hcheck : ans.Check 0 ![f, -w] :=
    (ParamRdeAns.check_map_iff (emb C n) (fun x => emb_D C T x) 0 ![f, -w] ans).mp hchkM
  cases hs : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
  | inl x =>
    dsimp only
    have hconst : ∀ j, (Arr.toVec (1 + ans.r) x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r) _ _
        (fun i j => by rw [Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    have hsol := (solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
      (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
    rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
    have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set xv := Arr.toVec (1 + ans.r) x with hxv
    set c := xv (Fin.castAdd ans.r 0)
    let d : Fin ans.r → Lvl n := fun j => xv (Fin.natAdd 1 j)
    have happ : Fin.append ![c] d = xv := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, Subsingleton.elim i 0]; rfl
      · rw [Fin.append_right]
    have hA : ∀ l, ∑ j, ans.A l j * Fin.append ![1, c] d j = 0 := by
      intro l
      rw [li_row_expand, happ]
      have hl := congrFun hspec l
      simp only [Matrix.mulVec, dotProduct, liMat, liRhs] at hl
      rw [hl, add_neg_cancel]
    have hc : IsConstVec (![1, c] : Fin 2 → Lvl n) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Derivation.map_one_eq_zero _
      · rw [Subsingleton.elim i 0]; exact hconst _
    have hd : IsConstVec d := fun j => hconst _
    have hsound := ParamRdeAns.sound 0 ![f, -w] ans hcheck ![1, c] d hc hd hA
    simp only [zero_mul, add_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, mul_neg] at hsound
    refine ⟨hconst _, ?_⟩
    have hb : (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j) = ∑ j, d j * ans.f j := rfl
    rw [hb]
    change f = T.D _ + c * w
    rw [show T.D (∑ j, d j * ans.f j) = (∑ j, d j * ans.f j)′ from rfl, hsound]
    ring
  | inr y =>
    dsimp only
    intro hq
    rintro ⟨b, c, hc, hf⟩
    have hsol := (solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
      (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
    rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
    have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
    rw [← hsol] at hspec
    try simp only [Sum.map_inr] at hspec
    obtain ⟨hy0, hyu⟩ := hspec
    set yv := Arr.toVec ans.s y
    obtain ⟨d, -, hA, -⟩ := hspan hq ![1, c] b
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · show (1 : MO C n)′ = 0; exact Derivation.map_one_eq_zero _
        · have : i = 0 := Subsingleton.elim _ _
          subst this; exact hc)
      (by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_zero, zero_mul,
          add_zero]
        rw [hf]; ring)
    let d' : Fin ans.r → MO C n := d
    let x' : Fin (1 + ans.r) → MO C n := Fin.append ![c] d'
    have hrow : ∀ l, ∑ j, emb C n (liMat ans l j) * x' j = emb C n (liRhs ans l) := by
      intro l
      have this : ∑ j : Fin (2 + ans.r), emb C n (ans.A l j) * Fin.append ![1, c] d' j = 0 :=
        hA l
      rw [li_row_expand (fun j => emb C n (ans.A l j))] at this
      simp only [liRhs, liMat, map_neg]
      linear_combination this
    apply hyu
    apply (emb C n).injective
    rw [map_zero]
    have e1 : emb C n (yv ⬝ᵥ liRhs ans) = ∑ l, emb C n (yv l) * emb C n (liRhs ans l) := by
      simp [dotProduct, map_sum, map_mul]
    rw [e1]
    simp_rw [← hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ l, yv l * liMat ans l j = 0 := by
      have := congrFun hy0 j
      simpa [Matrix.vecMul, dotProduct] using this
    calc ∑ l, emb C n (yv l) * (emb C n (liMat ans l j) * x' j)
        = emb C n (∑ l, yv l * liMat ans l j) * x' j := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      _ = 0 := by rw [hj, map_zero, zero_mul]

end Risch.P11b
