import Risch.S2b.E2.ModelSpec
import Risch.P11b.Spec.RdeFromParam

/-!
# ADR 0051 (S2b), stage E2-d1: LimitedIntegrate and the RDE from a parametric answer over `K₀`

`K₀` copies of `Risch.P11b.liFromParam_spec` and `Risch.P11b.rdeFromParam_spec`, over
`BelowSpecK` (the model `MO C n`, `MDK C κ`, `embK C κ`), for any rational reader `rd`: the solve
`solveSel` agrees with `solveArr` whatever `rd` reads (`solveSel_eq`), so no constant needs to read
as a rational.

* `liFromParamK_spec`: `liFromParamK rd (P 0 2 ![f, -w])` meets `LiSpecK`'s clause at `(f, w)`.
* `rdeFromParamK_spec`: `rdeFromParamK rd P f g` is a solution, a true `no`, or a `no` conditional
  on its cited questions (`HoldsK`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.Linear Risch.P11b
open scoped Differential

universe u

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **LimitedIntegrate from a parametric answer over `K₀`** (`liFromParam_spec`), any reader. -/
theorem liFromParamK_spec {n : ℕ} (T : TowerK K₀ n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (κ : K₀ →+* C) (rd : LvlK K₀ n → Option ℚ) (P : BelowP T)
    (hP : BelowSpecK T C κ P) (f w : LvlK K₀ n) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    match liFromParamK rd (P 0 2 ![f, -w]) with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.HoldsK) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n f = b′ + c * embK C κ n w
    | _ => True := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  unfold liFromParamK
  rcases hans : P 0 2 ![f, -w] with _ | ⟨ans, qs⟩
  · trivial
  dsimp only
  obtain ⟨hchkM, hspan⟩ := hP 0 2 ![f, -w] ans qs hans
  have hcheck : ans.Check 0 ![f, -w] :=
    (ParamRdeAns.check_map_iff (embK C κ n) (fun x => embK_D C κ T x) 0 ![f, -w] ans).mp hchkM
  have hsol := (solveSel_eq (Rat.castHom (LvlK K₀ n)) rd ans.s (1 + ans.r)
    (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
    (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
  rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
  have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
  cases hs : solveSel (Rat.castHom (LvlK K₀ n)) rd ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
  | inl x =>
    dsimp only
    have hconst : ∀ j, (Arr.toVec (1 + ans.r) x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom (LvlK K₀ n)) rd ans.s (1 + ans.r) _ _
        (fun i j => by rw [Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    rw [hs] at hsol
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set xv := Arr.toVec (1 + ans.r) x with hxv
    set c := xv (Fin.castAdd ans.r 0)
    let d : Fin ans.r → LvlK K₀ n := fun j => xv (Fin.natAdd 1 j)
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
    have hc : IsConstVec (![1, c] : Fin 2 → LvlK K₀ n) := by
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
    rw [hs] at hsol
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
    have hrow : ∀ l, ∑ j, embK C κ n (liMat ans l j) * x' j = embK C κ n (liRhs ans l) := by
      intro l
      have this : ∑ j : Fin (2 + ans.r), embK C κ n (ans.A l j) * Fin.append ![1, c] d' j = 0 :=
        hA l
      rw [li_row_expand (fun j => embK C κ n (ans.A l j))] at this
      simp only [liRhs, liMat, map_neg]
      linear_combination this
    apply hyu
    apply (embK C κ n).injective
    rw [map_zero]
    have e1 : embK C κ n (yv ⬝ᵥ liRhs ans) = ∑ l, embK C κ n (yv l) * embK C κ n (liRhs ans l) := by
      simp [dotProduct, map_sum, map_mul]
    rw [e1]
    simp_rw [← hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ l, yv l * liMat ans l j = 0 := by
      have := congrFun hy0 j
      simpa [Matrix.vecMul, dotProduct] using this
    calc ∑ l, embK C κ n (yv l) * (embK C κ n (liMat ans l j) * x' j)
        = embK C κ n (∑ l, yv l * liMat ans l j) * x' j := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      _ = 0 := by rw [hj, map_zero, zero_mul]

/-- **`liFromParamK` meets the LimitedIntegrate contract** (`LiSpecK`) for a level whose
parametric driver meets `BelowSpecK`. -/
theorem liSpecK_of_below {n : ℕ} (T : TowerK K₀ n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (κ : K₀ →+* C) (rd : LvlK K₀ n → Option ℚ) (P : BelowP T)
    (hP : BelowSpecK T C κ P) :
    LiSpecK T C κ (fun f w => liFromParamK rd (P 0 2 ![f, -w])) :=
  fun f w => liFromParamK_spec T C κ rd P hP f w

/-- **The RDE from the parametric driver over `K₀`** (`rdeFromParam_spec`), any reader. -/
theorem rdeFromParamK_spec {n : ℕ} (T : TowerK K₀ n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (κ : K₀ →+* C) (rd : LvlK K₀ n → Option ℚ) (P : BelowP T)
    (hP : BelowSpecK T C κ P) (f g : LvlK K₀ n) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    match rdeFromParamK rd P f g with
    | .sol y => T.D y + f * y = g
    | .no => ¬ ∃ y : MO C n, y′ + embK C κ n f * y = embK C κ n g
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.HoldsK) →
        ¬ ∃ y : MO C n, y′ + embK C κ n f * y = embK C κ n g)
    | .err => True := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  unfold rdeFromParamK
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · trivial
  dsimp only
  obtain ⟨hchkM, hspan⟩ := hP f 1 ![g] ans qs hans
  have hcheck : ans.Check f ![g] :=
    (ParamRdeAns.check_map_iff (embK C κ n) (fun x => embK_D C κ T x) f ![g] ans).mp hchkM
  set Am : Matrix (Fin ans.s) (Fin ans.r) (LvlK K₀ n) := fun l j => ans.A l (Fin.natAdd 1 j)
  set u : Fin ans.s → LvlK K₀ n := fun l => -ans.A l 0
  have hsol := (solveSel_eq (Rat.castHom (LvlK K₀ n)) rd ans.s ans.r
    (Arr.ofMatrix Am) (Array.ofFn u)).trans (solveArr_eq ans.s ans.r (Arr.ofMatrix Am) (Array.ofFn u))
  rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
  have hspec := solve_spec ans.s ans.r Am u
  cases hs : solveSel (Rat.castHom (LvlK K₀ n)) rd ans.s ans.r (Arr.ofMatrix Am)
      (Array.ofFn u) with
  | inl x =>
    dsimp only
    have hconst : ∀ j, (Arr.toVec ans.r x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom (LvlK K₀ n)) rd ans.s ans.r _ _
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
    have hc : IsConstVec (![1] : Fin 1 → LvlK K₀ n) := by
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
    have hno : (∀ q ∈ qs, ¬ q.HoldsK) →
        ¬ ∃ z : MO C n, z′ + embK C κ n f * z = embK C κ n g := by
      intro hq
      rintro ⟨z, hz⟩
      obtain ⟨d, -, hA, -⟩ := hspan hq ![1] z
        (fun i => by
          rw [Subsingleton.elim i 0]
          show (1 : MO C n)′ = 0
          exact Derivation.map_one_eq_zero _)
        (by rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero, one_mul]; exact hz)
      have hrow : ∀ l, ∑ j, embK C κ n (Am l j) * d j = embK C κ n (u l) := by
        intro l
        have this : ∑ j : Fin (1 + ans.r), embK C κ n (ans.A l j) * Fin.append ![1] d j = 0 :=
          hA l
        erw [rde_row_expand (fun j => embK C κ n (ans.A l j))] at this
        simp only [Am, u, map_neg]
        linear_combination this
      apply hyu
      apply (embK C κ n).injective
      rw [map_zero]
      have e1 : embK C κ n (Arr.toVec ans.s y ⬝ᵥ u) =
          ∑ l, embK C κ n (Arr.toVec ans.s y l) * embK C κ n (u l) := by
        simp [dotProduct, map_sum, map_mul]
      rw [e1]
      simp_rw [← hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ l, Arr.toVec ans.s y l * Am l j = 0 := by
        have := congrFun hy0 j
        simpa [Matrix.vecMul, dotProduct] using this
      calc ∑ l, embK C κ n (Arr.toVec ans.s y l) * (embK C κ n (Am l j) * d j)
          = embK C κ n (∑ l, Arr.toVec ans.s y l * Am l j) * d j := by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        _ = 0 := by rw [hj, map_zero, zero_mul]
    split_ifs with hq0
    · exact hno (by simp [hq0])
    · exact ⟨hq0, hno⟩

end Risch.S2b
