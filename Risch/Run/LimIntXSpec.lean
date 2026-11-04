import Risch.Run.LimIntX
import Risch.Run.ToRatSpec

/-!
# LimitedIntegrate on `Lvl n`: the solve output is constant (ADR 0005 P10c status 7, M-1)

* `solveArrQ_inl_mem`: `solveArrQ`'s solution lies in any subfield containing the right-hand
  side (it is built from it by `ℚ`-linear operations).
* `liSolve_const`: on a regular log tower, the LimitedIntegrate solve output is constant: the
  constraint matrix is constant (`paramAns_spec`'s `Check`, pulled back along `emb`), hence
  rational, hence read; so `solveSel` takes the `solveArrQ` branch.
* `limitedIntegrateX_sol`: a `sol` answer is a solution (`ParamRdeAns.sound`).

Statements as signed off (Appendix I v2 §7–§8).
-/

namespace Risch.Run

open Polynomial Risch.Rde Risch.Linear Matrix
open scoped Differential

/-- **`solveArrQ`'s solution lies in any subfield containing the right-hand side.** -/
theorem solveArrQ_inl_mem_aux {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) (ι : ℚ →+* K) :
    ∀ (m n : ℕ) (B : Array (Array ℚ)) (u : Array K), (∀ i, Arr.toVec m u i ∈ S) →
      ∀ (x : Array K), solveArrQ ι m n B u = .inl x → ∀ j, Arr.toVec n x j ∈ S
  | m, 0, B, u, hu, x, h, j => j.elim0
  | 0, n + 1, B, u, hu, x, h, j => by
    unfold solveArrQ at h
    cases h
    rw [Arr.toVec_ofFn]
    exact S.zero_mem
  | m + 1, n + 1, B, u, hu, x, h, j => by
    have hι : ∀ q : ℚ, ι q ∈ S := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
    unfold solveArrQ at h
    simp only at h
    split at h
    · split at h
      · rename_i x' hx'
        cases h
        rw [Arr.toVec_ofFn]
        refine Fin.cases S.zero_mem (fun j => ?_) j
        rw [Fin.cons_succ]
        exact solveArrQ_inl_mem_aux S ι (m + 1) n _ u hu x' hx' j
      · cases h
    · rename_i p _
      split at h
      · rename_i x' hx'
        cases h
        have hu' : ∀ i, Arr.toVec m (Array.ofFn fun i : Fin m =>
            Arr.toVec (m + 1) u (p.succAbove i) -
              ι (Arr.toVec m (Array.ofFn fun i : Fin m =>
                Arr.toMatrix (m + 1) (n + 1) B (p.succAbove i) 0 /
                  Arr.toMatrix (m + 1) (n + 1) B p 0) i) * Arr.toVec (m + 1) u p) i ∈ S := by
          intro i
          rw [Arr.toVec_ofFn]
          exact S.sub_mem (hu _) (S.mul_mem (hι _) (hu _))
        have ih := solveArrQ_inl_mem_aux S ι m n _ _ hu' x' hx'
        rw [Arr.toVec_ofFn]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero]
          refine S.div_mem (S.sub_mem (hu p) (S.sum_mem fun j _ => S.mul_mem (hι _) (ih j)))
            (hι _)
        · rw [Fin.cons_succ]
          exact ih j
      · cases h

/-- **`solveArrQ`'s solution lies in `S`** (Appendix I v2, signed off; binder names as signed off,
v0.5 review L-2). -/
theorem solveArrQ_inl_mem {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) (ι : ℚ →+* K)
    (m n : ℕ) (B : Array (Array ℚ)) (u : Array K) (hu : ∀ i, Arr.toVec m u i ∈ S)
    (x : Array K) (h : solveArrQ ι m n B u = .inl x) : ∀ j, Arr.toVec n x j ∈ S :=
  solveArrQ_inl_mem_aux S ι m n B u hu x h

/-- `mapM` in `Option` when every entry has a value. -/
theorem List.mapM_option_eq_some {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      List.mapM_option_eq_some f g l fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

theorem Array.mapM_option_eq_some {α β : Type*} (f : α → Option β) (g : α → β) (xs : Array α)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  rw [Array.mapM_eq_mapM_toList,
    List.mapM_option_eq_some f g xs.toList fun x hx => h x (Array.mem_toList_iff.mp hx)]
  exact congrArg some (Array.ext' (by simp))

/-- **`Check` on `Lvl n`** (from `paramAns_spec` in the model over `AlgebraicClosure ℚ`, pulled
back along the injective `emb`). -/
theorem paramAns_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    {M : ℕ} (g : Fin M → Lvl n) (ans : ParamRdeAns (Lvl n) M) (hans : paramAns T g = some ans) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ans.Check 0 g := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO (AlgebraicClosure ℚ) n) := ⟨MD (AlgebraicClosure ℚ) T⟩
  have hspec := (paramAns_spec T hT hreg (AlgebraicClosure ℚ) g ans hans).1
  rw [← ParamRdeAns.check_map_iff (emb (AlgebraicClosure ℚ) n)
    (fun x => emb_D (AlgebraicClosure ℚ) T x), map_zero]
  exact hspec

/-- **The LI solve output is constant** (M-1; Appendix I v2 §7, signed off). -/
theorem liSolve_const {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) (ans : ParamRdeAns (Lvl n) 2) (hans : paramAns T ![f, -w] = some ans)
    (x : Array (Lvl n))
    (hx : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans))
      (Array.ofFn (liRhs ans)) = .inl x) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∀ j, Arr.toVec (1 + ans.r) x j ∈ Constants (Lvl n) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hcheck := paramAns_check T hT hreg ![f, -w] ans hans
  have hA : ∀ l j, ans.A l j ∈ Constants (Lvl n) := hcheck.1
  -- every entry is a rational, read by `lvlToRat`
  have hread : ∀ l j, lvlToRat n (ans.A l j) = some ((lvlToRat n (ans.A l j)).getD 0) := by
    intro l j
    obtain ⟨q, hq⟩ := hreg _ (hA l j)
    rw [hq, lvlToRat_ratCast]
    rfl
  let g : Lvl n → ℚ := fun a => (lvlToRat n a).getD 0
  have hmap : (Arr.ofMatrix (liMat ans)).mapM (fun row => row.mapM (ToRat.toRat? (K := Lvl n))) =
      some ((Arr.ofMatrix (liMat ans)).map fun row => row.map g) := by
    refine Array.mapM_option_eq_some _ _ _ fun row hrow => ?_
    refine Array.mapM_option_eq_some _ _ _ fun a ha => ?_
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hrow
    obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp ha
    exact hread i (liCol j)
  have hok : ratWitnessOk (Rat.castHom (Lvl n)) ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans))
      ((Arr.ofMatrix (liMat ans)).map fun row => row.map g) = true := by
    unfold ratWitnessOk
    refine decide_eq_true fun i j => ?_
    simp only [Arr.ofMatrix, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn,
      i.2, j.2, dite_true, Option.map_some, Option.getD_some, eq_ratCast]
    exact (lvlToRat_sound n _ _ (hread i (liCol j))).symm
  unfold solveSel at hx
  rw [hmap] at hx
  simp only [hok, ite_true] at hx
  refine solveArrQ_inl_mem (Constants (Lvl n)) _ _ _ _ _ (fun l => ?_) x hx
  rw [Arr.toVec_ofFn]
  exact (Constants (Lvl n)).neg_mem (hA l 0)

/-- **LimitedIntegrate's `sol` is a solution** (Appendix I v2 §8, signed off): `ParamRdeAns.sound`
with `IsConstVec` from `liSolve_const` (M-1). -/
theorem limitedIntegrateX_sol {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w b c : Lvl n) (h : limitedIntegrateX T f w = .sol b c) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    c′ = 0 ∧ f = b′ + c * w := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  unfold limitedIntegrateX at h
  cases hans : paramAns T ![f, -w] with
  | none => rw [hans] at h; cases h
  | some ans =>
    rw [hans] at h
    simp only at h
    cases hs : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
        (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | inr y => rw [hs] at h; cases h
    | inl x =>
      rw [hs] at h
      simp only [LIAnswer.sol.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hconst := liSolve_const T hT hreg f w ans hans x hs
      have hcheck := paramAns_check T hT hreg ![f, -w] ans hans
      have hsol := (solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r)
        (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
        (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
      rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
      have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
      rw [← hsol] at hspec
      simp only [Sum.map_inl] at hspec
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
      rw [hsound]
      ring

end Risch.Run
