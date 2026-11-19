import Risch.Const.StatementsK
import Risch.Run.ParamAnsTotal
import Risch.Run.LimIntXSpec

/-!
# ADR 0039 M2: limited integration over `K₀` (an untrusted parameter; the lead, 2026-11-18)

`paramAns` and `limitedIntegrateX` are signed off (ADR 0005 Appendix H v5), so trigger 4 forbids
generalizing them in place (ADR 0039 §14.1's plan). The lead (2026-11-18): K₀ copies beside, as
untrusted parameter implementations whose `RunParamsK.Sound`/`Total` fields (`LI_no`,
`LI_ne_fail`, `LI_sol_ok`) are proved. `paramAnsK` is `paramAns` over `TowerK K₀` without the
O4 re-encoding (`reduceX` reads rational entries; speed only); `limitedIntegrateXK` solves with
`solveArr` (today's `solveSel` takes the rational fast path when entries read as rationals, the
same answer, `solveSel_eq`).
-/

namespace Risch.S2

open Risch Risch.Run Risch.Rde Risch.Linear Polynomial Matrix
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-- **`solveArr`'s solution lies in any subfield containing the matrix and the right-hand side**
(`solveArrQ_inl_mem` for a matrix over `K`). -/
theorem solveArr_inl_mem {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) :
    ∀ (m n : ℕ) (A : Array (Array K)) (u : Array K),
      (∀ i j, Arr.toMatrix m n A i j ∈ S) → (∀ i, Arr.toVec m u i ∈ S) →
      ∀ (x : Array K), solveArr m n A u = .inl x → ∀ j, Arr.toVec n x j ∈ S
  | m, 0, A, u, hA, hu, x, h, j => j.elim0
  | 0, n + 1, A, u, hA, hu, x, h, j => by
    unfold solveArr at h
    cases h
    rw [Arr.toVec_ofFn]
    exact S.zero_mem
  | m + 1, n + 1, A, u, hA, hu, x, h, j => by
    unfold solveArr at h
    simp only at h
    split at h
    · split at h
      · rename_i x' hx'
        cases h
        rw [Arr.toVec_ofFn]
        refine Fin.cases S.zero_mem (fun j => ?_) j
        rw [Fin.cons_succ]
        refine solveArr_inl_mem S (m + 1) n _ u (fun i j => ?_) hu x' hx' j
        rw [Arr.toMatrix_ofMatrix]
        exact hA i j.succ
      · cases h
    · rename_i p _
      split at h
      · rename_i x' hx'
        cases h
        have hc : ∀ i : Fin m, Arr.toVec m (Array.ofFn fun i : Fin m =>
            Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 /
              Arr.toMatrix (m + 1) (n + 1) A p 0) i ∈ S := fun i => by
          rw [Arr.toVec_ofFn]
          exact S.div_mem (hA _ _) (hA _ _)
        have hA' : ∀ i j, Arr.toMatrix m n (Arr.ofMatrix fun i j =>
            Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) j.succ -
              Arr.toVec m (Array.ofFn fun i : Fin m =>
                Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 /
                  Arr.toMatrix (m + 1) (n + 1) A p 0) i *
              Arr.toMatrix (m + 1) (n + 1) A p j.succ) i j ∈ S := fun i j => by
          rw [Arr.toMatrix_ofMatrix]
          exact S.sub_mem (hA _ _) (S.mul_mem (hc i) (hA _ _))
        have hu' : ∀ i, Arr.toVec m (Array.ofFn fun i : Fin m =>
            Arr.toVec (m + 1) u (p.succAbove i) -
              Arr.toVec m (Array.ofFn fun i : Fin m =>
                Arr.toMatrix (m + 1) (n + 1) A (p.succAbove i) 0 /
                  Arr.toMatrix (m + 1) (n + 1) A p 0) i * Arr.toVec (m + 1) u p) i ∈ S := by
          intro i
          rw [Arr.toVec_ofFn]
          exact S.sub_mem (hu _) (S.mul_mem (hc i) (hu _))
        have ih := solveArr_inl_mem S m n _ _ hA' hu' x' hx'
        rw [Arr.toVec_ofFn]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero]
          exact S.div_mem (S.sub_mem (hu p) (S.sum_mem fun j _ => S.mul_mem (hA _ _) (ih j)))
            (hA _ _)
        · rw [Fin.cons_succ]
          exact ih j
      · cases h

section Defs

attribute [local instance] dumToRat

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **The level-below answer over `K₀`** (`paramAns` re-typed, without `reduceX`). -/
def paramAnsK : {n : ℕ} → (T : TowerK K₀ n) → {M : ℕ} → (g : Fin M → LvlK K₀ n) →
    Option (ParamRdeAns (LvlK K₀ n) M)
  | 0, .base, _, g =>
    letI : Differential K₀ := ⟨0⟩
    pipeline (K := K₀) 1 (fun _ y => some (constFieldAns 0 y)) g
  | _, .snoc T (.log u _), _, g =>
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    pipeline (T.D u / u) (fun _ y => paramAnsK T y) g
  | _, .snoc _ (.exp _), _, _ => none

/-- **LimitedIntegrate over `K₀`** (`limitedIntegrateX` re-typed, with `solveArr`). -/
def limitedIntegrateXK {n : ℕ} (T : TowerK K₀ n) (f w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  match paramAnsK T ![f, -w] with
  | none => .fail
  | some ans =>
    match solveArr ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | .inl x =>
      let xv := Arr.toVec (1 + ans.r) x
      .sol (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j) (xv (Fin.castAdd ans.r 0))
    | .inr _ => .no

end Defs

section Spec

attribute [local instance] dumToRat

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **Row 7 over `K₀`** (`paramAns_spec`): on a log tower regular over `K₀`, an answer, mapped to
the model by `embK`, passes `Check` and spans the model's solutions. -/
theorem paramAnsK_spec : {n : ℕ} → (T : TowerK K₀ n) → T.IsLogTower → IsRegularTowerK T →
    (C : Type u) → [Field C] → [IsAlgClosed C] → [CharZero C] → (κ : K₀ →+* C) → {M : ℕ} →
    (g : Fin M → LvlK K₀ n) → (ans : ParamRdeAns (LvlK K₀ n) M) → paramAnsK T g = some ans →
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    (ParamRdeAns.map (embK C κ n) ans).Check 0 (fun i => embK C κ n (g i)) ∧
      (ParamRdeAns.map (embK C κ n) ans).Spans 0 (fun i => embK C κ n (g i))
  | 0, .base, _, _, C, _, _, _, κ, M, g, ans, hans => by
    classical
    let _ : Differential K₀ := ⟨0⟩
    let _ : Differential C := ⟨0⟩
    have hD : ∀ x : K₀, κ x′ = (κ x)′ := fun _ => (map_zero κ).trans rfl
    have hη₀ : ∀ v : C, v′ ≠ κ 1 := fun v h => by
      rw [map_one] at h; exact zero_ne_one h
    have hnc : ModelNoNewConstants (Polynomial.C (κ 1)) := by
      intro y hy
      rw [RatFunc.algebraMap_C, map_one, map_one] at hy
      exact MOK_constants C κ TowerK.base IsRegularTowerK.base y hy
    have horacle : ∀ M' (y : Fin M' → K₀) a, some (constFieldAns 0 y) = some a →
        (ParamRdeAns.map κ a).Spans 0 (fun l => κ (y l)) := by
      intro M' y a ha
      cases Option.some.inj ha
      rw [constFieldAns_map, map_zero]
      exact (constFieldAns_spec (fun _ => rfl) _ _).2
    have := pipeline_spec κ hD 1 hη₀ hnc (fun _ y => some (constFieldAns 0 y)) horacle g ans hans
    have e : (RatFunc.C (κ 1) : RatFunc C) = 1 := by rw [map_one, map_one]
    rw [e] at this
    exact this
  | n + 1, .snoc T (.log u hu), hT, hreg, C, _, _, _, κ, M, g, ans, hans => by
    classical
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    have hD : ∀ x : LvlK K₀ n, embK C κ n x′ = (embK C κ n x)′ := fun x => embK_D C κ T x
    have horacle : ∀ M' (y : Fin M' → LvlK K₀ n) a, paramAnsK T y = some a →
        (ParamRdeAns.map (embK C κ n) a).Spans 0 (fun l => embK C κ n (y l)) :=
      fun M' y a ha => (paramAnsK_spec T hT hreg.of_snoc C κ y a ha).2
    exact pipeline_spec (embK C κ n) hD (T.D u / u) (MOK_log_not_deriv C κ hreg)
      (MOK_log_noNewConstants C κ hreg) (fun _ y => paramAnsK T y) horacle g ans hans
  | _, .snoc _ (.exp _), hT, _, _, _, _, _, _, _, _, _, _ => hT.elim

/-- **`Check` on the level** (from `paramAnsK_spec` in the model over `AlgebraicClosure K₀`,
pulled back along the injective `embK`). -/
theorem paramAnsK_check {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T)
    {M : ℕ} (g : Fin M → LvlK K₀ n) (ans : ParamRdeAns (LvlK K₀ n) M)
    (hans : paramAnsK T g = some ans) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    ans.Check 0 g := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let C := AlgebraicClosure K₀
  let κ : K₀ →+* C := algebraMap K₀ C
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  have hspec := (paramAnsK_spec T hT hreg C κ g ans hans).1
  rw [← ParamRdeAns.check_map_iff (embK C κ n) (fun x => embK_D C κ T x), map_zero]
  exact hspec

/-- **The level-below answer always exists** over `K₀` (`paramAns_isSome`). -/
theorem paramAnsK_isSome : {n : ℕ} → (T : TowerK K₀ n) → T.IsLogTower → IsRegularTowerK T →
    {M : ℕ} → (g : Fin M → LvlK K₀ n) → (paramAnsK T g).isSome
  | 0, .base, _, _, M, g => by
    classical
    let _ : Differential K₀ := ⟨0⟩
    let C := AlgebraicClosure K₀
    let κ : K₀ →+* C := algebraMap K₀ C
    let _ : Differential C := ⟨0⟩
    have hD : ∀ x : K₀, κ x′ = (κ x)′ := fun _ => (map_zero κ).trans rfl
    have hη₀ : ∀ v : C, v′ ≠ κ 1 := fun v h => by
      rw [map_one] at h; exact zero_ne_one h
    have hnc : ModelNoNewConstants (Polynomial.C (κ 1)) := by
      intro y hy
      rw [RatFunc.algebraMap_C, map_one, map_one] at hy
      exact MOK_constants C κ TowerK.base IsRegularTowerK.base y hy
    have hsome : ∀ M' (y : Fin M' → K₀), ∃ a, (some (constFieldAns 0 y) : Option _) = some a ∧
        ansCheckX 0 y a = true := fun M' y =>
      ⟨_, rfl, (ansCheckX_iff _ _ _).mpr (constFieldAns_spec (fun _ => rfl) 0 y).1⟩
    have horacle : ∀ M' (y : Fin M' → K₀) a, some (constFieldAns 0 y) = some a →
        (ParamRdeAns.map κ a).Spans 0 (fun l => κ (y l)) := by
      intro M' y a ha
      cases Option.some.inj ha
      rw [constFieldAns_map, map_zero]
      exact (constFieldAns_spec (fun _ => rfl) _ _).2
    exact pipeline_isSome κ hD 1 hη₀ hnc _ hsome horacle g
  | n + 1, .snoc T (.log u hu), hT, hreg, M, g => by
    classical
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    let C := AlgebraicClosure K₀
    let κ : K₀ →+* C := algebraMap K₀ C
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    have hT' : T.IsLogTower := hT
    have hreg' : IsRegularTowerK T := hreg.of_snoc
    have hsome : ∀ M' (y : Fin M' → LvlK K₀ n), ∃ a, paramAnsK T y = some a ∧
        ansCheckX 0 y a = true := fun M' y => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (paramAnsK_isSome T hT' hreg' y)
      exact ⟨a, ha, (ansCheckX_iff _ _ _).mpr (paramAnsK_check T hT' hreg' y a ha)⟩
    have horacle : ∀ M' (y : Fin M' → LvlK K₀ n) a, paramAnsK T y = some a →
        (ParamRdeAns.map (embK C κ n) a).Spans 0 (fun l => embK C κ n (y l)) :=
      fun M' y a ha => (paramAnsK_spec T hT' hreg' C κ y a ha).2
    have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    exact pipeline_isSome (embK C κ n) (fun x => embK_D C κ T x) (T.D u / u)
      (MOK_log_not_deriv C κ hreg) (MOK_log_noNewConstants C κ hreg) _ hsome horacle g
  | _, .snoc _ (.exp _), hT, _, _, _ => absurd hT id

/-- **LimitedIntegrate over `K₀` never fails** on a regular log tower (`LI_ne_fail`). -/
theorem limitedIntegrateXK_ne_fail {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (f w : LvlK K₀ n) : limitedIntegrateXK T f w ≠ .fail := by
  obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp (paramAnsK_isSome T hT hreg ![f, -w])
  unfold limitedIntegrateXK
  rw [hans]
  simp only
  split <;> exact fun e => nomatch e

/-- **The `no` exit is sound in every model** (`limitedIntegrateX_no` over `K₀`). -/
theorem limitedIntegrateXK_no {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (f w : LvlK K₀ n) (h : limitedIntegrateXK T f w = .no)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n f = b′ + c * embK C κ n w := by
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  rintro ⟨b, c, hc, hf⟩
  unfold limitedIntegrateXK at h
  cases hans : paramAnsK T ![f, -w] with
  | none => rw [hans] at h; cases h
  | some ans =>
    rw [hans] at h
    simp only at h
    cases hs : solveArr ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | inl x => rw [hs] at h; cases h
    | inr y =>
      have hsol := solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))
      rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
      have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
      rw [← hsol] at hspec
      simp only [Sum.map_inr] at hspec
      obtain ⟨hy0, hyu⟩ := hspec
      set yv := Arr.toVec ans.s y
      have hspan := (paramAnsK_spec T hT hreg C κ ![f, -w] ans hans).2
      obtain ⟨d, -, hA, -⟩ := hspan ![1, c] b
        (fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · show (1 : MO C n)′ = 0; exact Derivation.map_one_eq_zero _
          · have : i = 0 := Subsingleton.elim _ _
            subst this; exact hc)
        (by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, zero_mul, add_zero]
          rw [hf]; ring_nf)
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
        simpa [vecMul, dotProduct] using this
      calc ∑ l, embK C κ n (yv l) * (embK C κ n (liMat ans l j) * x' j)
          = embK C κ n (∑ l, yv l * liMat ans l j) * x' j := by
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
        _ = 0 := by rw [hj, map_zero, zero_mul]

/-- **LimitedIntegrate's `sol` over `K₀` is a solution** (`limitedIntegrateX_sol`; the solve
output is constant by `solveArr_inl_mem` in the constants, the answer's matrix being constant by
`Check`). -/
theorem limitedIntegrateXK_sol {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (f w b c : LvlK K₀ n) (h : limitedIntegrateXK T f w = .sol b c) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    c′ = 0 ∧ f = b′ + c * w := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  unfold limitedIntegrateXK at h
  cases hans : paramAnsK T ![f, -w] with
  | none => rw [hans] at h; cases h
  | some ans =>
    rw [hans] at h
    simp only at h
    cases hs : solveArr ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
    | inr y => rw [hs] at h; cases h
    | inl x =>
      rw [hs] at h
      simp only [LIAnswer.sol.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcheck := paramAnsK_check T hT hreg ![f, -w] ans hans
      have hAc : ∀ l j, ans.A l j ∈ Constants (LvlK K₀ n) := hcheck.1
      have hconst : ∀ j, Arr.toVec (1 + ans.r) x j ∈ Constants (LvlK K₀ n) :=
        solveArr_inl_mem (Constants (LvlK K₀ n)) _ _ _ _
          (fun l j => by rw [Arr.toMatrix_ofMatrix]; exact hAc _ _)
          (fun l => by rw [Arr.toVec_ofFn]; exact (Constants (LvlK K₀ n)).neg_mem (hAc l 0)) x hs
      have hsol := solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))
      rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
      have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
      rw [← hsol] at hspec
      simp only [Sum.map_inl] at hspec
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
      rw [hsound]
      ring

/-! ## The `Sound` and `Total` fields, in their exact shapes -/

/-- **`Sound.LI_no` for `limitedIntegrateXK`:** its `no` holds in every realization over `K₀`. -/
theorem limitedIntegrateXK_LI_no {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) (hT : T.IsLogTower)
    (hreg : IsRegularTowerK T) (h : limitedIntegrateXK T lc w = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK T C L) : ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w :=
  LI_no_transfer hreg ρ lc w (limitedIntegrateXK_no T hT hreg lc w h C ρ.κ)

/-- **`Total.LI_ne_fail` for `limitedIntegrateXK`.** -/
theorem limitedIntegrateXK_LI_ne_fail {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (lc : LvlK K₀ n) (hT : (T.snoc (.log u hu)).IsLogTower)
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    limitedIntegrateXK T lc (T.D u / u) ≠ .fail :=
  limitedIntegrateXK_ne_fail T hT hreg.of_snoc lc _

/-- **`Total.LI_sol_ok` for `limitedIntegrateXK`:** its `sol` passes `ippCheckX`. -/
theorem limitedIntegrateXK_LI_sol_ok {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (p : Poly (LvlK K₀ n)) (b c : LvlK K₀ n) (hT : (T.snoc (.log u hu)).IsLogTower)
    (hreg : IsRegularTowerK (T.snoc (.log u hu)))
    (h : limitedIntegrateXK T p.leadingCoeff (T.D u / u) = .sol b c) :
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  obtain ⟨hc, he⟩ := limitedIntegrateXK_sol T hT hreg.of_snoc _ _ b c h
  simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨he, hc⟩

end Spec

end Risch.S2
