import Risch.P11b.Exec
import Risch.P11b.Spec.CoreFinal

/-!
# P11b: the executable final states of `coreG` agree with their models

* `constRowsX_agree`: the array-based ConstantSystem rows, mapped, are the model's.
* `zeroStateX_agree`: `zeroStateX` is `zeroStateM`.
* `noCancel1G_agree`: `noCancel1G` is `nc1StateM` (the fold over `N, …, 0` is `nc1Loop`).
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [Differential K]
  {L : Type*} [Field L] [Differential L] [DecidableEq L]

open Classical in
/-- The array-based ConstantSystem rows, mapped, are the model's (as in `liouInitX_agree`). -/
theorem constRowsX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ}
    (E : List (Risch.Linear.Eqn K m)) :
    ((Risch.Linear.constantSystemArr m (E.map fun e => (Array.ofFn e.1, e.2))).map
        fun e => Risch.Linear.Arr.toVec m e.1).map (fun v j => φ (v j)) =
      (Risch.Linear.constantSystem (E.map fun e => (fun j => φ (e.1 j), φ e.2))).map
        Prod.fst := by
  have hrows : (Risch.Linear.constantSystemArr m (E.map fun e =>
      (Array.ofFn e.1, e.2))).map (fun e => Risch.Linear.Arr.toVec m e.1) =
      (Risch.Linear.constantSystem E).map Prod.fst := by
    have := Risch.Linear.constantSystemArr_eq m (E.map fun e => (Array.ofFn e.1, e.2))
    rw [List.map_map] at this
    simp only [Function.comp_def, Risch.Linear.Arr.toVec_ofFn] at this
    rw [List.map_id'] at this
    rw [← this, List.map_map]
    rfl
  have hcs := @constantSystem_map K _ L _ _ _ _ (fun a b => Classical.propDecidable (a = b)) φ hD _ E
  rw [hrows, List.map_map]
  convert congrArg (List.map Prod.fst) hcs using 1
  · rw [List.map_map]; rfl
  · congr 2; exact Subsingleton.elim _ _

theorem coeffEqs_map (φ : K →+* L) {m : ℕ} (q : Fin m → Poly K) :
    ((List.range (maxDeg q + 1)).map fun e => ((fun i => (q i).coeff e, 0) :
        Risch.Linear.Eqn K m)).map (fun e => (fun j => φ (e.1 j), φ e.2)) =
      coeffEqs (fun i => pm φ (q i)) := by
  simp only [coeffEqs, maxDeg, List.map_map, natDegree_pm]
  refine List.map_congr_left fun j _ => ?_
  simp [coeff_pm]

/-- **`zeroStateX` agrees with `zeroStateM`.** -/
theorem zeroStateX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (q : Fin m → Poly K) :
    (zeroStateX q).toModel φ = zeroStateM (fun i => pm φ (q i)) := by
  simp only [zeroStateX, LStateX.toModel, zeroStateM, coeffRowsM]
  congr 1
  · funext l; simp [CompPoly.CPolynomial.toPoly_zero]
  · funext l; simp [CompPoly.CPolynomial.toPoly_zero]
  · rw [constRowsX_agree φ hD, coeffEqs_map]
    congr!

/-- The executable NoCancel1 step. -/
def nc1StepX (η b : Poly K) {m : ℕ} (hq : (Fin m → Poly K) × (Fin m → Poly K)) (n : ℕ) :
    (Fin m → Poly K) × (Fin m → Poly K) :=
  let s : Fin m → Poly K := fun i =>
    CompPoly.CPolynomial.C ((hq.2 i).coeff (n + b.natDegree) / b.leadingCoeff) *
      CompPoly.CPolynomial.X ^ n
  (fun i => hq.1 i + s i, fun i => hq.2 i - (Poly.polyDM η (s i) + b * s i))

theorem nc1StepX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η b : Poly K) {m : ℕ}
    (hq : (Fin m → Poly K) × (Fin m → Poly K)) (n : ℕ) :
    ((fun i => pm φ ((nc1StepX η b hq n).1 i)), (fun i => pm φ ((nc1StepX η b hq n).2 i))) =
      nc1Step (pm φ η) (pm φ b) ((fun i => pm φ (hq.1 i)), (fun i => pm φ (hq.2 i))) n := by
  simp only [nc1StepX, nc1Step, Prod.mk.injEq]
  constructor
  · funext i; simp [coeff_pm, natDegree_pm, leadingCoeff_pm]
  · funext i; simp [coeff_pm, natDegree_pm, leadingCoeff_pm, pm_polyDM φ hD]

theorem foldl_nc1_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η b : Poly K) {m : ℕ} :
    ∀ (n : ℕ) (hq : (Fin m → Poly K) × (Fin m → Poly K)),
      (let r := ((List.range n).reverse).foldl (nc1StepX η b) hq
       ((fun i => pm φ (r.1 i)), (fun i => pm φ (r.2 i)))) =
        nc1Loop (pm φ η) (pm φ b) n ((fun i => pm φ (hq.1 i)), (fun i => pm φ (hq.2 i)))
  | 0, hq => rfl
  | n + 1, hq => by
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.foldl_cons, nc1Loop]
    rw [← nc1StepX_agree φ hD]
    exact foldl_nc1_agree φ hD η b n _

/-- **`noCancel1G` agrees with `nc1StateM`.** -/
theorem noCancel1G_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η b : Poly K) {m : ℕ} (N : ℕ)
    (q : Fin m → Poly K) :
    (noCancel1G η b N q).toModel φ = nc1StateM (pm φ η) (pm φ b) N (fun i => pm φ (q i)) := by
  have hf := foldl_nc1_agree φ hD η b (N + 1) (0, q)
  simp only [Pi.zero_apply, pm_zero] at hf
  have h0 : (fun _ : Fin m => (0 : L[X])) = 0 := rfl
  rw [h0] at hf
  simp only [noCancel1G, LStateX.toModel, nc1StateM, coeffRowsM]
  have hstep : (fun (hq : (Fin m → Poly K) × (Fin m → Poly K)) (n : ℕ) =>
      ((fun i => hq.1 i + CompPoly.CPolynomial.C ((hq.2 i).coeff (n + b.natDegree) /
          b.leadingCoeff) * CompPoly.CPolynomial.X ^ n),
        (fun i => hq.2 i - (Poly.polyDM η (CompPoly.CPolynomial.C ((hq.2 i).coeff
          (n + b.natDegree) / b.leadingCoeff) * CompPoly.CPolynomial.X ^ n) +
          b * (CompPoly.CPolynomial.C ((hq.2 i).coeff (n + b.natDegree) / b.leadingCoeff) *
            CompPoly.CPolynomial.X ^ n))))) = nc1StepX η b := rfl
  rw [hstep]
  rw [← hf]
  congr 1
  · funext l; simp [CompPoly.CPolynomial.toPoly_zero]
  · rw [constRowsX_agree φ hD, coeffEqs_map]
    congr!
