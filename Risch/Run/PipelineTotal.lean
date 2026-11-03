import Risch.Run.PipeTotal
import Risch.Run.PipelineSpec

/-!
# The pipeline always answers on honest data (ADR 0005 P10c, row 1)

* `innerRowsX_map`, `ansRowsX_map`: the executable rows, mapped, **are** the model chain's rows.
-/

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k]

/-- **The executable inner rows, mapped, are the model chain's rows.** -/
theorem innerRowsX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) :
    (innerRowsX S D.r D.steps).map (fun w j => φ (w j)) = (D.toModel φ S qe' qd').rows := by
  have hcons := consRowsX_map φ hD D S qe' qd'
  unfold innerRowsX
  simp only [ChainEv.rows, PipeData.toModel] at hcons ⊢
  rw [List.map_append, toOut_rows_agree, ← hcons, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply]; erw [Fin.append_left, Fin.append_left]
  · simp only [Function.comp_apply]; erw [Fin.append_right, Fin.append_right]; simp; rfl

/-- Mapping commutes with the re-encoding of a row (generic in `M`). -/
theorem reenc_map (φ : K →+* k) {m M : ℕ} (L : List (Fin (m + M) → K)) :
    (L.map fun v => Fin.append (fun i => v (Fin.castAdd M i))
      (Fin.append (0 : Fin m → K) (fun j => v (Fin.natAdd m j)))).map (fun w j => φ (w j)) =
    (L.map fun w j => φ (w j)).map fun v => Fin.append (fun i => v (Fin.castAdd M i))
      (Fin.append (0 : Fin m → k) (fun j => v (Fin.natAdd m j))) := by
  simp only [List.map_map]
  refine List.map_congr_left fun u _ => ?_
  funext j
  simp only [Function.comp_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [Fin.append_left]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) b <;> simp [Fin.append_left, Fin.append_right]

/-- The link rows, mapped (generic). -/
theorem linkAns_map (φ : K →+* k) (m M : ℕ) :
    ((List.finRange m).map (fun i => Fin.append (-(Pi.single i (1 : K)))
      (Fin.append (Pi.single i 1) (0 : Fin M → K)))).map (fun w j => φ (w j)) =
    (List.finRange m).map (fun i => Fin.append (-(Pi.single i (1 : k)))
      (Fin.append (Pi.single i 1) (0 : Fin M → k))) := by
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  funext j
  simp only [Function.comp_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · by_cases h : a = i <;> simp [Fin.append_left, Pi.single_apply, h]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) b
    · by_cases h : a = i <;> simp [Fin.append_left, Fin.append_right, Pi.single_apply, h]
    · simp [Fin.append_right]

/-- **The executable answer rows, mapped, are the model chain's answer rows.** -/
theorem ansRowsX_map (φ : K →+* k) (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ} (D : PipeData K m)
    (S : LStateX K m) (qe' qd' : Fin m → k[X]) :
    (ansRowsX S D.r D.steps).map (fun w j => φ (w j)) = (D.toModel φ S qe' qd').ansRows := by
  have hin := innerRowsX_map φ hD D S qe' qd'
  unfold ansRowsX ChainEv.ansRows
  rw [List.map_append, linkAns_map, reenc_map, hin]
  rfl

end Risch.Run
