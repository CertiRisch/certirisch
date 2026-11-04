import Risch.Run.PipelineTotal
import Risch.Run.LimIntXSpec
import Risch.Run.IppTotal

/-!
# Totality of the level-below answer and of LimitedIntegrate (ADR 0005 P10c, rows 1, 2, 4)

* `paramAns_isSome` (signed off, Appendix H v5): by induction on the tower, from
  `pipeline_isSome` with the model `MO C n` over `C = AlgebraicClosure ℚ`.
* `limitedIntegrateX_ne_fail`, `ippLoop_ne_err` (Appendix I v2 §8, signed off).
-/

universe u

namespace Risch.Run

open Polynomial Risch.Rde
open scoped Differential

/-- **The level-below answer always exists** (Appendix H v5, signed off). -/
theorem paramAns_isSome_aux : {n : ℕ} → (T : Tower n) → T.IsLogTower → IsRegularTower T →
    {M : ℕ} → (g : Fin M → Lvl n) → (paramAns T g).isSome
  | 0, .base, _, _, M, g => by
    classical
    let _ : Differential ℚ := ⟨0⟩
    let C := AlgebraicClosure ℚ
    let _ : Differential C := ⟨0⟩
    have hD : ∀ x : ℚ, algebraMap ℚ C x′ = (algebraMap ℚ C x)′ := fun _ =>
      (map_zero (algebraMap ℚ C)).trans rfl
    have hη₀ : ∀ v : C, v′ ≠ algebraMap ℚ C 1 := fun v h => by
      rw [map_one] at h; exact zero_ne_one h
    have hnc : ModelNoNewConstants (Polynomial.C (algebraMap ℚ C 1)) := by
      intro y hy
      rw [RatFunc.algebraMap_C, map_one, map_one] at hy
      exact MO_constants C Tower.base IsRegularTower.base y hy
    have hsome : ∀ M' (y : Fin M' → ℚ), ∃ a, (some (constFieldAns 0 y) : Option _) = some a ∧
        ansCheckX 0 y a = true := fun M' y =>
      ⟨_, rfl, (ansCheckX_iff _ _ _).mpr (constFieldAns_spec (fun _ => rfl) 0 y).1⟩
    have horacle : ∀ M' (y : Fin M' → ℚ) a, some (constFieldAns 0 y) = some a →
        (ParamRdeAns.map (algebraMap ℚ C) a).Spans 0 (fun l => algebraMap ℚ C (y l)) := by
      intro M' y a ha
      cases Option.some.inj ha
      rw [constFieldAns_map, map_zero]
      exact (constFieldAns_spec (fun _ => rfl) _ _).2
    show ((pipeline (K := ℚ) 1 (fun _ y => some (constFieldAns 0 y)) g).map (reduceX g)).isSome
    exact (Option.isSome_map (f := reduceX g)).trans
      (pipeline_isSome (algebraMap ℚ C) hD 1 hη₀ hnc _ hsome horacle g)
  | n + 1, .snoc T (.log u hu), hT, hreg, M, g => by
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let C := AlgebraicClosure ℚ
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have hT' : T.IsLogTower := hT
    have hreg' : IsRegularTower T := IsRegularTower.of_snoc hreg
    have hsome : ∀ M' (y : Fin M' → Lvl n), ∃ a, paramAns T y = some a ∧
        ansCheckX 0 y a = true := fun M' y => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (paramAns_isSome_aux T hT' hreg' y)
      exact ⟨a, ha, (ansCheckX_iff _ _ _).mpr (paramAns_check T hT' hreg' y a ha)⟩
    have horacle : ∀ M' (y : Fin M' → Lvl n) a, paramAns T y = some a →
        (ParamRdeAns.map (emb C n) a).Spans 0 (fun l => emb C n (y l)) := fun M' y a ha => by
      exact (paramAns_spec T hT' hreg' C y a ha).2
    have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    show ((pipeline (T.D u / u) (fun _ y => paramAns T y) g).map (reduceX g)).isSome
    exact (Option.isSome_map (f := reduceX g)).trans
      (pipeline_isSome (emb C n) (fun x => emb_D C T x) (T.D u / u)
        (MO_log_not_deriv hreg C) (MO_log_noNewConstants hreg C) _ hsome horacle g)
  | _, .snoc _ (.exp _), hT, _, _, _ => absurd hT id

/-- **The level-below answer always exists on regular log towers** (Appendix H v5, signed off;
binder names as signed off, v0.5 review L-2). -/
theorem paramAns_isSome {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    {M : ℕ} (g : Fin M → Lvl n) : (paramAns T g).isSome :=
  paramAns_isSome_aux T hT hreg g

variable {n : ℕ}

/-- **LimitedIntegrate never fails** (Appendix I v2 §8, signed off). -/
theorem limitedIntegrateX_ne_fail (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) : limitedIntegrateX T f w ≠ .fail := by
  rw [Ne, limitedIntegrateX_fail]
  exact Option.isSome_iff_ne_none.mp (paramAns_isSome T hT hreg _)

/-- **The IPP loop never fails** (Appendix I v2 §8, signed off). -/
theorem ippLoop_ne_err (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T) (u : Lvl n)
    (p : Poly (Lvl n)) (acc : Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ippLoop (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (p.natDegree + 1) p acc
      ≠ .err := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  exact ippLoop_ne_err_of _ _ (fun a => limitedIntegrateX_ne_fail T hT hreg a _)
    (fun a b c h => limitedIntegrateX_sol T hT hreg a _ b c h) (p.natDegree + 1) p acc
    (Nat.lt_succ_self _)

end Risch.Run
