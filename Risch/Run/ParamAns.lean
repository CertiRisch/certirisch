import Risch.Run.PipelineSpec
import Risch.Run.Reduce
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Invariance

/-!
# The executable level-below answer `paramAns` and row 7 on `Lvl` (ADR 0005 P10b)

* `paramAns T g`: the P9 pipeline (`pipeline`) on `Lvl n`, with `paramAns` of the prefix as
  its oracle; at the base (`ℚ(x)`, `Dℚ = 0`, `η₀ = 1`) the oracle is `constFieldAns 0`. Exp steps
  are not handled (`none`, P11). `none` is the failure channel (review H-1).
* The per-level instantiation lemmas (review L-3): `MO_log_not_deriv`, `MO_log_noNewConstants`,
  `MO_exp_noNewConstants`, `MO_constantsAlgClosed`.
* `paramAns_spec` (row 7, conditional on success): by induction on the tower from
  `pipeline_spec`.
-/

universe u

namespace Risch.Run

open Polynomial Risch.Rde CompPoly
open scoped Differential

/-- **The executable level-below answer** (signed off, Appendix H v5). Each pipeline answer is
re-encoded by the kernel of its constant matrix (O4, `reduceX`; `reduceX_spec`). -/
def paramAns : {n : ℕ} → (T : Tower n) → {M : ℕ} → (g : Fin M → Lvl n) →
    Option (ParamRdeAns (Lvl n) M)
  | 0, .base, _, g =>
    letI : Differential ℚ := ⟨0⟩
    (pipeline (K := ℚ) 1 (fun _ y => some (constFieldAns 0 y)) g).map (reduceX g)
  | _, .snoc T (.log u _), _, g =>
    letI : Differential (Lvl _) := ⟨T.D⟩
    (pipeline (T.D u / u) (fun _ y => paramAns T y) g).map (reduceX g)
  | _, .snoc _ (.exp _), _, _ => none

/-! ## Per-level instantiation (review L-3) -/

section Inst

/-- **`t` is not a derivative in the model**, for every `v ∈ MO C n` (from `MO_constants` at
level `n + 1`: otherwise `t − v` is a new constant). -/
theorem MO_log_not_deriv {n : ℕ} {T : Tower n} {u : Lvl n} {hu : u ≠ 0}
    (hreg : IsRegularTower (T.snoc (.log u hu))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ∀ v : MO C n, v′ ≠ emb C n (T.D u / u) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  intro v hv
  have hv' : MD C T v = emb C n (T.D u / u) := hv
  have h0 : MD C (T.snoc (.log u hu)) (RatFunc.X - RatFunc.C v : RatFunc (MO C n)) = 0 := by
    refine (map_sub (MD C (T.snoc (.log u hu))) (RatFunc.X : RatFunc (MO C n))
      (RatFunc.C v)).trans ?_
    erw [MD_up, MD_log_t, ← emb_D, ← map_div₀, hv', sub_self]
  obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc (.log u hu)) hreg _ h0
  rw [algebraMap_MO] at hγ
  have : (RatFunc.X : RatFunc (MO C n)) = RatFunc.C (algC C n γ + v) := by
    rw [map_add]
    change RatFunc.C (algC C n γ) = _ at hγ
    rw [hγ]; ring
  have hX : (RatFunc.X : RatFunc (MO C n)) = algebraMap (MO C n)[X] _ Polynomial.X :=
    (RatFunc.algebraMap_X).symm
  rw [hX, ← RatFunc.algebraMap_C] at this
  exact Polynomial.X_ne_C _ (RatFunc.algebraMap_injective _ this)

/-- **No new constants in the model step, log case.** -/
theorem MO_log_noNewConstants {n : ℕ} {T : Tower n} {u : Lvl n} {hu : u ≠ 0}
    (hreg : IsRegularTower (T.snoc (.log u hu))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ModelNoNewConstants (Polynomial.C (emb C n (T.D u / u))) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  intro y hy
  rw [RatFunc.algebraMap_C] at hy
  obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc (.log u hu)) hreg y hy
  exact ⟨algC C n γ, by rw [← hγ, algebraMap_MO]; rfl⟩

/-- **No new constants in the model step, exp case** (for `down` on exp steps and P11). -/
theorem MO_exp_noNewConstants {n : ℕ} {T : Tower n} {b : Lvl n}
    (hreg : IsRegularTower (T.snoc (.exp b))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ModelNoNewConstants (Polynomial.C (emb C n (T.D b)) * X) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  intro y hy
  rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at hy
  obtain ⟨γ, hγ⟩ := MO_constants C (T.snoc (.exp b)) hreg y hy
  exact ⟨algC C n γ, by rw [← hγ, algebraMap_MO]; rfl⟩

/-- Algebraically closed constants at every level (P7.5's `constantsAlgClosed_MO`, restated). -/
theorem MO_constantsAlgClosed {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ConstantsAlgClosed (MO C n) := constantsAlgClosed_MO hreg C

end Inst

/-! ## Row 7 on `Lvl` -/

/-- **Row 7, restated (H-1): conditional on success.** On a regular log tower the executable
answer, mapped to any model by `emb`, passes `Check` and spans the model's solutions. -/
theorem paramAns_spec : {n : ℕ} → (T : Tower n) → T.IsLogTower → IsRegularTower T →
    (C : Type u) → [Field C] → [IsAlgClosed C] → [CharZero C] → {M : ℕ} → (g : Fin M → Lvl n) →
    (ans : ParamRdeAns (Lvl n) M) → paramAns T g = some ans →
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) ans).Check 0 (fun i => emb C n (g i)) ∧
      (ParamRdeAns.map (emb C n) ans).Spans 0 (fun i => emb C n (g i))
  | 0, .base, _, _, C, _, _, _, M, g, ans, hans => by
    classical
    -- O4: the answer is `reduceX` of the pipeline's answer
    obtain ⟨ans, hpipe, rfl⟩ := Option.map_eq_some_iff.mp hans
    let _ : Differential ℚ := ⟨0⟩
    let _ : Differential C := ⟨0⟩
    have hD : ∀ x : ℚ, algebraMap ℚ C x′ = (algebraMap ℚ C x)′ := fun _ =>
      (map_zero (algebraMap ℚ C)).trans rfl
    have hη₀ : ∀ v : C, v′ ≠ algebraMap ℚ C 1 := fun v h => by
      rw [map_one] at h; exact zero_ne_one h
    have hnc : ModelNoNewConstants (Polynomial.C (algebraMap ℚ C 1)) := by
      intro y hy
      rw [RatFunc.algebraMap_C, map_one, map_one] at hy
      exact MO_constants C Tower.base IsRegularTower.base y hy
    have horacle : ∀ M' (y : Fin M' → ℚ) a, some (constFieldAns 0 y) = some a →
        (ParamRdeAns.map (algebraMap ℚ C) a).Spans 0 (fun l => algebraMap ℚ C (y l)) := by
      intro M' y a ha
      cases Option.some.inj ha
      rw [constFieldAns_map, map_zero]
      exact (constFieldAns_spec (fun _ => rfl) _ _).2
    have := pipeline_spec (algebraMap ℚ C) hD 1 hη₀ hnc (fun _ y => some (constFieldAns 0 y))
      horacle g ans hpipe
    have e : (RatFunc.C (algebraMap ℚ C 1) : RatFunc C) = 1 := by rw [map_one, map_one]
    rw [e] at this
    let _ : Differential (MO C 0) := ⟨MD C Tower.base⟩
    have _ : CharZero (MO C 0) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C 0)).injective
    exact reduceX_spec (L := MO C 0) (emb C 0) 0 g ans this.1 this.2
  | n + 1, .snoc T (.log u hu), hT, hreg, C, _, _, _, M, g, ans, hans => by
    -- O4: the answer is `reduceX` of the pipeline's answer
    have h1 := (Option.map_eq_some_iff (f := reduceX g)).mp hans
    obtain ⟨ans, hpipe, hre⟩ := h1
    subst hre
    classical
    let _ : Differential (Lvl n) := ⟨T.D⟩
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    have hD : ∀ x : Lvl n, emb C n x′ = (emb C n x)′ := fun x => emb_D C T x
    have horacle : ∀ M' (y : Fin M' → Lvl n) a, paramAns T y = some a →
        (ParamRdeAns.map (emb C n) a).Spans 0 (fun l => emb C n (y l)) := by
      intro M' y a ha
      exact (paramAns_spec T hT hreg.of_snoc C y a ha).2
    have := pipeline_spec (emb C n) hD (T.D u / u) (MO_log_not_deriv hreg C)
      (MO_log_noNewConstants hreg C) (fun _ y => paramAns T y) horacle g ans hpipe
    let _ : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.log u hu))⟩
    have _ : CharZero (MO C (n + 1)) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
    exact reduceX_spec (L := MO C (n + 1)) (emb C (n + 1)) 0 g ans this.1 this.2
  | _, .snoc _ (.exp _), hT, _, _, _, _, _, _, _, _, _ => hT.elim

end Risch.Run
