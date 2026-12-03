import Risch.P11b.Spec.ExpLevel
import Risch.P11b.Spec.PrimLevel
import Risch.Const.ModelK

/-!
# ADR 0051 (S2b), stage E2-a: the model statement layer over `TowerK` (helper definitions)

The contracts the `K₀` drivers' soundness (E2-b–E2-d) is stated with, over `TowerK K₀ n` and the
model `MO C n` with `MDK C κ` and `embK C κ` (P11b's, over `Tower`, are signed and stay as they
are). Helper definitions, not signed statements:

* `PLDQ.HoldsK` (`PLDQ.Holds`): a question's "yes" semantics in the level; `askAtK_holdsK`,
  `PLDQ.liftK_holdsK`.
* `BelowSpecK` (`BelowSpec`): a level's parametric driver checks and spans in the model.
* `LiSpecK`, `LdSpecK` (`LiSpec`, `LdSpec`): the LimitedIntegrate and log-derivative contracts.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Rde Risch.P11b
open scoped Differential

universe u

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **A question's "yes" semantics over `K₀`** (`PLDQ.Holds`): `α = m·Db + Dz/z` in the level of
the step. -/
def _root_.Risch.PLDQ.HoldsK {n : ℕ} {T : TowerK K₀ n} (q : PLDQ T) : Prop :=
  letI : Differential (LvlK K₀ q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsExpLogDerivElt ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α

theorem askAtK_holdsK {n : ℕ} (T : TowerK K₀ n) (b α : LvlK K₀ n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (LvlK K₀ n) × Poly (LvlK K₀ n) × Poly (LvlK K₀ n)) := none) :
    (askAtK T b α site bound inst).HoldsK ↔
      letI : Differential (LvlK K₀ n) := ⟨T.D⟩
      IsExpLogDerivElt (T.D b) α := by
  unfold PLDQ.HoldsK askAtK
  simp only
  rw [TowerK.prefix_snoc_of_le T (.exp b) n le_rfl, TowerK.prefix_self]

theorem _root_.Risch.PLDQ.liftK_holdsK {n : ℕ} {T : TowerK K₀ n} (s : StepK K₀ n) (q : PLDQ T) :
    (q.liftK s).HoldsK ↔ q.HoldsK := by
  unfold PLDQ.HoldsK PLDQ.liftK
  simp only
  rw [TowerK.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

/-- At `K₀ = ℚ`, `HoldsK` is `Holds`. -/
theorem _root_.Risch.PLDQ.holdsK_ofQ {n : ℕ} {T : Tower n} (q : PLDQ T) : q.HoldsK ↔ q.Holds :=
  Iff.rfl

/-- **The contract of a level's parametric driver over `K₀`** (`BelowSpec`): every answer passes
the check in the model, and spans when every cited question fails. -/
def BelowSpecK {n : ℕ} (T : TowerK K₀ n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (κ : K₀ →+* C) (P : BelowP T) : Prop :=
  letI : Differential (MO C n) := ⟨MDK C κ T⟩
  ∀ (f : LvlK K₀ n) (M : ℕ) (g : Fin M → LvlK K₀ n) (a : ParamRdeAns (LvlK K₀ n) M)
    (qs : List (PLDQ T)),
    P f M g = some (a, qs) →
      (ParamRdeAns.map (embK C κ n) a).Check (embK C κ n f) (fun i => embK C κ n (g i)) ∧
        ((∀ q ∈ qs, ¬ q.HoldsK) →
          (ParamRdeAns.map (embK C κ n) a).Spans (embK C κ n f) (fun i => embK C κ n (g i)))

/-- **The LimitedIntegrate contract over `K₀`** (`LiSpec`). -/
def LiSpecK {n : ℕ} (T : TowerK K₀ n) (C : Type u) [Field C] [CharZero C] (κ : K₀ →+* C)
    (li : LvlK K₀ n → LvlK K₀ n → Option (LIAnswer (LvlK K₀ n) × List (PLDQ T))) : Prop :=
  ∀ f w, letI : Differential (LvlK K₀ n) := ⟨T.D⟩; letI : Differential (MO C n) := ⟨MDK C κ T⟩
    match li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.HoldsK) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n f = b′ + c * embK C κ n w
    | _ => True

/-- **The log-derivative contract over `K₀`** (`LdSpec`; in the level, no model). -/
def LdSpecK {n : ℕ} (T : TowerK K₀ n)
    (ld : LvlK K₀ n → Option (LogDerivAns (LvlK K₀ n) × List (PLDQ T))) : Prop :=
  ∀ α, letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    match ld α with
    | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.HoldsK) → ¬ ∃ z : LvlK K₀ n, z ≠ 0 ∧ α = T.D z / z
    | none => True

end Risch.S2b
