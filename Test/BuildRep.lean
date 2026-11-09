import Risch

/-!
# ADR 0008, S4 and S5: non-vacuity of Rep and of the report statements

* **Rep is never vacuous**: for every checked certificate, the tower model (`towerModel`) satisfies
  Rep's hypotheses (`X = x`, `x′ = 1`, `e` defined), so `repOf_sound` gives an embedding there.
* **The embedding Rep gives is not trivial**: it sends `x` to `X`, and every visited value to its
  subterm's value (`IsRep`), in the tower model as in any other.
* **The `undefined` kind is not vacuous** (negative control for `report_undefined`): `log x + log(−x)`
  is defined in no structure (`log_add_log_neg_undefined`), and the builder reports it `undefined`
  (`Test/BuildShapes.lean`).
-/

namespace Risch.Test.BuildRep

open Risch Risch.Build
open scoped Differential

/-- `x′ = 1` on every tower. -/
theorem Tower.D_x : {n : ℕ} → (T : Tower n) → T.D (Lvl.x n) = 1
  | 0, .base => Tower.D_base_x
  | _, .snoc T s => by rw [Lvl.x_succ, Tower.D_up, Tower.D_x T, map_one]

/-- **Rep's hypotheses are satisfiable for every checked certificate**: in the tower model, with
`X = x`, Rep's embedding exists. -/
theorem rep_nonvacuous (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o) :
    letI : Differential (Lvl o.n) := ⟨o.T.D⟩
    ∃ (S : ExpLog (Lvl o.n)) (φ : Lvl o.n →+* Lvl o.n),
      e.Defined S (Lvl.x o.n) ∧ IsRep e.subterms o.T o.vals S (Lvl.x o.n) φ ∧
        φ o.top = e.eval S (Lvl.x o.n) := by
  let _ : Differential (Lvl o.n) := ⟨o.T.D⟩
  obtain ⟨S, hdef, -⟩ := towerModel e c o h
  obtain ⟨-, -, hrep⟩ := repOf_sound (L := Lvl o.n) e c o h
  obtain ⟨φ, hφ, htop⟩ := hrep S (Lvl.x o.n) (Tower.D_x o.T) hdef
  exact ⟨S, φ, hdef, hφ, htop⟩

/-- The negative control of `report_undefined`'s `κ = −1` rule: `log x + log(−x)` is defined
nowhere. -/
example {L : Type} [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L) :
    ¬ (Expr.add (.log .x) (.log (.neg .x))).Defined S X :=
  log_add_log_neg_undefined S .x X

end Risch.Test.BuildRep
