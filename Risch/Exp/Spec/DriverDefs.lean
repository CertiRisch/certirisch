import Risch.Exp.Driver

/-!
# P11a item (3): what "correct" means for the RDE driver and the derivative oracle at one level

`RdeSpec T rde`: `rde`'s answers on `Lvl n` are correct (never `err`; a `sol` solves; `no` and
`undecided` with every cited question unsolvable mean unsolvable). `NoUndec`: nothing is cited
(log towers). `DerivSpec`: `deriv γ` meets `Ans3.Spec` for "`γ = Dv`". Each driver level is
proved from the level below's spec (`*LevelSpec`), and the induction gives `rdeX_*`, `derivX_spec`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

/-- The RDE driver's answers at `T` are correct. -/
def RdeSpec {n : ℕ} (T : Tower n) (rde : Lvl n → Lvl n → RdeOutX T) : Prop :=
  ∀ f g : Lvl n, rde f g ≠ .err ∧ (∀ y, rde f g = .sol y → T.D y + f * y = g) ∧
    (rde f g = .no → ¬ ∃ y : Lvl n, T.D y + f * y = g) ∧
    (∀ qs, rde f g = .undecided qs →
      qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ y : Lvl n, T.D y + f * y = g))

/-- No question is ever cited (log towers). -/
def NoUndec {n : ℕ} (T : Tower n) (rde : Lvl n → Lvl n → RdeOutX T) : Prop :=
  ∀ f g qs, rde f g ≠ .undecided qs

/-- The derivative oracle's answers at `T` are correct. -/
def DerivSpec {n : ℕ} (T : Tower n) (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T)) : Prop :=
  ∀ γ : Lvl n, (deriv γ).Spec PLDQ.Holds (fun v => T.D v = γ) (∃ v : Lvl n, T.D v = γ)

end Risch.Exp
