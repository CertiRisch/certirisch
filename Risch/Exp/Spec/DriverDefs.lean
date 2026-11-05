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

/-- An element-form oracle at `T` is correct (as `expLogDerivX_correct`): a `yes` is a solution and
a `no` is correct, at a regular `η`. -/
def OracleCorrectAt {n : ℕ} (T : Tower n) (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) : Prop :=
  ∀ η α : Lvl n, (letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl n) := ⟨T.D⟩
    match elem η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

/-! ## P11-iff's oracle definitions (signed off, ADR 0005 "P11-iff draft v1", Appendix K) -/

/-- **Correct**: a `yes` is a solution and a `no` is correct (on regular P11a prefixes, at a regular
`η`, as `expLogDerivX_correct`). -/
def OracleCorrect (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), T.IsLogBelowExp → IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

/-- **Decisive**: never `undecided`. -/
def OracleDecisive (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j) (η α : Lvl j), orc T η α ≠ .undecided

/-- **The true oracle** (classical; used only in statements). -/
noncomputable def trueOracle : ElemOracleFam := fun {j} T η α => by
  classical
  letI : Differential (Lvl j) := ⟨T.D⟩
  exact if h : IsExpLogDerivElt η α then .yes h.choose h.choose_spec.choose else .no

theorem OracleCorrect.at {orc : ElemOracleFam} (h : OracleCorrect orc) {n : ℕ} {T : Tower n}
    (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) : OracleCorrectAt T (orc T) :=
  h T hT hreg

end Risch.Exp
