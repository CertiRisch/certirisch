import Risch.Exp.Driver

/-!
# P11a item (3): what "correct" means for the RDE driver and the derivative oracle at one level

`RdeSpec T rde`: `rde`'s answers on `Lvl n` are correct (never `err`; a `sol` solves; `no` and
`undecided` with no cited question `Good` mean unsolvable; `Good` strengthens P11a's `Holds`,
P11-iff (a)). `NoUndec`: nothing is cited
(log towers). `DerivSpec`: `deriv γ` meets `Ans3.Spec` for "`γ = Dv`". Each driver level is
proved from the level below's spec (`*LevelSpec`), and the induction gives `rdeX_*`, `derivX_spec`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

/-- **The local right-hand side of a cited question** (P11-iff (a)): `α = m·Db + Dz/z` for some
`m`, `z ≠ 0`, and, when the question carries its cited RDE `(a, b, c)` (the degree-bound site),
that polynomial RDE has a solution of degree `≤ max(bound, m)`. Implies `Holds`
(`PLDQ.holds_of_good`); at the other sites it is `Holds` (`good_askAt_none`). -/
def _root_.Risch.PLDQ.Good {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  ∃ (m : ℤ) (z : Lvl q.j), z ≠ 0 ∧
    q.α = (m : Lvl q.j) * (T.prefix q.j (by have := q.hj; omega)).D q.b +
      (T.prefix q.j (by have := q.hj; omega)).D z / z ∧
    ∀ a b c, q.inst = some (a, b, c) →
      PolyRdeSolvable (Polynomial.C ((T.prefix q.j (by have := q.hj; omega)).D q.b) * X)
        (CompPoly.CPolynomial.toPoly a) (CompPoly.CPolynomial.toPoly b)
        (CompPoly.CPolynomial.toPoly c) (max q.bound m)

theorem _root_.Risch.PLDQ.holds_of_good {n : ℕ} {T : Tower n} {q : PLDQ T} (h : q.Good) :
    q.Holds := by
  obtain ⟨m, z, hz, hα, -⟩ := h
  exact ⟨m, z, hz, hα⟩

theorem good_lift {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) :
    (q.lift s).Good ↔ q.Good := by
  unfold PLDQ.Good PLDQ.lift
  simp only
  rw [Tower.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

theorem good_askAt {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n))) :
    (askAt T b α site bound inst).Good ↔
      letI : Differential (Lvl n) := ⟨T.D⟩
      ∃ (m : ℤ) (z : Lvl n), z ≠ 0 ∧ α = (m : Lvl n) * T.D b + T.D z / z ∧
        ∀ a b' c, inst = some (a, b', c) →
          PolyRdeSolvable (Polynomial.C (T.D b) * X) (CompPoly.CPolynomial.toPoly a)
            (CompPoly.CPolynomial.toPoly b') (CompPoly.CPolynomial.toPoly c) (max bound m) := by
  unfold PLDQ.Good askAt
  simp only
  rw [Tower.prefix_snoc_of_le T (.exp b) n le_rfl, Tower.prefix_self]

theorem good_askAt_none {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site) (bound : ℤ) :
    (askAt T b α site bound).Good ↔
      letI : Differential (Lvl n) := ⟨T.D⟩
      IsExpLogDerivElt (T.D b) α := by
  rw [good_askAt]
  constructor
  · rintro ⟨m, z, hz, h, -⟩; exact ⟨m, z, hz, h⟩
  · rintro ⟨m, z, hz, h⟩; exact ⟨m, z, hz, h, fun _ _ _ h => nomatch h⟩

/-- The RDE driver's answers at `T` are correct. -/
def RdeSpec {n : ℕ} (T : Tower n) (rde : Lvl n → Lvl n → RdeOutX T) : Prop :=
  ∀ f g : Lvl n, rde f g ≠ .err ∧ (∀ y, rde f g = .sol y → T.D y + f * y = g) ∧
    (rde f g = .no → ¬ ∃ y : Lvl n, T.D y + f * y = g) ∧
    (∀ qs, rde f g = .undecided qs →
      qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Good) → ¬ ∃ y : Lvl n, T.D y + f * y = g))

/-- No question is ever cited (log towers). -/
def NoUndec {n : ℕ} (T : Tower n) (rde : Lvl n → Lvl n → RdeOutX T) : Prop :=
  ∀ f g qs, rde f g ≠ .undecided qs

/-- The derivative oracle's answers at `T` are correct. -/
def DerivSpec {n : ℕ} (T : Tower n) (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T)) : Prop :=
  ∀ γ : Lvl n, (deriv γ).Spec PLDQ.Good (fun v => T.D v = γ) (∃ v : Lvl n, T.D v = γ)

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
