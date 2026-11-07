import Risch.B1.Core

/-!
# B1 (ADR 0007, signed off 2026-11-07): D4, B1 by strong recursion on the level, and S4, S5

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- **D4. B1 by strong recursion on the level** (ADR 0006 review I-5): one level down, the run
consults B1 itself at the exp steps below (levels `< j`); levels `≥ j` are never consulted there. -/
def b1At : (j : ℕ) → Tower j → Lvl j → Lvl j → ExpLogDerivAns (Lvl j)
  | j, T, η, α =>
    let below : ElemOracleFam := fun {i} T' η' α' =>
      if h : i < j then b1At i T' η' α' else .undecided
    if α = 0 then .yes 0 1 else
    b1Core T η α (integrateWith below T η) (integrateWith below T α)
termination_by j => j

/-- **D4b.** The oracle family at every level. -/
def b1Fam : ElemOracleFam := fun {j} T => b1At j T

/-- The family B1 consults one level down from level `j`. -/
def b1Below (j : ℕ) : ElemOracleFam := fun {i} T' η' α' =>
  if i < j then b1At i T' η' α' else .undecided

theorem b1At_eq (j : ℕ) (T : Tower j) (η α : Lvl j) :
    b1At j T η α = if α = 0 then .yes 0 1 else
      b1Core T η α (integrateWith (b1Below j) T η) (integrateWith (b1Below j) T α) := by
  rw [b1At]
  simp only [dite_eq_ite]
  rfl

end Risch.B1
