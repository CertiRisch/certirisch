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

/-- **S4. The B1 family is correct on every regular tower** (strong induction on the level, from
S3 with `orc = b1Below j`). This is what every run-level theorem needs (`runUW_sound`,
`runUW_total`, `runUW_cited` take any `OracleCorrectAll` family). **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Fam_correct : OracleCorrectAll b1Fam := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hbelow : OracleCorrectAll (b1Below j) := by
    intro i T' hreg' η' α' hη'
    dsimp only
    by_cases hij : i < j
    · rw [show b1Below j T' η' α' = b1At i T' η' α' from if_pos hij]
      exact IH i hij T' hreg' η' α' hη'
    · rw [show b1Below j T' η' α' = .undecided from if_neg hij]
      trivial
  intro T hreg η α hηr
  show (letI : Differential (Lvl j) := ⟨T.D⟩
    match b1At j T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True)
  rw [b1At_eq]
  split_ifs with h0
  · refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  · exact b1Core_correct (b1Below j) hbelow T hreg η α hηr

/-- **S5. Where B1 still leaves a question undecided** (one direction: `undecided` implies one of
these; v1 said "exactly", review L-2): `η` not integrated one level down, a certificate with root
sums, the integration of `α` one level down not decided, or no `N`-th root found / the final check
failing. **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) := by
  rw [b1At_eq] at h
  split_ifs at h with h0
  refine ⟨h0, ?_⟩
  generalize hiη : integrateWith (b1Below j) T η = iη at h ⊢
  generalize hiα : integrateWith (b1Below j) T α = iα at h ⊢
  unfold b1Core at h
  rw [if_neg h0] at h
  cases iη with
  | no => exact Or.inl fun c hc => by cases hc
  | other => exact Or.inl fun c hc => by cases hc
  | int cη =>
    by_cases hrη : cη.roots = []
    swap
    · exact Or.inr (Or.inl ⟨cη, rfl, hrη⟩)
    simp only [hrη, ne_eq, not_true_eq_false, if_false] at h
    cases iα with
    | no => cases h
    | other => exact Or.inr (Or.inr (Or.inl rfl))
    | int cα =>
      by_cases hrα : cα.roots = []
      swap
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cα, rfl, hrα⟩)))
      simp only [hrα, ne_eq, not_true_eq_false, if_false] at h
      cases ht : b1Target T cη cα with
      | none => rw [ht] at h; cases h
      | some t =>
        obtain ⟨m, N, u⟩ := t
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cη, cα, m, N, u, rfl, rfl, ht, ?_⟩)))
        intro z hz hchk
        rw [ht] at h
        simp only [hz] at h
        rw [if_pos hchk] at h
        cases h

end Risch.B1
