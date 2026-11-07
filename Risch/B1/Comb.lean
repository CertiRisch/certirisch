import Risch.B1.Recursion

/-!
# B1 (ADR 0007, signed off 2026-11-07): D4c, the combined family, and S6, S7

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- **D4c. The combined family** (new in v2; review M-1): the shipped oracle's answer when it
decides, B1's otherwise. This is the family the switch uses (D5), so the switch never loses a
question the shipped oracle decides. B1's own recursion one level down (`b1Below`) is unchanged. -/
def combFam : ElemOracleFam := fun {j} T η α =>
  match expFam T η α with
  | .undecided => b1Fam T η α
  | a => a

/-- **S6 (new in v2; review M-1). The combined family is correct on every regular tower**, from
the shipped oracle's correctness (`expFam_correct_all`) and S4. -/
theorem combFam_correct : OracleCorrectAll combFam := by
  intro j T hreg η α hηr
  have he := expFam_correct_all T hreg η α hηr
  have hb := b1Fam_correct T hreg η α hηr
  dsimp only at he hb
  show (letI : Differential (Lvl j) := ⟨T.D⟩
    match combFam T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True)
  unfold combFam
  cases h : expFam T η α with
  | yes m z => rw [h] at he; exact he
  | no => rw [h] at he; exact he
  | undecided => exact hb

/-- **S7 (new in v2, for sign-off; review M-1). The combined family decides every question either
family decides**, and agrees with the shipped oracle wherever that one decides. -/
theorem combFam_decides {j : ℕ} (T : Tower j) (η α : Lvl j) :
    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧
    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) := by
  unfold combFam
  constructor
  · intro he
    cases h : expFam T η α with
    | yes m z => rfl
    | no => rfl
    | undecided => exact absurd h he
  · rintro (he | hb)
    · cases h : expFam T η α with
      | yes m z => exact fun h' => nomatch h'
      | no => exact fun h' => nomatch h'
      | undecided => exact absurd h he
    · cases h : expFam T η α with
      | yes m z => exact fun h' => nomatch h'
      | no => exact fun h' => nomatch h'
      | undecided => exact hb

/-- The combined family is `undecided` only where both families are. -/
theorem combFam_undecided {j : ℕ} {T : Tower j} {η α : Lvl j} (h : combFam T η α = .undecided) :
    expFam T η α = .undecided ∧ b1Fam T η α = .undecided := by
  unfold combFam at h
  cases he : expFam T η α with
  | yes m z => rw [he] at h; cases h
  | no => rw [he] at h; cases h
  | undecided => rw [he] at h; exact ⟨rfl, h⟩

end Risch.B1
