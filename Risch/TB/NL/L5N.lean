import Risch.TB.NL.RXModel

/-!
# ADR 0063 step 2: L5 at an exp node, for empty-ledger witness-free runs

The recorded radicals descend to pieces over `K₀` (`rad_desc`); a piece's points are the irreducible
factors of its model polynomial, so a point sum is a sum of multiplicities (`ind_rsP`); with
`flat_pure` and (Sat) every coordinate is integral (`l5_nl`).
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.SF Risch.TB.R3 Risch.TB.BC
  Risch.TB.Sat Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

theorem pv_map0 (a₀ : Poly K₀) :
    pv 0 (⟨0, polyMapF φ a₀⟩ : Piece K) = LvlK.mapRH φ 0 (pv 0 (⟨0, a₀⟩ : Piece K₀)) := by
  rw [pv_self_zero, pv_self_zero, LvlK.mapRH_coe]
  exact (frac_mapF_ofP φ a₀).symm

theorem pv_mapS (j : ℕ) (a₀ : Poly (LvlK K₀ j)) :
    pv (j + 1) (⟨j + 1, polyMapF (LvlK.mapRH φ j) a₀⟩ : Piece K) =
      LvlK.mapRH φ (j + 1) (pv (j + 1) (⟨j + 1, a₀⟩ : Piece K₀)) := by
  rw [pv_self_succ, pv_self_succ]
  exact (frac_mapF_ofP (LvlK.mapRH φ j) a₀).symm

/-- **A piece in class has a preimage over `K₀`** whose value lifts to the piece's value at every
level above it. -/
theorem QP.desc {pc : Piece K} (h : QP φ pc) : ∃ pc₀ : Piece K₀, pc₀.1 = pc.1 ∧
    (∀ n, pc.1 ≤ n → pv n pc = LvlK.mapRH φ n (pv n pc₀)) := by
  rcases pc with ⟨_ | j, a⟩
  · obtain ⟨⟨a₀, rfl, -, -⟩, -⟩ := h
    refine ⟨⟨0, a₀⟩, rfl, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact pv_map0 a₀
    | succ n hn ih =>
      erw [pv_up _ hn, pv_up (⟨0, a₀⟩ : Piece K₀) (Nat.zero_le n), ih, mapRH_up]
  · obtain ⟨⟨a₀, rfl, -, -⟩, -⟩ := h
    refine ⟨⟨j + 1, a₀⟩, rfl, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact pv_mapS j a₀
    | succ n hn ih =>
      erw [pv_up _ hn, pv_up (⟨j + 1, a₀⟩ : Piece K₀) hn, ih, mapRH_up]

end Risch.TB.NL
