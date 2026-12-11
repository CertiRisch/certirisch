import Risch.TB.NL.SatL
import Risch.TB.Base

/-!
# ADR 0063 step 2: the split invariant at every level

`SatW`'s `SIc` for pieces at every level, without witness generators. A generator is recorded in
`cls` as `some pc` when its radical is a constant times the piece `pc` (a split log generator: a
monic squarefree piece; an exp generator: the piece `X` at its own level), and as `none` when it is
an unsplit log generator. The invariant: the per-level base is in class, every recorded radical's
points are a union of covered atoms of its level, and (Sat) holds for the recorded radicals.
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.BC Risch.TB.Sat Risch.TB.R3

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  (φ : K₀ →+* K) (κ : K₀ →+* ℂ)

/-- The class of a piece: a lift of a nonzero squarefree polynomial, monic. -/
def QP : Piece K → Prop
  | ⟨0, a⟩ => QG φ a ∧ (tp a).Monic
  | ⟨ℓ + 1, a⟩ => QG (LvlK.mapRH φ ℓ) a ∧ (tp a).Monic

/-- The base at level `ℓ` is in class (`BasOK` with that level's class and points). -/
def BasL (base : List (Piece K × Bool)) : ℕ → Prop
  | 0 => BasOK (QG φ) (rs0 φ κ) (baseAt base 0)
  | ℓ + 1 => BasOK (QG (LvlK.mapRH φ ℓ)) (rsS φ κ ℓ) (baseAt base (ℓ + 1))

/-- A piece's points are a union of covered atoms of its level's base. -/
def UCP (base : List (Piece K × Bool)) : Piece K → Prop
  | ⟨0, a⟩ => UC (rs0 φ κ) (baseAt base 0) (rs0 φ κ a)
  | ⟨ℓ + 1, a⟩ => UC (rsS φ κ ℓ) (baseAt base (ℓ + 1)) (rsS φ κ ℓ a)

/-- **The split invariant.** -/
structure SIn (rn : BRun K) {n : ℕ} (T : TowerK K n) (isExp : List Bool) (gpos : List ℕ)
    (base : List (Piece K × Bool)) (cls : List (Option (Piece K))) : Prop where
  len : cls.length = n ∧ isExp.length = n ∧ gpos.length = n
  exp : ∀ j : Fin n, isExp.getD j false = true ↔ IsExpAt T j
  uns : ∀ j : Fin n, cls.getD j none = none →
    isExp.getD j false = false ∧ gpos.getD j 0 ∉ rn.splitAt
  spl : ∀ j : Fin n, ∀ pc, cls.getD j none = some pc → pc.1 ≤ n ∧ QP φ pc ∧
    ∃ c : K, c ≠ 0 ∧ T.rad j = LvlK.cst n c * pv n pc
  sat : SatIG (rsP φ κ) cls
  uc : ∀ pc ∈ cls.filterMap id, UCP φ κ base pc
  bas : ∀ ℓ, BasL φ κ base ℓ

variable {φ κ}

theorem baseAt_nil (j : ℕ) : baseAt ([] : List (Piece K × Bool)) j = [] := rfl

theorem SIn.init (rn : BRun K) : SIn φ κ rn (TowerK.base (K := K)) [] [] [] [] :=
  ⟨⟨rfl, rfl, rfl⟩, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, satIG_nil _,
    by simp, fun ℓ => by
      cases ℓ <;> exact ⟨fun e he => (List.not_mem_nil he).elim, List.Pairwise.nil⟩⟩

end Risch.TB.NL
