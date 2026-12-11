import Risch.TB.NL.SplitKeep
import Risch.TB.NL.Walk
import Risch.TB.Fuel

/-!
# ADR 0063 step 2: the split invariant along a builder step

A visit that sets a position keeps `SIn` (with a base kept in class: `apply_set_SIn`); a visit that
pushes a generator extends it, given the new record's class and separation (`apply_push_SIn`).
-/

open Polynomial CompPoly

namespace Risch.TB.NL

open Risch Risch.S2 Risch.TB.BC Risch.TB.Sat Risch.TB.R3 Risch.TB.SF Risch.M2I Risch.PF Risch.Run Risch.FF

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ}

/-- A visit that pushes no generator keeps the split invariant (with a base in class). -/
theorem apply_set_SIn {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (h : b.apply cf sub sub0 p a L a0 none ev epos base = .go b') (hpush : a.pushes = false)
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls) (hb : ∀ ℓ, BasL φ κ base ℓ)
    (hu : ∀ pc ∈ cls.filterMap id, UCP φ κ base pc) (hl : ∀ e ∈ base, e.1.1 ≤ b.s.n) :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls := by
  rcases apply_cases cf sub sub0 b p a L a0 none ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨v, rfl⟩ := visit_set hpush hv
    rw [hs, hi, hp, apply_base h]
    simp only [List.append_nil, Option.map_none, Option.getD_none]
    exact hS.rebase hb hu hl
  · rw [h] at h1; cases h1

/-- A visit that pushes a generator extends the split invariant, given the new record. -/
theorem apply_push_SIn {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Piece K))} {e : Bool} (x : Option (Piece K))
    (h : b.apply cf sub sub0 p a L a0 (some e) ev epos base = .go b')
    (hS : SIn φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (hstep : ∀ s', visitC cf.σ L sub b.s p a = .ok s' → ∃ st : StepK K b.s.n, ∃ hh f,
      s' = b.s.push st p hh f ∧ (e = true ↔ IsExpAt (b.s.T.snoc st) b.s.n) ∧
      (x = none → e = false ∧ p ∉ rn.splitAt) ∧
      (∀ pc, x = some pc → pc.1 ≤ b.s.n + 1 ∧ QP φ pc ∧ ∃ c : K, c ≠ 0 ∧
        (b.s.T.snoc st).rad (Fin.last b.s.n) = LvlK.cst (b.s.n + 1) c * pv (b.s.n + 1) pc))
    (hsat : ∀ pc, x = some pc → Sep (cls.filterMap (Option.map (rsP φ κ))) (rsP φ κ pc))
    (B' : List (Piece K × Bool)) (hb : ∀ ℓ, BasL φ κ B' ℓ)
    (hu : ∀ pc ∈ (cls ++ [x]).filterMap id, UCP φ κ B' pc) (hl : ∀ e ∈ B', e.1.1 ≤ b.s.n + 1) :
    SIn φ κ rn b'.s.T b'.isExp b'.gpos B' (cls ++ [x]) := by
  rcases apply_cases cf sub sub0 b p a L a0 (some e) ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨st, hh, f, rfl, he, hun, hsp⟩ := hstep s' hv
    rw [hs, hi, hp]
    exact hS.snoc st e p x he hun hsp hsat hb hu hl
  · rw [h] at h1; cases h1

local notation "tp" => CPolynomial.toPoly

theorem baseAt_append (X Y : List (Piece K × Bool)) (j : ℕ) :
    baseAt (X ++ Y) j = baseAt X j ++ baseAt Y j := by
  unfold baseAt; rw [List.filterMap_append]

theorem baseAt_eq_nil {B : List (Piece K × Bool)} {j : ℕ} (h : ∀ e ∈ B, e.1.1 ≠ j) : baseAt B j = [] := by
  unfold baseAt
  rw [List.filterMap_eq_nil_iff]
  intro e he
  simp [h e he]

theorem polyMapF_X {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F) :
    polyMapF ψ (CPolynomial.X : Poly F₀) = CPolynomial.X := by
  apply CPolynomial.toPoly_injective
  rw [polyMapF_toPoly, CPolynomial.X_toPoly, Polynomial.map_X, CPolynomial.X_toPoly]

theorem QG_X {F₀ F : Type} [Field F₀] [DecidableEq F₀] [Field F] [DecidableEq F] (ψ : F₀ →+* F) :
    QG ψ (CPolynomial.X : Poly F) := by
  refine ⟨CPolynomial.X, polyMapF_X ψ, ?_, ?_⟩
  · rw [CPolynomial.X_toPoly]; exact Polynomial.irreducible_X.squarefree
  · rw [CPolynomial.X_toPoly]; exact Polynomial.X_ne_zero

/-- **The piece `X` at a new level is in class.** -/
theorem QP_X (n : ℕ) : QP φ (⟨n + 1, (CPolynomial.X : Poly (LvlK K n))⟩ : Piece K) :=
  ⟨QG_X _, by rw [CPolynomial.X_toPoly]; exact Polynomial.monic_X⟩

end Risch.TB.NL
