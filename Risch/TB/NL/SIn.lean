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
  [ConstSpan K]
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
  lev : ∀ e ∈ base, e.1.1 ≤ n

variable {φ κ}

theorem baseAt_nil (j : ℕ) : baseAt ([] : List (Piece K × Bool)) j = [] := rfl

theorem SIn.init (rn : BRun K) : SIn φ κ rn (TowerK.base (K := K)) [] [] [] [] :=
  ⟨⟨rfl, rfl, rfl⟩, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, satIG_nil _,
    by simp, fun ℓ => by
      cases ℓ <;> exact ⟨fun e he => (List.not_mem_nil he).elim, List.Pairwise.nil⟩,
    fun e he => (List.not_mem_nil he).elim⟩

/-- A new base with the same generators. -/
theorem SIn.rebase {rn : BRun K} {n : ℕ} {T : TowerK K n} {isExp : List Bool} {gpos : List ℕ}
    {base base' : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (h : SIn φ κ rn T isExp gpos base cls) (hb : ∀ ℓ, BasL φ κ base' ℓ)
    (hu : ∀ pc ∈ cls.filterMap id, UCP φ κ base' pc) (hl : ∀ e ∈ base', e.1.1 ≤ n) :
    SIn φ κ rn T isExp gpos base' cls :=
  ⟨h.len, h.exp, h.uns, h.spl, h.sat, hu, hb, hl⟩

/-- **One more generator.** -/
theorem SIn.snoc {rn : BRun K} {n : ℕ} {T : TowerK K n} {isExp : List Bool} {gpos : List ℕ}
    {base base' : List (Piece K × Bool)} {cls : List (Option (Piece K))}
    (h : SIn φ κ rn T isExp gpos base cls) (st : StepK K n) (e : Bool) (p : ℕ) (x : Option (Piece K))
    (he : e = true ↔ IsExpAt (T.snoc st) n)
    (hu : x = none → e = false ∧ p ∉ rn.splitAt)
    (hs : ∀ pc, x = some pc → pc.1 ≤ n + 1 ∧ QP φ pc ∧
      ∃ c : K, c ≠ 0 ∧ (T.snoc st).rad (Fin.last n) = LvlK.cst (n + 1) c * pv (n + 1) pc)
    (hsat : ∀ pc, x = some pc → Sep (cls.filterMap (Option.map (rsP φ κ))) (rsP φ κ pc))
    (hb : ∀ ℓ, BasL φ κ base' ℓ)
    (huc : ∀ pc ∈ (cls ++ [x]).filterMap id, UCP φ κ base' pc) (hl : ∀ e ∈ base', e.1.1 ≤ n + 1) :
    SIn φ κ rn (T.snoc st) (isExp ++ [e]) (gpos ++ [p]) base' (cls ++ [x]) := by
  obtain ⟨⟨h1, h2, h3⟩, hexp, huns, hspl, hsat', -, -, -⟩ := h
  have q1 : (cls ++ [x]).getD n none = x := by
    have := getD_snoc_eq' (l := cls) (x := x) (d := none); rwa [h1] at this
  have q2 : (isExp ++ [e]).getD n false = e := by
    have := getD_snoc_eq' (l := isExp) (x := e) (d := false); rwa [h2] at this
  have q3 : (gpos ++ [p]).getD n 0 = p := by
    have := getD_snoc_eq' (l := gpos) (x := p) (d := 0); rwa [h3] at this
  refine ⟨⟨by simp [h1], by simp [h2], by simp [h3]⟩, fun j => ?_, fun j => ?_, fun j pc => ?_,
    satIG_snoc hsat' x hsat, huc, hb, hl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · show (isExp ++ [e]).getD n false = true ↔ IsExpAt (T.snoc st) n
      rw [q2]; exact he
    · rw [Fin.val_castSucc, getD_snoc_lt' (by rw [h2]; exact i.2)]
      exact (hexp i).trans ⟨isExpAt_snoc st, isExpAt_of_snoc i.2⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · show (cls ++ [x]).getD n none = none →
        (isExp ++ [e]).getD n false = false ∧ (gpos ++ [p]).getD n 0 ∉ rn.splitAt
      rw [q1, q2, q3]; exact hu
    · rw [Fin.val_castSucc, getD_snoc_lt' (by rw [h1]; exact i.2), getD_snoc_lt' (by rw [h2]; exact i.2),
        getD_snoc_lt' (by rw [h3]; exact i.2)]
      exact huns i
  · refine Fin.lastCases (motive := fun j => (cls ++ [x]).getD j none = some pc → pc.1 ≤ n + 1 ∧
      QP φ pc ∧ ∃ c : K, c ≠ 0 ∧ (T.snoc st).rad j = LvlK.cst (n + 1) c * pv (n + 1) pc) ?_ (fun i => ?_) j
    · intro hx
      change (cls ++ [x]).getD n none = some pc at hx
      rw [q1] at hx
      exact hs pc hx
    · intro hx
      rw [Fin.val_castSucc, getD_snoc_lt' (by rw [h1]; exact i.2)] at hx
      obtain ⟨q0, qq, c, hc, qr⟩ := hspl i pc hx
      refine ⟨by omega, qq, c, hc, ?_⟩
      rw [rad_snoc_cs, qr, map_mul, LvlK.up_cst, pv_up pc q0]

end Risch.TB.NL
