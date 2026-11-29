import Risch.TB.L5
import Risch.TB.Fuel

/-!
# ADR 0055 stage 2b-ii-a′: (Sat) along a pass

The invariant `SIc` on a pass state's generators (`cls`: `some a` for a split radical with piece `a`,
`none` for an exp generator or an unsplit log generator):
- `isExp` marks exactly the exp levels;
- an unsplit log generator's position is not split;
- a split radical is `c · a` lifted, with `a` in the class `QK`;
- the split radicals' root sets satisfy (Sat), each a union of covered atoms of the level-0 base
  (review P1), which is in class.
-/

namespace Risch.TB.Sat

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 CompPoly

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  [ConstSpan K] (φ : K₀ →+* K) (κ : K₀ →+* ℂ)

/-- **(Sat) on a pass state's generators.** -/
structure SIc (rn : BRun K) {n : ℕ} (T : TowerK K n) (isExp : List Bool) (gpos : List ℕ)
    (base : List (Piece K × Bool)) (cls : List (Option (Poly K))) : Prop where
  len : cls.length = n ∧ isExp.length = n ∧ gpos.length = n
  exp : ∀ j : Fin n, isExp.getD j false = true ↔ IsExpAt T j
  uns : ∀ j : Fin n, cls.getD j none = none → isExp.getD j false = false → gpos.getD j 0 ∉ rn.splitAt
  spl : ∀ j : Fin n, ∀ a, cls.getD j none = some a → QK φ a ∧ isExp.getD j false = false ∧
    ∃ c : K, c ≠ 0 ∧ T.rad j = LvlK.cst n c * upZ n (Frac.ofP a)
  sat : SatF (cls.filterMap (Option.map (rsK φ κ)))
  uc : ∀ a ∈ cls.filterMap id, UC (rsK φ κ) (baseAt base 0) (rsK φ κ a)
  bas : BasOK (QK φ) (rsK φ κ) (baseAt base 0)

variable {φ κ}

theorem getD_snoc_lt {α : Type*} {l : List α} {x d : α} {j : ℕ} (h : j < l.length) :
    (l ++ [x]).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq {α : Type*} {l : List α} {x d : α} : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp

theorem SIc.init (rn : BRun K) : SIc φ κ rn (TowerK.base (K := K)) [] [] [] [] :=
  ⟨⟨rfl, rfl, rfl⟩, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, satF_nil,
    by simp, ⟨fun e he => (List.not_mem_nil he).elim, List.Pairwise.nil⟩⟩

/-- A new base with the same generators. -/
theorem SIc.rebase {rn : BRun K} {n : ℕ} {T : TowerK K n} {isExp : List Bool} {gpos : List ℕ}
    {base base' : List (Piece K × Bool)} {cls : List (Option (Poly K))}
    (h : SIc φ κ rn T isExp gpos base cls) (hb : BasOK (QK φ) (rsK φ κ) (baseAt base' 0))
    (hu : ∀ a ∈ cls.filterMap id, UC (rsK φ κ) (baseAt base' 0) (rsK φ κ a)) :
    SIc φ κ rn T isExp gpos base' cls :=
  ⟨h.len, h.exp, h.uns, h.spl, h.sat, hu, hb⟩

/-- **One more generator.** -/
theorem SIc.snoc {rn : BRun K} {n : ℕ} {T : TowerK K n} {isExp : List Bool} {gpos : List ℕ}
    {base base' : List (Piece K × Bool)} {cls : List (Option (Poly K))}
    (h : SIc φ κ rn T isExp gpos base cls) (st : StepK K n) (e : Bool) (p : ℕ) (x : Option (Poly K))
    (he : e = true ↔ IsExpAt (T.snoc st) n)
    (hu : x = none → e = false → p ∉ rn.splitAt)
    (hs : ∀ a, x = some a → QK φ a ∧ e = false ∧
      ∃ c : K, c ≠ 0 ∧ (T.snoc st).rad (Fin.last n) = LvlK.cst (n + 1) c * upZ (n + 1) (Frac.ofP a))
    (hsat : ∀ a, x = some a → Sep ((cls.filterMap (Option.map (rsK φ κ)))) (rsK φ κ a))
    (hb : BasOK (QK φ) (rsK φ κ) (baseAt base' 0))
    (huc : ∀ a ∈ (cls ++ [x]).filterMap id, UC (rsK φ κ) (baseAt base' 0) (rsK φ κ a)) :
    SIc φ κ rn (T.snoc st) (isExp ++ [e]) (gpos ++ [p]) base' (cls ++ [x]) := by
  obtain ⟨⟨h1, h2, h3⟩, hexp, huns, hspl, hsat', -, -⟩ := h
  refine ⟨⟨by simp [h1], by simp [h2], by simp [h3]⟩, fun j => ?_, fun j => ?_, fun j a => ?_, ?_, huc, hb⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · have q : (isExp ++ [e]).getD n false = e := by
        have := getD_snoc_eq (l := isExp) (x := e) (d := false); rwa [h2] at this
      show (isExp ++ [e]).getD n false = true ↔ IsExpAt (T.snoc st) n
      rw [q]; exact he
    · rw [Fin.val_castSucc, getD_snoc_lt (by rw [h2]; exact i.2)]
      exact (hexp i).trans ⟨isExpAt_snoc st, isExpAt_of_snoc i.2⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · have q1 : (cls ++ [x]).getD n none = x := by
        have := getD_snoc_eq (l := cls) (x := x) (d := none); rwa [h1] at this
      have q2 : (isExp ++ [e]).getD n false = e := by
        have := getD_snoc_eq (l := isExp) (x := e) (d := false); rwa [h2] at this
      have q3 : (gpos ++ [p]).getD n 0 = p := by
        have := getD_snoc_eq (l := gpos) (x := p) (d := 0); rwa [h3] at this
      show (cls ++ [x]).getD n none = none → (isExp ++ [e]).getD n false = false →
        (gpos ++ [p]).getD n 0 ∉ rn.splitAt
      rw [q1, q2, q3]; exact hu
    · rw [Fin.val_castSucc, getD_snoc_lt (by rw [h1]; exact i.2), getD_snoc_lt (by rw [h2]; exact i.2),
        getD_snoc_lt (by rw [h3]; exact i.2)]
      exact huns i
  · refine Fin.lastCases (motive := fun j => (cls ++ [x]).getD j none = some a → QK φ a ∧
      (isExp ++ [e]).getD j false = false ∧ ∃ c : K, c ≠ 0 ∧
        (T.snoc st).rad j = LvlK.cst (n + 1) c * upZ (n + 1) (Frac.ofP a)) ?_ (fun i => ?_) j
    · intro hx
      have r1 : (cls ++ [x]).getD n none = x := by
        have := getD_snoc_eq (l := cls) (x := x) (d := none); rwa [h1] at this
      have r2 : (isExp ++ [e]).getD n false = e := by
        have := getD_snoc_eq (l := isExp) (x := e) (d := false); rwa [h2] at this
      change (cls ++ [x]).getD n none = some a at hx
      rw [r1] at hx
      obtain ⟨q1, q2, q3⟩ := hs a hx
      exact ⟨q1, by show (isExp ++ [e]).getD n false = false; rw [r2]; exact q2, q3⟩
    · intro hx
      rw [Fin.val_castSucc, getD_snoc_lt (by rw [h1]; exact i.2)] at hx
      obtain ⟨q1, q2, c, hc, q3⟩ := hspl i a hx
      refine ⟨q1, by rw [Fin.val_castSucc, getD_snoc_lt (by rw [h2]; exact i.2)]; exact q2, c, hc, ?_⟩
      rw [rad_snoc_cs, q3, map_mul, LvlK.up_cst]; rfl
  · rw [List.filterMap_append]
    cases x with
    | none => simpa using hsat'
    | some a => simpa using satF_snoc hsat' (hsat a rfl)

end Risch.TB.Sat
