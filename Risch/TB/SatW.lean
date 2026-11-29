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

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 CompPoly Risch.M2I Risch.PF Risch.Run Risch.FF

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

section Fold

variable [ConstSpan K₀]

theorem pushF_skip {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} {u : LW K} {bb0 bb1 : BSt K₀ K} (h : pushF cf sub sub0 p rn (.go bb0) u = .go bb1) :
    bb1 = bb0 ∨ ∃ h0 : u.eval bb0.s.n ≠ 0, spanQS bb0.s.T.w (bb0.s.T.D (u.eval bb0.s.n) / u.eval bb0.s.n) = none ∧
      bb1.s = bb0.s.pushW (.log (u.eval bb0.s.n) h0) (lookD rn.shift p 0) ∧
      bb1.isExp = bb0.isExp ++ [false] ∧ bb1.gpos = bb0.gpos ++ [p] ∧ bb1.base = bb0.base := by
  unfold pushF at h
  dsimp only at h
  split_ifs at h with h0
  · cases h; exact Or.inl rfl
  split at h
  · cases h; exact Or.inl rfl
  rename_i hsp
  split at h
  · rename_i s' hv
    cases h
    obtain ⟨h0', rfl⟩ := visitC_genW_step hv
    exact Or.inr ⟨h0', hsp, rfl, rfl, rfl, rfl⟩
  · cases h

/-- **The split's pushes keep (Sat)**: only level-0 witnesses are pushed (a covered `X` is in the
span), each a new split radical separated by its data. -/
theorem pushF_fold_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} (hp : p ∈ rn.splitAt) :
    ∀ (wsP : List (Piece K)) (bb0 bb : BSt K₀ K) (cls : List (Option (Poly K))) (Rf : List (Finset ℂ)),
      (∀ pc ∈ wsP, pc.1 = 0 ∨ CovX bb0.s.T (pieceLW pc.1 pc.2)) →
      SIc φ κ rn bb0.s.T bb0.isExp bb0.gpos bb0.base cls →
      (∀ T ∈ cls.filterMap (Option.map (rsK φ κ)), T ∈ Rf) →
      ChiL (rsK φ κ) Rf (lev0 wsP) →
      (∀ w ∈ lev0 wsP, QK φ w ∧ UC (rsK φ κ) (baseAt bb0.base 0) (rsK φ κ w)) →
      (wsP.map fun pc => pieceLW pc.1 pc.2).foldl (pushF cf sub sub0 p rn) (.go bb0) = .go bb →
      ∃ cls', SIc φ κ rn bb.s.T bb.isExp bb.gpos bb.base cls'
  | [], bb0, bb, cls, _, _, hS, _, _, _, h => by cases h; exact ⟨cls, hS⟩
  | pc :: wsP, bb0, bb, cls, Rf, hlev, hS, hRf, hchi, hq, h => by
    rw [List.map_cons, List.foldl_cons] at h
    cases hst : pushF cf sub sub0 p rn (.go bb0) (pieceLW pc.1 pc.2) with
    | go bb1 =>
      rw [hst] at h
      have hlev' : ∀ pc' ∈ wsP, pc'.1 = 0 ∨ CovX bb1.s.T (pieceLW pc'.1 pc'.2) :=
        fun pc' h' => (hlev pc' (List.mem_cons_of_mem _ h')).imp id (CovX.mono hst)
      rcases pc with ⟨_ | j, a⟩
      · obtain ⟨hqa, hua⟩ := hq a (List.mem_cons_self ..)
        have hq' : ∀ w ∈ lev0 wsP, QK φ w ∧ UC (rsK φ κ) (baseAt bb0.base 0) (rsK φ κ w) :=
          fun w hw => hq w (List.mem_cons_of_mem _ hw)
        rcases pushF_skip hst with he1 | ⟨h0', -, hs1, hi1, hg1, hb1⟩
        · subst he1
          exact pushF_fold_SI hp wsP bb1 bb cls (Rf ++ [rsK φ κ a]) hlev' hS
            (fun T hT => List.mem_append_left _ (hRf T hT)) hchi.2 hq' h
        · have hS1 := hS.snoc (st := .log ((pieceLW 0 a).eval bb0.s.n) h0') false p (some a)
            (by simp only [Bool.false_eq_true, false_iff]; exact not_isExpAt_log _ _ _)
            (fun h' => by cases h') (fun a' ha' => by
              cases ha'
              refine ⟨hqa, rfl, 1, one_ne_zero, ?_⟩
              simp only [TowerK.rad, Fin.lastCases_last]
              change LvlK.up (pv bb0.s.n ⟨0, a⟩) = _
              erw [pv_zero_upZ]; rw [map_one, one_mul]; rfl)
            (fun a' ha' => by
              cases ha'
              exact (hchi.1.mono fun T hT => hRf T hT).sep) hS.bas (fun a' ha' => by
              rw [List.filterMap_append] at ha'
              rcases List.mem_append.mp ha' with ha' | ha'
              · exact hS.uc a' ha'
              · obtain rfl : a' = a := Option.some_injective _ (by simpa using ha')
                exact hua)
          have hS1' : SIc φ κ rn bb1.s.T bb1.isExp bb1.gpos bb1.base (cls ++ [some (show Poly K from a)]) := by
            rw [hi1, hg1, hb1, hs1]; exact hS1
          refine pushF_fold_SI hp wsP bb1 bb _ (Rf ++ [rsK φ κ a]) hlev' hS1'
            (fun T hT => by
              rw [List.filterMap_append] at hT
              rcases List.mem_append.mp hT with hT | hT
              · exact List.mem_append_left _ (hRf T hT)
              · obtain ⟨a1, ha1, rfl⟩ := by simpa using hT
                obtain rfl := Option.some_injective _ ha1
                exact List.mem_append_right _ (List.mem_singleton_self _))
            hchi.2 (by rw [hb1]; exact hq') h
      · rcases pushF_skip hst with he1 | ⟨h0', hsp, -⟩
        · subst he1
          exact pushF_fold_SI hp wsP bb1 bb cls Rf hlev' hS hRf hchi hq h
        · exfalso
          rcases hlev _ (List.mem_cons_self ..) with h1 | ⟨j', a', he, ha', hj'⟩
          · cases h1
          · have hin := cov_X bb0.s.T hj' a' ha'
            rw [← InSp_iff] at hin
            change (spanQS bb0.s.T.w (bb0.s.T.D (pv bb0.s.n ⟨j' + 1, a'⟩) /
              pv bb0.s.n ⟨j' + 1, a'⟩)).isSome at hin
            unfold pv at hin
            rw [← he, hsp] at hin
            cases hin
    | _ =>
      rw [hst, Risch.TB.SF.pushF_fold_nongo cf _ _ p rn _ _ (fun bb h' => by cases h')] at h
      cases h

end Fold

end Risch.TB.Sat
