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

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 CompPoly Risch.M2I Risch.PF Risch.Run Risch.FF Risch.TB.SF

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
  [ConstSpan K] (φ : K₀ →+* K) (κ : K₀ →+* ℂ)

theorem getD_snoc_lt {α : Type*} {l : List α} {x d : α} {j : ℕ} (h : j < l.length) :
    (l ++ [x]).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq {α : Type*} {l : List α} {x d : α} : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp

/-- A generator's term in a point sum: `rⱼ·[α ∈ Sⱼ]` for a split radical, `0` otherwise. -/
noncomputable def tm (rs : Poly K → Finset ℂ) (o : Option (Poly K)) (r : ℚ) (α : ℂ) : ℚ :=
  match o with | some a => r * ind (rs a) α | none => 0

/-- **(Sat) by generator index**: a rational vector whose point sums over the split radicals are
integral is integral on the split radicals. -/
def SatI (rs : Poly K → Finset ℂ) (cls : List (Option (Poly K))) : Prop :=
  ∀ r : ℕ → ℚ, (∀ α : ℂ, ∃ z : ℤ, ∑ j ∈ Finset.range cls.length, tm rs (cls.getD j none) (r j) α = z) →
    ∀ j a, cls.getD j none = some a → ∃ z : ℤ, r j = z

theorem satI_nil (rs : Poly K → Finset ℂ) : SatI rs [] := fun _ _ j a h => by simp at h

theorem list_sum_comm {β : Type*} (L : List β) (s : Finset ℕ) (g : β → ℕ → ℚ) :
    (L.map fun b => ∑ j ∈ s, g b j).sum = ∑ j ∈ s, (L.map fun b => g b j).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem chi_tm (rs : Poly K → Finset ℂ) (L : List (ℂ × ℤ)) (o : Option (Poly K)) (r : ℚ) :
    (L.map fun ac => (ac.2 : ℚ) * tm rs o r ac.1).sum = tm rs o r 0 * 0 +
      (match o with | some a => r * chi L (rs a) | none => 0) := by
  cases o with
  | none => simp [tm]
  | some a =>
    simp only [tm, mul_zero, zero_add, chi]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun ac _ => ?_
    ring

theorem satI_snoc {rs : Poly K → Finset ℂ} {cls : List (Option (Poly K))} (h : SatI rs cls)
    (x : Option (Poly K)) (hx : ∀ a, x = some a → Sep (cls.filterMap (Option.map rs)) (rs a)) :
    SatI rs (cls ++ [x]) := by
  intro r hr
  set n := cls.length
  have hsplit : ∀ α, ∑ j ∈ Finset.range (cls ++ [x]).length, tm rs ((cls ++ [x]).getD j none) (r j) α =
      ∑ j ∈ Finset.range n, tm rs (cls.getD j none) (r j) α + tm rs x (r n) α := by
    intro α
    rw [show (cls ++ [x]).length = n + 1 by simp [n], Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [getD_snoc_lt (Finset.mem_range.mp hj)]
    · rw [getD_snoc_eq]
  have hnew : ∀ a, x = some a → ∃ z : ℤ, r n = z := by
    intro a hxa
    obtain ⟨L, h0, h1⟩ := hx a hxa
    obtain ⟨z, hz⟩ := isInt_sum_mul (L := L) (f := fun α => ∑ j ∈ Finset.range (cls ++ [x]).length,
      tm rs ((cls ++ [x]).getD j none) (r j) α) hr
    refine ⟨z, ?_⟩
    rw [← hz]
    simp only [hsplit, mul_add, List.sum_map_add, ← Finset.mul_sum]
    rw [show (L.map fun ac => (ac.2 : ℚ) * ∑ j ∈ Finset.range n, tm rs (cls.getD j none) (r j) ac.1) =
      L.map fun ac => ∑ j ∈ Finset.range n, (ac.2 : ℚ) * tm rs (cls.getD j none) (r j) ac.1 by
        simp only [Finset.mul_sum], list_sum_comm]
    rw [Finset.sum_eq_zero fun j hj => ?_, zero_add, chi_tm, hxa]
    · simp [tm, h1]
    · rw [chi_tm]
      cases hc : cls.getD j none with
      | none => simp [tm]
      | some a' =>
        simp only [tm, mul_zero, zero_add]
        rw [h0 (rs a') (List.mem_filterMap.mpr ⟨some a', ?_, rfl⟩), mul_zero]
        rw [List.getD_eq_getElem?_getD] at hc
        cases hj' : cls[j]? with
        | none => rw [hj'] at hc; cases hc
        | some y => rw [hj'] at hc; simp at hc; subst hc; exact List.mem_of_getElem? hj'
  refine fun j a hja => ?_
  by_cases hjn : j < n
  · refine h r (fun α => ?_) j a (by rwa [getD_snoc_lt hjn] at hja)
    obtain ⟨z, hz⟩ := hr α
    cases hx' : x with
    | none => exact ⟨z, by rw [← hz, hsplit, hx']; simp only [tm, add_zero]; rfl⟩
    | some a' =>
      obtain ⟨w, hw⟩ := hnew a' hx'
      refine ⟨z - w * (if α ∈ rs a' then 1 else 0), ?_⟩
      rw [hsplit, hx'] at hz
      push_cast
      rw [← hz, ← hw]
      simp [tm, ind]
      rfl
  · have hjn' : j = n := by
      have : j < (cls ++ [x]).length := by
        by_contra hc; rw [List.getD_eq_default _ _ (by omega)] at hja; cases hja
      simp [n] at this ⊢; omega
    subst hjn'
    rw [getD_snoc_eq] at hja
    exact hnew a hja

/-- **(Sat) on a pass state's generators.** -/
structure SIc (rn : BRun K) {n : ℕ} (T : TowerK K n) (isExp : List Bool) (gpos : List ℕ)
    (base : List (Piece K × Bool)) (cls : List (Option (Poly K))) : Prop where
  len : cls.length = n ∧ isExp.length = n ∧ gpos.length = n
  exp : ∀ j : Fin n, isExp.getD j false = true ↔ IsExpAt T j
  uns : ∀ j : Fin n, cls.getD j none = none → isExp.getD j false = false → gpos.getD j 0 ∉ rn.splitAt
  spl : ∀ j : Fin n, ∀ a, cls.getD j none = some a → QK φ a ∧ isExp.getD j false = false ∧
    ∃ c : K, c ≠ 0 ∧ T.rad j = LvlK.cst n c * upZ n (Frac.ofP a)
  sat : SatI (rsK φ κ) cls
  uc : ∀ a ∈ cls.filterMap id, UC (rsK φ κ) (baseAt base 0) (rsK φ κ a)
  bas : BasOK (QK φ) (rsK φ κ) (baseAt base 0)

variable {φ κ}

theorem SIc.init (rn : BRun K) : SIc φ κ rn (TowerK.base (K := K)) [] [] [] [] :=
  ⟨⟨rfl, rfl, rfl⟩, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, satI_nil _,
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
  · exact satI_snoc hsat' x hsat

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

section ApplySI

variable [ConstSpan K₀]

theorem visit_set {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (hpush : a.pushes = false) (h : visitC σ L sub s p a = .ok s') :
    ∃ v, s' = s.set p v := by
  obtain ⟨-, hV⟩ := visitC_ok (fun u hh ha => by subst ha; simp [AnnC.pushes] at hpush) h
  cases hV <;> first | exact ⟨_, rfl⟩ | simp [AnnC.pushes] at hpush

/-- A visit that pushes no generator keeps (Sat) (with a base in class keeping the radicals). -/
theorem apply_set_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Poly K))}
    (h : b.apply cf sub sub0 p a L a0 none ev epos base = .go b') (hpush : a.pushes = false)
    (hS : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) (hb : BasOK (QK φ) (rsK φ κ) (baseAt base 0))
    (hu : ∀ x ∈ cls.filterMap id, UC (rsK φ κ) (baseAt base 0) (rsK φ κ x)) :
    SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls := by
  rcases apply_cases cf sub sub0 b p a L a0 none ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨v, rfl⟩ := visit_set hpush hv
    rw [hs, hi, hp, apply_base h]
    simp only [List.append_nil, Option.map_none, Option.getD_none]
    exact hS.rebase hb hu
  · rw [h] at h1; cases h1

/-- A visit that pushes a generator: (Sat) for the new one, given its class. -/
theorem apply_push_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    {base : List (Piece K × Bool)} {cls : List (Option (Poly K))} {e : Bool} (x : Option (Poly K))
    (h : b.apply cf sub sub0 p a L a0 (some e) ev epos base = .go b')
    (hS : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (hstep : ∀ s', visitC cf.σ L sub b.s p a = .ok s' → ∃ st : StepK K b.s.n, ∃ hh f,
      s' = b.s.push st p hh f ∧ (e = true ↔ IsExpAt (b.s.T.snoc st) b.s.n) ∧
      (x = none → e = false → p ∉ rn.splitAt) ∧
      (∀ a', x = some a' → QK φ a' ∧ e = false ∧ ∃ c : K, c ≠ 0 ∧
        (b.s.T.snoc st).rad (Fin.last b.s.n) = LvlK.cst (b.s.n + 1) c * upZ (b.s.n + 1) (Frac.ofP a')))
    (hsat : ∀ a', x = some a' → Sep (cls.filterMap (Option.map (rsK φ κ))) (rsK φ κ a'))
    (hb : BasOK (QK φ) (rsK φ κ) (baseAt base 0))
    (hu : ∀ y ∈ (cls ++ [x]).filterMap id, UC (rsK φ κ) (baseAt base 0) (rsK φ κ y)) :
    SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base (cls ++ [x]) := by
  rcases apply_cases cf sub sub0 b p a L a0 (some e) ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    obtain ⟨st, hh, f, rfl, he, hun, hsp⟩ := hstep s' hv
    rw [hs, hi, hp, apply_base h]
    exact hS.snoc st e p x he hun hsp hsat hb hu
  · rw [h] at h1; cases h1

end ApplySI

section Helpers

open Polynomial

local notation "tp" => CPolynomial.toPoly

theorem sq_of_map {a₀ : Poly K₀} (h : Squarefree (tp (polyMapF φ a₀))) : Squarefree (tp a₀) := by
  rw [polyMapF_toPoly] at h
  intro d hd
  have := h (d.map φ) (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd φ hd)
  rw [Polynomial.isUnit_iff] at this ⊢
  obtain ⟨r, hr, hdr⟩ := this
  have hdeg : d.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective φ.injective, ← hdr, natDegree_C]
  refine ⟨d.coeff 0, ?_, (eq_C_of_natDegree_eq_zero hdeg).symm⟩
  have h0 := congrArg (fun q => q.coeff 0) hdr
  simp only [coeff_C_zero, coeff_map] at h0
  rw [h0] at hr
  exact isUnit_iff_ne_zero.mpr fun h0 => (isUnit_iff_ne_zero.mp hr) (by rw [h0, map_zero])

end Helpers

section Single

open Polynomial Risch.Analytic

local notation "tp" => CPolynomial.toPoly

variable [ConstSpan K₀] {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

theorem visit_genL_cases {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {hh : K} (h : visitC σ L sub s p (.genL hh) = .ok s') :
    ∃ c vb, ∃ hv : vb ≠ 0, sub[p]? = some (.log c) ∧ s.get (posOf sub c) = some vb ∧
      s' = s.push (.log vb hv) p hh (fun t => t - LvlK.cst (s.n + 1) hh) := by
  obtain ⟨-, hV⟩ := visitC_ok (fun u h' ha => by cases ha) h
  cases hV with
  | genL c vb hv _ hn hb => exact ⟨c, vb, hv, hn, hb, rfl⟩

theorem visit_genE_cases {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {d : ℕ} {cv : List ℤ} {q : K} {m : List ℤ} (h : visitC σ L sub s p (.genE d cv q m) = .ok s') :
    ∃ st : StepK K s.n, ∃ hh f, s' = s.push st p hh f ∧ IsExpAt (s.T.snoc st) s.n := by
  obtain ⟨-, hV⟩ := visitC_ok (fun u h' ha => by cases ha) h
  cases hV
  exact ⟨_, _, _, rfl, Or.inl rfl⟩

/-- **The single-piece split keeps (Sat)**: the argument (a level-0 piece times a constant) is the new
split radical. -/
theorem split_single_SI (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hSP : ∀ y ∈ S.P, ANZ y) (hdef : e₀.Defined κ'' S (X z₀))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {rn : BRun K} {b b' : BSt K₀ K} {p : ℕ} (I : RI φ κ'' S e₀ b.s)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hQ : QA φ κ z₀ e₀ b) {cls : List (Option (Poly K))}
    (hSI : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls)
    {c : ExprK K} {v : LvlK K b.s.n} (hn : (e₀.mapC φ).subterms[p]? = some (.log c))
    (hg : b.s.get (posOf (e₀.mapC φ).subterms c) = some v) (hv0 : v ≠ 0)
    (hsp : spanQS b.s.T.w (b.s.T.D v / v) = none) {pc : Piece K} {w : LW K}
    (hdc : (decompLv b.s.n v).1 = [(pc, 1)]) (hw : (splitIn b.base (decompLv b.s.n v).1).2 = [w])
    {hh : K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    (h : b.apply cf (e₀.mapC φ).subterms e₀.subterms p (.genL hh) L a0 (some false) ev epos
      (splitIn b.base (decompLv b.s.n v).1).1 = .go b') :
    ∃ cls', SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls' := by
  obtain ⟨-, -, hpq⟩ := split_arg hι κ hκ hSP hdef hsf I hS hQ.1 hQ.2.1 hn hg hv0 hsp
  have hpc := hpq (pc, 1) (by rw [hdc]; exact List.mem_singleton_self _)
  obtain ⟨hgood, hprod⟩ := decompLv_spec b.s.n v hv0
  have hgpc := (hgood (pc, 1) (by rw [hdc]; exact List.mem_singleton_self _)).2
  rw [hdc] at hprod
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one] at hprod
  set c' := (decompLv b.s.n v).2
  rcases pc with ⟨_ | j, a⟩
  · obtain ⟨⟨a₀, ha₀, -⟩, -⟩ := hpc
    have hg' : GoodP (show Poly K from a) := hgpc
    have hsq : Squarefree (tp a₀) := sq_of_map (by rw [ha₀]; exact hg'.2.2)
    have ha0 : tp a₀ ≠ 0 := fun h0 => by rw [h0] at hsq; exact not_squarefree_zero hsq
    have hQa : QK φ (show Poly K from a) := ⟨a₀, ha₀, hsq, ha0⟩
    have hvq : v = LvlK.cst b.s.n c' * upZ b.s.n (Frac.ofP a) := by
      rw [hprod]; erw [pv_zero_upZ]
    have hc' : c' ≠ 0 := fun h0 => hv0 (by rw [hvq, h0, map_zero, zero_mul])
    -- the split of the single piece
    have hR : ∀ T ∈ cls.filterMap (Option.map (rsK φ κ)), UC (rsK φ κ) (baseAt b.base 0) T := by
      intro T hT
      obtain ⟨y, hy, hyT⟩ := List.mem_filterMap.mp hT
      cases y with
      | none => cases hyT
      | some a' => cases hyT; exact hSI.uc a' (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
    have hsplit : (splitIn b.base (decompLv b.s.n v).1).1 = setAt b.base 0
        ((insertF (baseAt b.base 0) a).1.map fun bc =>
          if ((insertF (baseAt b.base 0) a).2.2.any fun q => decide (bc.1 = q)) ||
            ((insertF (baseAt b.base 0) a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc) := by
      rw [hdc]; rfl
    have hsw : (splitIn b.base (decompLv b.s.n v).1).2 = ((insertF (baseAt b.base 0) a).2.1 ++
        (insertF (baseAt b.base 0) a).2.2.filter (fun q =>
          ((insertF (baseAt b.base 0) a).1.find? fun (bc : Poly K × Bool) => decide (bc.1 = q)).any
            (fun (x : Poly K × Bool) => !x.2))).map (pieceLW 0) := by
      rw [hdc]; exact (List.append_nil _)
    have hws : (insertF (baseAt b.base 0) a).2.1 ++ (insertF (baseAt b.base 0) a).2.2.filter (fun q =>
        ((insertF (baseAt b.base 0) a).1.find? fun bc => decide (bc.1 = q)).any (!·.2)) ≠ [] := by
      intro h0
      rw [hsw, h0] at hw
      cases hw
    obtain ⟨s1, s2, -, -, -⟩ := step0 rsAx (baseAt b.base 0) hSI.bas a hQa _ hR
    obtain ⟨t1, t2⟩ := single_sep rsAx (baseAt b.base 0) hSI.bas a hQa _ hR hws
    have hB0 := baseAt_setAt_self b.base 0 ((insertF (baseAt b.base 0) a).1.map fun bc =>
          if ((insertF (baseAt b.base 0) a).2.2.any fun q => decide (bc.1 = q)) ||
            ((insertF (baseAt b.base 0) a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc)
    refine ⟨_, apply_push_SI (some a) h hSI (fun s' hv => ?_) (fun a' ha' => by cases ha'; exact t1)
      (by rw [hsplit]; erw [hB0]; exact s1) (fun y hy => ?_)⟩
    · obtain ⟨c2, vb, hvb, hn2, hg2, rfl⟩ := visit_genL_cases hv
      rw [hn] at hn2; cases hn2
      rw [hg] at hg2; cases hg2
      have hiff : (false = true ↔ IsExpAt (b.s.T.snoc (StepK.log v hvb)) b.s.n) := by
        simp only [Bool.false_eq_true, false_iff]; exact not_isExpAt_log _ _ _
      have hsome : ∀ a', some (show Poly K from a) = some a' → QK φ a' ∧ false = false ∧
          ∃ c : K, c ≠ 0 ∧ (b.s.T.snoc (StepK.log v hvb)).rad (Fin.last b.s.n) =
            LvlK.cst (b.s.n + 1) c * upZ (b.s.n + 1) (Frac.ofP a') := by
        intro a' ha'
        cases ha'
        refine ⟨hQa, rfl, c', hc', ?_⟩
        simp only [TowerK.rad, Fin.lastCases_last]
        rw [hvq, map_mul, LvlK.up_cst]; rfl
      refine ⟨StepK.log v hvb, hh, _, rfl, ?_⟩
      exact ⟨hiff, (fun h' => by cases h'), hsome⟩
    · rw [hsplit]; erw [hB0]
      rw [List.filterMap_append] at hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨y', hy', hfy⟩ := List.mem_filterMap.mp hy
        cases y' with
        | none => cases hfy
        | some a' =>
          cases hfy
          exact s2 _ (List.mem_filterMap.mpr ⟨_, hy', rfl⟩)
      · obtain rfl : y = a := Option.some_injective _ (by simpa using hy)
        exact t2
  · exfalso
    obtain ⟨⟨hX, hj⟩, -⟩ := hpc
    have hin := cov_X b.s.T hj a hX
    rw [← InSp_iff] at hin
    have hD : b.s.T.D v / v = b.s.T.D (pv b.s.n ⟨j + 1, a⟩) / pv b.s.n ⟨j + 1, a⟩ := by
      have hc0 : c' ≠ 0 := fun h0 => hv0 (by rw [hprod, h0, map_zero, zero_mul])
      rw [hprod, Derivation.leibniz, Risch.StructureK.D_cst, smul_zero, add_zero, smul_eq_mul]
      rw [mul_div_mul_left _ _ ((_root_.map_ne_zero _).mpr hc0)]
    rw [hD] at hsp
    rw [hsp] at hin
    cases hin

end Single

section Push

open Polynomial Risch.Analytic

local notation "tp" => CPolynomial.toPoly

variable [ConstSpan K₀] {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

theorem logRw_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} {cls : List (Option (Poly K))}
    (hS : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    exact apply_set_SI h (by rw [hrw]; rfl) hS hS.bas hS.uc

/-- A level-0 argument piece in class is in `QK`. -/
theorem qk_of_piece {b : BSt K₀ K} {v : LvlK K b.s.n} (hv0 : v ≠ 0) {x : Piece K × ℤ}
    (hx : x ∈ (decompLv b.s.n v).1) (hpq : PQ φ κ z₀ b.s.T x.1.1 x.1.2) {a : Poly K}
    (ha : x.1 = ⟨0, a⟩) : QK φ a := by
  obtain ⟨⟨_ | j, a'⟩, e⟩ := x
  · cases ha
    obtain ⟨⟨a₀, ha₀, -⟩, -⟩ := hpq
    have hg' : GoodP a := ((decompLv_spec b.s.n v hv0).1 _ hx).2
    have hsq : Squarefree (tp a₀) := sq_of_map (by rw [ha₀]; exact hg'.2.2)
    exact ⟨a₀, ha₀, hsq, fun h0 => by rw [h0] at hsq; exact not_squarefree_zero hsq⟩
  · cases ha

/-- **The split with pushes keeps (Sat).** -/
theorem split_push_SI (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hSP : ∀ y ∈ S.P, ANZ y) (hdef : e₀.Defined κ'' S (X z₀))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {rn : BRun K} {b bb b' : BSt K₀ K} {p : ℕ} (I : RI φ κ'' S e₀ b.s)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hQ : QA φ κ z₀ e₀ b) {cls : List (Option (Poly K))}
    (hSI : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) (hp : p ∈ rn.splitAt)
    {c : ExprK K} {v : LvlK K b.s.n} (hn : (e₀.mapC φ).subterms[p]? = some (.log c))
    (hg : b.s.get (posOf (e₀.mapC φ).subterms c) = some v) (hv0 : v ≠ 0)
    (hsp : spanQS b.s.T.w (b.s.T.D v / v) = none)
    (hfold : (splitIn b.base (decompLv b.s.n v).1).2.foldl
      (pushF cf (e₀.mapC φ).subterms e₀.subterms p rn)
      (.go ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0,
        (splitIn b.base (decompLv b.s.n v).1).1⟩) = .go bb)
    (h : bstep.logRw cf (e₀.mapC φ).subterms e₀.subterms bb p c = .go b') :
    ∃ cls', SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls' := by
  obtain ⟨-, -, hpq⟩ := split_arg hι κ hκ hSP hdef hsf I hS hQ.1 hQ.2.1 hn hg hv0 hsp
  have hR : ∀ T ∈ cls.filterMap (Option.map (rsK φ κ)), UC (rsK φ κ) (baseAt b.base 0) T := by
    intro T hT
    obtain ⟨y, hy, hyT⟩ := List.mem_filterMap.mp hT
    cases y with
    | none => cases hyT
    | some a' => cases hyT; exact hSI.uc a' (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
  obtain ⟨t1, t2, wsP, t3, t4, t5, t6, t7⟩ := splitIn_sat rsAx (fun j a => PQ φ κ z₀ b.s.T (j + 1) a)
    (fun j L a hL ha => insertLv_PQ b.s.T (j + 1) L a hL ha) (decompLv b.s.n v).1 b.base _ hSI.bas hR
    (fun x hx a ha => qk_of_piece hv0 hx (hpq x hx) ha)
    (fun j e he => hQ.2.1 (⟨j + 1, e.1⟩, e.2) (mem_baseAt.mp he))
    (fun x hx j a ha => by have := hpq x hx; rw [ha] at this; exact this)
  have hS0 : SIc φ κ rn b.s.T b.isExp b.gpos (splitIn b.base (decompLv b.s.n v).1).1 cls :=
    hSI.rebase t1 fun a' ha' => t2 _ (by
      obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp ha'
      cases y with
      | none => cases hya
      | some y => cases hya; exact List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
  rw [t3] at hfold
  obtain ⟨cls', hS'⟩ := pushF_fold_SI hp wsP _ bb cls _
    (fun pc hpc => by
      rcases pc with ⟨_ | j, a⟩
      · exact Or.inl rfl
      · have := t7 _ hpc j a rfl
        exact Or.inr ⟨j, a, rfl, this.1.1, this.1.2⟩)
    hS0 (fun T hT => hT) t5 (fun w hw => ⟨t6 w hw, t4 w hw⟩) hfold
  exact ⟨cls', logRw_SI hS' h⟩

end Push

section Step

open Risch.Analytic

variable [ConstSpan K₀] {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}


theorem genL_uns_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {hh : K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {cls : List (Option (Poly K))}
    (h : b.apply cf sub sub0 p (.genL hh) L a0 (some false) ev epos b.base = .go b')
    (hSI : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) (hp : p ∉ rn.splitAt) :
    SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base (cls ++ [none]) := by
  have huc0 : ∀ y ∈ (cls ++ [none]).filterMap id, UC (rsK φ κ) (baseAt b.base 0) (rsK φ κ y) := by
    intro y hy; rw [List.filterMap_append] at hy; exact hSI.uc y (by simpa using hy)
  refine apply_push_SI none h hSI (fun s' hv => ?_) (fun a' ha' => by cases ha') hSI.bas huc0
  obtain ⟨c2, vb, hvb, -, -, rfl⟩ := visit_genL_cases hv
  have hiff : (false = true ↔ IsExpAt (b.s.T.snoc (StepK.log vb hvb)) b.s.n) := by
    simp only [Bool.false_eq_true, false_iff]; exact not_isExpAt_log _ _ _
  exact ⟨StepK.log vb hvb, _, _, rfl, hiff, (fun _ _ => hp), (fun a' ha' => by cases ha')⟩

theorem genE_SI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {cls : List (Option (Poly K))}
    (ha : ∃ d cv q m, a = AnnC.genE d cv q m)
    (h : b.apply cf sub sub0 p a L a0 (some true) ev epos b.base = .go b')
    (hSI : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) :
    SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base (cls ++ [none]) := by
  have huc0 : ∀ y ∈ (cls ++ [none]).filterMap id, UC (rsK φ κ) (baseAt b.base 0) (rsK φ κ y) := by
    intro y hy; rw [List.filterMap_append] at hy; exact hSI.uc y (by simpa using hy)
  refine apply_push_SI none h hSI (fun s' hv => ?_) (fun a' ha' => by cases ha') hSI.bas huc0
  obtain ⟨d, cv, q, m, rfl⟩ := ha
  obtain ⟨st, hh, f, rfl, hE⟩ := visit_genE_cases hv
  exact ⟨st, hh, f, rfl, (by simp [hE]), (fun _ h' => by cases h'), (fun a' ha' => by cases ha')⟩

/-- **Every builder step of a pass keeps (Sat)** (in class, at a point where `S.P` is analytic and
nonzero). -/
theorem bstep_SI (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hSP : ∀ y ∈ S.P, ANZ y) (hdef : e₀.Defined κ'' S (X z₀))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    {cf : BCfg K₀ K} {rn : BRun K} {b b' : BSt K₀ K} {p : ℕ} (I : RI φ κ'' S e₀ b.s)
    (hS : SInv φ (e₀.mapC φ).subterms b.s) (hQ : QA φ κ z₀ e₀ b) {cls : List (Option (Poly K))}
    (hSI : SIc φ κ rn b.s.T b.isExp b.gpos b.base cls)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b') :
    ∃ cls', SIc φ κ rn b'.s.T b'.isExp b'.gpos b'.base cls' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact ⟨cls, apply_set_SI h rfl hSI hSI.bas hSI.uc⟩
    | exact ⟨cls, logRw_SI hSI h⟩
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (have hc := ‹(!rn.splitAt.contains p) = true›
       have hp : p ∉ rn.splitAt := by simpa using hc
       exact ⟨_, genL_uns_SI h hSI hp⟩)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hS1 := genE_SI (cls := cls) (by
          rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> exact ⟨_, _, _, _, hm⟩) hap hSI
       refine ⟨cls ++ [none], hS1.rebase ?_ ?_⟩
       · rw [baseAt_append]; erw [baseAt_single_ne (by omega)]; rw [List.append_nil]; exact hS1.bas
       · rw [baseAt_append]; erw [baseAt_single_ne (by omega)]; rw [List.append_nil]; exact hS1.uc)
    | skip
  -- the single-piece split
  all_goals first
    | exact split_single_SI hι hκ hSP hdef hsf I hS hQ hSI
        ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)› ‹b.s.get (posOf _ _) = some _›
        (by assumption) ‹spanQS _ (_ / _) = none› ‹(decompLv _ _).1 = [(_, 1)]›
        ‹(splitIn _ _).2 = [_]› h
    | skip
  -- the split's pushes, then the rewrite
  all_goals
    have hc := ‹¬(!rn.splitAt.contains p) = true›
    have hp : p ∈ rn.splitAt := by simpa using hc
    exact split_push_SI hι hκ hSP hdef hsf I hS hQ hSI hp
      ‹(ExprK.mapC _ e₀).subterms[p]? = some (.log _)› ‹b.s.get (posOf _ _) = some _›
      (by assumption) ‹spanQS _ (_ / _) = none› hfold h

end Step

end Risch.TB.Sat
