import Risch.TB.Fuel
import Risch.TB.Base

/-!
# ADR 0055, stage 2: L1 + L7 (the builder never answers `internal` on pass 1's descent-free certificate)

Exit `"genE: ledger"`: `spanQS` on a zero target returns the zero vector (`spanQS_zero`), so the
second try (`solveZ … 0`, pass 1 has no shifts) always succeeds (`solveZ_zero`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Linear

theorem solve_zero {K : Type*} [Field K] [DecidableEq K] :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K), solve m n A 0 = .inl 0
  | m, 0, A => by
    unfold solve
    have : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) = none := by
      cases h : findFin (fun i : Fin m => (0 : Fin m → K) i ≠ 0) with
      | none => rfl
      | some i => exact absurd (findFin_some h) (by simp)
    rw [this]
  | 0, n + 1, A => by unfold solve; rfl
  | m + 1, n + 1, A => by
    unfold solve
    split
    · have h0 := solve_zero (m + 1) n (fun i j => A i j.succ)
      erw [h0]; simp only [Sum.inl.injEq]; funext j; cases j using Fin.cases <;> rfl
    · rename_i p _
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      have h0 := solve_zero m n
        (fun i j => A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ)
      erw [h0]
      simp only [Sum.inl.injEq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_div]
      funext j; cases j using Fin.cases <;> rfl

section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **`spanQS` on a zero target returns the zero vector** (exit 3, the lead 2026-11-27). -/
theorem spanQS_zero {k m : ℕ} (g : Fin m → LvlK K k) : spanQS g 0 = some 0 := by
  set rows := flatQS k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQS g 0 = match Linear.solveArr rows.length m A b with
      | .inl x => some (Linear.Arr.toVec m x)
      | .inr _ => none := rfl
  have hbv : Linear.Arr.toVec rows.length b = fun i => (rows.get i) (Fin.last m) := by
    funext i
    simp [Linear.Arr.toVec, hb, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have hlast : ∀ row ∈ rows, row (Fin.last m) = 0 := by
    have h4 := flatQS_spec k (Fin.snoc g 0 : Fin (m + 1) → LvlK K k) (Fin.snoc 0 1)
    rw [combQK_snocS] at h4
    have hz : combQK (0 : Fin m → ℚ) g + ((1 : ℚ) : LvlK K k) * 0 = 0 := by simp [combQK]
    intro row hrow
    have := (h4.mp hz) row hrow
    rw [Fin.sum_univ_castSucc] at this
    simpa using this
  have hb0 : Linear.Arr.toVec rows.length b = 0 := by
    rw [hbv]; funext i; exact hlast _ (List.get_mem _ _)
  have he := Linear.solveArr_eq rows.length m A b
  rw [hb0, solve_zero] at he
  rw [hspan]
  cases hs : Linear.solveArr rows.length m A b with
  | inl x => rw [hs] at he; simp only [Sum.map_inl, Sum.inl.injEq] at he; simp only [he]
  | inr y => rw [hs] at he; simp at he

/-- The ledger's integral solution for a zero target exists (exit `"genE: ledger"`'s second try). -/
theorem solveZ_zero (σ : List K) (L : List (LedgerE K)) :
    solveZ σ L 0 = some ((List.finRange (L.map (·.a σ)).length).map fun _ => 0) := by
  unfold solveZ
  dsimp only
  rw [show (LvlK.cst 0 (0 : K)) = 0 from map_zero _, spanQS_zero]
  simp
end


/-! ## L7: the walk does not see ledger entries appended after a visit -/

section Prefix

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem zip_append_of_le {α β : Type} : ∀ (L R : List α) (m : List β), m.length ≤ L.length →
    (L ++ R).zip m = L.zip m
  | [], R, [], _ => by simp
  | [], R, _ :: _, h => by simp at h
  | a :: L, R, [], _ => by simp
  | a :: L, R, b :: m, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.cons.injEq, true_and]
    exact zip_append_of_le L R m (by simpa using h)

theorem natDegree_one' {R : Type} [Field R] [DecidableEq R] : (1 : CPolynomial R).natDegree = 0 := by
  have := natDegree_C (R := R) 1
  first | (rw [show (1 : CPolynomial R) = C 1 from rfl]; exact this) | (simpa using this)

theorem constOfK_cst : ∀ (n : ℕ) (c : K), constOfK (LvlK.cst n c) = some c
  | 0, c => by
    have hn : (show Frac K from LvlK.cst 0 c).1.num = C c := rfl
    have hd : (show Frac K from LvlK.cst 0 c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self]
  | n + 1, c => by
    have hn : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.num = C (LvlK.cst n c) := rfl
    have hd : (show Frac (LvlK K n) from LvlK.cst (n + 1) c).1.den = 1 := rfl
    unfold constOfK
    simp only [hn, hd, natDegree_C, natDegree_one', coeff_C, coeff_one, ite_true, div_one, and_self,
      constOfK_cst n c]

theorem visitC_of_visited {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {a : AnnC K} (hg : s.get p = none) (hv : VisitedC σ L sub s p a s') :
    visitC σ L sub s p a = .ok s' := by
  have hg' : (s.get p).isSome = false := by simp [hg]
  cases hv with
  | x hn => simp [visitC, hg', hn, pure, Except.pure]
  | cst c hn => simp [visitC, hg', hn, pure, Except.pure]
  | add b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | mul b c vb vc hn hb hc =>
    simp [visitC, hg', hn, StC.getE, hb, hc, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | neg b vb hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | inv b vb hn hb h0 =>
    simp [visitC, hg', hn, StC.getE, hb, h0, bind, Except.bind, pure, Except.pure]
  | zpow b z vb hn hb h0 =>
    have : ¬(z < 0 ∧ vb = 0) := fun h => h0 h.1 h.2
    simp [visitC, hg', hn, StC.getE, hb, this, bind, Except.bind, pure, Except.pure]
  | genL b vb hv0 h hn hb =>
    simp [visitC, hg', hn, StC.getE, hb, hv0, bind, Except.bind, pure, Except.pure]
  | genE b vb d c q m hn hb hd hl hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    simp [visitC, hg', hn, StC.getE, hb, hd, h1, h2, h3, hq, bind, Except.bind, pure, Except.pure, map_mul]
  | rwE b vb k m q hn hb hl hvq hq =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hc : constOfK (vb - combZ (vecOf k s.n) s.T.theta) = some q := by
      rw [hvq, add_sub_cancel_left]; exact constOfK_cst _ _
    simp [visitC, hg', hn, StC.getE, hb, h1, h2, h3, hc, hq, bind, Except.bind, pure, Except.pure]
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    obtain ⟨h1, h2, h3⟩ := hl
    have hp : npowB vb N = LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad := by
      rw [npowB_eq]; exact hpow
    simp [visitC, hg', hn, StC.getE, hb, hv0, hN, h1, h2, h3, hp, bind, Except.bind, pure, Except.pure,
      map_sub, map_div₀]


theorem VisitedC.append {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K)) {sub : List (ExprK K)}
    {s s' : StC K} {p : ℕ} {a : AnnC K} (hv : VisitedC σ L sub s p a s') :
    VisitedC σ (L ++ R) sub s p a s' := by
  have key : ∀ m : List ℤ, m.length ≤ L.length →
      combA σ (L ++ R) m = combA σ L m ∧ combB σ (L ++ R) m = combB σ L m ∧
        absEven (L ++ R) m = absEven L m := fun m hm =>
    ⟨by simp [combA, zip_append_of_le L R m hm], by simp [combB, zip_append_of_le L R m hm],
      by simp [absEven, zip_append_of_le L R m hm]⟩
  have hlen : ∀ (k m : List ℤ), lenOK s L k m → lenOK s (L ++ R) k m := by
    rintro k m ⟨h1, h2, h3⟩
    exact ⟨h1, by simp; omega, by rw [(key m h2).2.2]; exact h3⟩
  cases hv with
  | x hn => exact .x hn
  | cst c hn => exact .cst c hn
  | add b c vb vc hn hb hc => exact .add b c vb vc hn hb hc
  | mul b c vb vc hn hb hc => exact .mul b c vb vc hn hb hc
  | neg b vb hn hb => exact .neg b vb hn hb
  | inv b vb hn hb h0 => exact .inv b vb hn hb h0
  | zpow b z vb hn hb h0 => exact .zpow b z vb hn hb h0
  | genL b vb hv0 h hn hb => exact .genL b vb hv0 h hn hb
  | genE b vb d c q m hn hb hd hl hq =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.genE (σ := σ) (L := L ++ R) b vb d c q m hn hb hd (hlen c m hl) (by rw [hA]; exact hq)
    rwa [hB] at this
  | rwE b vb k m q hn hb hl hvq hq =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.rwE (σ := σ) (L := L ++ R) b vb k m q hn hb (hlen k m hl) hvq (by rw [hA]; exact hq)
    rwa [hB] at this
  | rwL b vb N k m hn hb hv0 hN hl hpow =>
    obtain ⟨hA, hB, -⟩ := key m hl.2.1
    have := VisitedC.rwL (σ := σ) (L := L ++ R) b vb N k m hn hb hv0 hN (hlen k m hl) (by rw [hB]; exact hpow)
    rwa [hA] at this

/-- **A visit does not see ledger entries appended after it** (L7). -/
theorem visitC_append' {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K))
    {sub : List (ExprK K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : visitC σ L sub s p a = .ok s') : visitC σ (L ++ R) sub s p a = .ok s' := by
  by_cases hw : ∃ u hh, a = .genW u hh
  · obtain ⟨u, hh, rfl⟩ := hw
    simpa [visitC] using h
  · push Not at hw
    obtain ⟨hg, hv⟩ := visitC_ok (fun u hh => hw u hh) h
    exact visitC_of_visited hg (hv.append R)

end Prefix


/-! ## L7: the walk along a pass -/

section Walk

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem foldlM_except_mono {α β ε : Type} (f g : α → β → Except ε α)
    (hfg : ∀ x y z, f x y = .ok z → g x y = .ok z) :
    ∀ (l : List β) (x z : α), l.foldlM f x = .ok z → l.foldlM g x = .ok z := by
  intro l
  induction l with
  | nil => intro x z h; exact h
  | cons y l ih =>
    intro x z h
    rw [List.foldlM_cons] at h ⊢
    cases hv : f x y with
    | error m => rw [hv] at h; cases h
    | ok x1 =>
      rw [hv] at h
      rw [hfg x y x1 hv]
      exact ih x1 z h

theorem walkC_go_append {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K)) {sub : List (ExprK K)}
    (vs : List (ℕ × AnnC K)) (s s' : StC K)
    (h : vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) s = .ok s') :
    vs.foldlM (fun s pa => visitC σ (L ++ R) sub s pa.1 pa.2) s = .ok s' :=
  foldlM_except_mono _ _ (fun _ _ _ hv => visitC_append' R hv) vs s s' h

/-- **The walk does not see ledger entries appended later** (L7). -/
theorem walkC_append {σ : List K} {L : List (LedgerE K)} (R : List (LedgerE K)) {sub : List (ExprK K)}
    {vs : List (ℕ × AnnC K)} {s : StC K} (h : walkC σ L sub vs = .ok s) :
    walkC σ (L ++ R) sub vs = .ok s :=
  walkC_go_append R vs _ _ h

/-- One more visit at the end of a walk. -/
theorem walkC_snoc {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {vs : List (ℕ × AnnC K)}
    {s s' : StC K} {p : ℕ} {a : AnnC K} (h : walkC σ L sub vs = .ok s)
    (hv : visitC σ L sub s p a = .ok s') : walkC σ L sub (vs ++ [(p, a)]) = .ok s' := by
  unfold walkC at h ⊢
  rw [List.foldlM_append, h]
  simp only [List.foldlM_cons, List.foldlM_nil]
  show (Except.ok s >>= fun x => (visitC σ L sub x p a >>= pure)) = _
  simp only [bind, Except.bind, hv, pure, Except.pure]

end Walk


/-! ## L7: the replay invariant along pass 1 -/

section Replay

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The builder's visits replay through the checker's walk, with the ledger as it stands. -/
def WInv (cf : BCfg K₀ K) (sub : List (ExprK K)) (b : BSt K₀ K) : Prop :=
  walkC cf.σ b.L sub b.anns = .ok b.s

theorem apply_fields {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
    visitC cf.σ L sub b.s p a = .ok b'.s ∧ b'.anns = b.anns ++ [(p, a)] ∧ b'.L = L := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem apply_winv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hw : WInv cf sub b) (hL : ∃ R, L = b.L ++ R)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') : WInv cf sub b' := by
  obtain ⟨hv, ha, hl⟩ := apply_fields h
  obtain ⟨R, rfl⟩ := hL
  unfold WInv at hw ⊢
  rw [ha, hl]
  exact walkC_snoc (walkC_append R hw) hv

theorem logConstAnn_ext {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    ∃ R, L' = b.L ++ R := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨_, rfl⟩)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨[], by simp⟩)
    | (cases h; done)
    | skip

theorem logRw_winv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hw : WInv cf sub b) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    WInv cf sub b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals exact apply_winv hw (logConstAnn_ext ‹logConstAnn _ _ _ _ _ = Except.ok _›) h

theorem bstep_go_winv {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (hw : WInv cf sub b) (h : bstep cf rn sub sub0 b p = .go b') :
    WInv cf sub b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (refine apply_winv hw ?_ h; first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩)
    | exact logRw_winv hw h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       have hW := apply_winv hw ⟨[], (List.append_nil _).symm⟩
         ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       exact hW)
    | (refine logRw_winv (foldl_go_inv _ (WInv cf sub) ?_ _ _ ?_ _ ‹List.foldl _ _ _ = BR.go _›) h
       · intro acc u hacc bb' hf
         cases acc with
         | go bb =>
           dsimp only at hf
           split at hf
           · exact hacc _ (by rw [hf])
           · split at hf
             · exact hacc _ (by rw [hf])
             · split at hf
               · rename_i s' hvis
                 cases hf
                 have hW : WInv cf sub bb := hacc bb rfl
                 exact walkC_snoc hW hvis
               · cases hf
         | _ => simp at hf
       · intro bb hbb; cases hbb; exact hw)
    | skip
  all_goals done

end Replay


/-! ## Children first (ported from `Risch.Build`'s `posOf_child_lt` to `ExprK`) -/

section Order

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

def ChildrenFirstK (l : List (ExprK K)) : Prop :=
  ∀ i (hi : i < l.length), ∀ c ∈ l[i].children, c ∈ l.take i

theorem ChildrenFirstK.ins {l : List (ExprK K)} (h : ChildrenFirstK l) {e : ExprK K}
    (hc : ∀ c ∈ e.children, c ∈ l) : ChildrenFirstK (ExprK.ins e l) := by
  unfold ExprK.ins
  split_ifs with he
  · exact h
  · intro i hi c hci
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [List.getElem_append_left hi'] at hci
      rw [List.take_append_of_le_length hi'.le]
      exact h i hi' c hci
    · rw [List.getElem_append_right (le_refl _)] at hci
      simp only [Nat.sub_self, List.getElem_cons_zero] at hci
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
      exact hc c hci

theorem ExprK.nodup_ins' {l : List (ExprK K)} (h : l.Nodup) (e : ExprK K) : (ExprK.ins e l).Nodup := by
  unfold ExprK.ins
  split_ifs with he
  · exact h
  · exact List.nodup_append.mpr ⟨h, List.nodup_singleton e, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; rintro rfl; exact he ha⟩

theorem ExprK.nodup_post' (e : ExprK K) : ∀ acc : List (ExprK K), acc.Nodup → (e.post acc).Nodup := by
  induction e with
  | x | cst _ => intro acc h; exact ExprK.nodup_ins' h _
  | add a b iha ihb | mul a b iha ihb => intro acc h; exact ExprK.nodup_ins' (ihb _ (iha _ h)) _
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h; exact ExprK.nodup_ins' (ih _ h) _

theorem ExprK.nodup_subterms' (e : ExprK K) : e.subterms.Nodup :=
  ExprK.nodup_post' e [] List.nodup_nil

theorem ExprK.childrenFirst_post (e : ExprK K) :
    ∀ acc : List (ExprK K), ChildrenFirstK acc → ChildrenFirstK (e.post acc) := by
  induction e with
  | x | cst _ => intro acc h; exact h.ins (by simp [ExprK.children])
  | add a b iha ihb | mul a b iha ihb =>
    intro acc h
    refine (ihb _ (iha _ h)).ins ?_
    simp only [ExprK.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · rw [ExprK.mem_post]; exact .inl ((ExprK.mem_post _ _).mpr (.inr (ExprK.mem_allSub_self _)))
    · rw [ExprK.mem_post]; exact .inr (ExprK.mem_allSub_self _)
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro acc h
    refine (ih _ h).ins ?_
    simp only [ExprK.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl
    rw [ExprK.mem_post]; exact .inr (ExprK.mem_allSub_self _)

theorem ExprK.childrenFirst_subterms (e : ExprK K) : ChildrenFirstK e.subterms :=
  ExprK.childrenFirst_post e [] (fun i hi => absurd hi (Nat.not_lt_zero _))

/-- In the subterm list, a child's position is smaller than its parent's. -/
theorem posOf_child_ltK {e : ExprK K} {p : ℕ} (hp : p < e.subterms.length) {c : ExprK K}
    (hc : c ∈ e.subterms[p].children) : posOf e.subterms c < p := by
  have hm := ExprK.childrenFirst_subterms e p hp c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hm
  unfold posOf
  rw [(ExprK.nodup_subterms' e).idxOf_getElem]
  exact lt_of_lt_of_le hj (Nat.min_le_left _ _)

end Order


/-! ## L7: coverage along pass 1 -/

section Cover

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem StC.isSome_get_iff (s : StC K) (q : ℕ) : (s.get q).isSome ↔ q ∈ s.val.map Prod.fst := by
  unfold StC.get
  rw [Option.isSome_map, List.find?_isSome]
  simp

/-- A witness generator's annotation. -/
def AnnC.isW : AnnC K → Bool
  | .genW .. => true
  | _ => false

/-- A visit's effect on the visited positions. -/
theorem visitC_fst_of {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (h : visitC σ L sub s p a = .ok s') :
    s'.val.map Prod.fst = s.val.map Prod.fst ++ (if a.isW then [] else [p]) := by
  cases a with
  | genW u hh =>
    simp only [visitC] at h
    by_cases h0 : LW.eval s.n u = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [h0, pure, Except.pure] at h; subst h
      simp [StC.pushW, List.map_map, Function.comp_def, AnnC.isW]
  | _ =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv <;> simp [StC.set, StC.push, List.map_map, Function.comp_def, AnnC.isW]

end Cover


section CoverStep

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem apply_fst {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') (hw : a.isW = false) :
    b'.s.val.map Prod.fst = b.s.val.map Prod.fst ++ [p] := by
  obtain ⟨hv, -, -⟩ := apply_fields h
  rw [visitC_fst_of hv, hw]; rfl

theorem logRw_fst {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') :
    b'.s.val.map Prod.fst = b.s.val.map Prod.fst ++ [p] := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first | exact apply_fst h rfl | skip
  all_goals
    obtain ⟨N', k', m', hh⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    exact (‹∀ (N' : ℕ) (k' m' : List ℤ), _ = AnnC.rwL N' k' m' → False› _ _ _ hh).elim

/-- **A step of the pass visits its position** (and keeps the earlier ones). -/
theorem bstep_go_fst {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    b'.s.val.map Prod.fst = b.s.val.map Prod.fst ++ [p] := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact apply_fst h rfl
    | exact logRw_fst h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       have hF := apply_fst ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _› (by
         rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [hm] <;> rfl)
       exact hF)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals
    rw [logRw_fst h]
    congr 1
    refine foldl_go_inv _ (fun bb : BSt K₀ K => bb.s.val.map Prod.fst = b.s.val.map Prod.fst) ?_ _ _ ?_ _
      ‹List.foldl _ _ _ = BR.go _›
    · intro acc u hacc bb' hf
      cases acc with
      | go bb =>
        dsimp only at hf
        split at hf
        · exact hacc _ (by rw [hf])
        · split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · rename_i s' hvis
              cases hf
              have h1 := hacc bb rfl
              have h2 := visitC_fst_of hvis
              simp only [AnnC.isW, ite_true, List.append_nil] at h2
              simp only [h2, h1]
            · cases hf
      | _ => simp at hf
    · intro bb hbb; cases hbb; rfl

end CoverStep


/-! ## L7: the ledger along pass 1 -/

section LedgerInv

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- An annotation's ledger coefficients. -/
def AnnC.ms : AnnC K → Option (List ℤ)
  | .genE _ _ _ m | .rwE _ m | .rwL _ _ m => some m
  | _ => none

/-- Entry `i` has a visit using it alone among the log entries, with an odd coefficient, and the
visit's coefficients fit the ledger. -/
def LoneAt (L : List (LedgerE K)) (vs : List (ℕ × AnnC K)) (i : ℕ) : Prop :=
  ∃ pa ∈ vs, ∃ m, pa.2.ms = some m ∧ m.length ≤ L.length ∧ m.getD i 0 % 2 ≠ 0 ∧
    ∀ j < L.length, j ≠ i → isLogAt L j = true → m.getD j 0 = 0

theorem LoneAt.mono {L : List (LedgerE K)} {vs : List (ℕ × AnnC K)} {i : ℕ} (h : LoneAt L vs i)
    (ws : List (ℕ × AnnC K)) : LoneAt L (vs ++ ws) i := by
  obtain ⟨pa, hpa, m, h1, h2, h3, h4⟩ := h
  exact ⟨pa, List.mem_append_left _ hpa, m, h1, h2, h3, h4⟩

theorem isLogAt_append_lt {L R : List (LedgerE K)} {j : ℕ} (hj : j < L.length) :
    isLogAt (L ++ R) j = isLogAt L j := by
  simp [isLogAt, List.getElem?_append_left hj]

theorem LoneAt.append {L : List (LedgerE K)} {vs : List (ℕ × AnnC K)} {i : ℕ} (h : LoneAt L vs i)
    (R : List (LedgerE K)) : LoneAt (L ++ R) vs i := by
  obtain ⟨pa, hpa, m, h1, h2, h3, h4⟩ := h
  refine ⟨pa, hpa, m, h1, by simp; omega, h3, fun j hj hji hl => ?_⟩
  by_cases hjL : j < L.length
  · exact h4 j hjL hji (by rwa [isLogAt_append_lt hjL] at hl)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : m.length ≤ j)]

theorem oddLone_of_loneAt {L : List (LedgerE K)} {vs : List (ℕ × AnnC K)} {i : ℕ} (h : LoneAt L vs i) :
    oddLone L vs i = true := by
  obtain ⟨pa, hpa, m, h1, -, h3, h4⟩ := h
  unfold oddLone
  rw [List.any_eq_true]
  refine ⟨pa, hpa, ?_⟩
  have hodd : (m.getD i 0 % 2 != 0) = true := by simpa using h3
  have hall : ((List.range L.length).all fun j => j == i || !(isLogAt L j) || m.getD j 0 == 0) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    by_cases hji : j = i
    · simp [hji]
    · cases hl : isLogAt L j
      · simp
      · have := h4 j hj hji hl
        simp only [List.getD_eq_getElem?_getD] at this
        simp [this, hji]
  cases ha : pa.2 <;> simp only [AnnC.ms, ha, Option.some.injEq, reduceCtorEq] at h1 <;>
    (try subst h1) <;> simp only [hodd, hall, Bool.and_self]

end LedgerInv


section LedgerNew

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The exp entries' positions are exp entries. -/
theorem mem_exIdx {σ : List K} {L : List (LedgerE K)} {y : ℕ × K}
    (h : y ∈ L.zipIdx.filterMap fun ei => match ei.1 with
      | .expK j _ => some (ei.2, σ.getD j 0) | _ => none) : isLogAt L y.1 = false := by
  rw [List.mem_filterMap] at h
  obtain ⟨⟨e, i⟩, hm, he⟩ := h
  have hi := List.mem_zipIdx_iff_getElem?.mp hm
  cases e with
  | logK => simp at he
  | expK j a =>
    simp only [Option.some.injEq] at he
    subst he
    simp [isLogAt, hi]

/-- A new log entry's creation visit uses it alone, with coefficient `1`. -/
theorem loneAt_new {σ : List K} {L : List (LedgerE K)} {nE : List ℤ} (κ0 : K) (N : ℕ) (k : List ℤ)
    (p : ℕ) :
    let ex := L.zipIdx.filterMap fun ei => match ei.1 with
      | .expK j _ => some (ei.2, σ.getD j 0) | _ => none
    let lg := L.zipIdx.filterMap fun ei => match ei.1 with
      | .logK _ _ bb _ => some (ei.2, bb) | _ => none
    let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
      (List.range len).map fun i =>
        (((lg.zip lgm).find? (·.1.1 = i)).map (·.2)).getD
          ((((ex.zip exm).find? (·.1.1 = i)).map (·.2)).getD 0)
    LoneAt (L ++ [LedgerE.logK L.length 1 κ0 false])
      [(p, AnnC.rwL N k ((place [] nE (L ++ [LedgerE.logK L.length 1 κ0 false]).length).set L.length 1))]
      L.length := by
  intro ex lg place
  refine ⟨_, List.mem_singleton_self _, _, rfl, by simp [place], ?_, ?_⟩
  · simp [place, List.getD_eq_getElem?_getD]
  intro j hj hji hl
  have hjL : j < L.length := by simp at hj; omega
  rw [isLogAt_append_lt hjL] at hl
  have hjr : j < (L ++ [LedgerE.logK L.length 1 κ0 false]).length := by simp; omega
  simp only [place, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
    List.zip_nil_right, List.find?_nil, Option.map_none, Option.getD_none]
  rw [List.getElem?_map, List.getElem?_range hjr]
  simp only [Option.map_some, Option.getD_some]
  cases hf : (ex.zip nE).find? (·.1.1 = j) with
  | none => rfl
  | some y =>
    exfalso
    have hy := List.mem_of_find?_eq_some hf
    have hyj := List.find?_some hf
    simp only [decide_eq_true_eq] at hyj
    have := mem_exIdx (List.of_mem_zip hy).1
    rw [hyj, hl] at this
    cases this

end LedgerNew


section LedgerInv2

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- An entry's index. -/
def LedgerE.idx {X : Type} : LedgerE X → ℕ
  | .logK i .. | .expK i _ => i

/-- The ledger along pass 1: within `J`, entry `i` at index `i`, log entries exact with nonzero data,
each with a lone odd use. -/
def LInv (J : ℕ) (b : BSt K₀ K) : Prop :=
  b.L.length ≤ J ∧ (∀ (i : ℕ) (e : LedgerE K), b.L[i]? = some e → e.idx = i) ∧
  (∀ e ∈ b.L, ∀ i c bb ab, e = LedgerE.logK i c bb ab → ab = false ∧ c ≠ 0 ∧ bb ≠ 0) ∧
  (∀ i < b.L.length, isLogAt b.L i = true → LoneAt b.L b.anns i)

theorem LInv.same {J : ℕ} {b b' : BSt K₀ K} (h : LInv J b) (hL : b'.L = b.L)
    (ha : ∃ ws, b'.anns = b.anns ++ ws) : LInv J b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ws, hws⟩ := ha
  unfold LInv
  rw [hL]
  exact ⟨h1, h2, h3, fun i hi hl => by rw [hws]; exact (h4 i hi hl).mono ws⟩

theorem LInv.newE {J : ℕ} {b b' : BSt K₀ K} (h : LInv J b) (hJ : b.L.length < J) (a : K)
    (hL : b'.L = b.L ++ [LedgerE.expK b.L.length a]) (ha : ∃ ws, b'.anns = b.anns ++ ws) :
    LInv J b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ws, hws⟩ := ha
  unfold LInv
  rw [hL, hws]
  refine ⟨by simp; omega, fun i e he => ?_, fun e he i c bb ab hab => ?_, fun i hi hl => ?_⟩
  · by_cases hi : i < b.L.length
    · rw [List.getElem?_append_left hi] at he; exact h2 i e he
    · rw [List.getElem?_append_right (by omega)] at he
      have : i - b.L.length = 0 := by
        by_contra hne
        simp [List.getElem?_eq_none (by simp; omega : [LedgerE.expK b.L.length a].length ≤ i - b.L.length)] at he
      rw [this] at he; simp at he; subst he; simp [LedgerE.idx]; omega
  · rcases List.mem_append.mp he with he | he
    · exact h3 e he i c bb ab hab
    · simp at he; subst he; cases hab
  · by_cases hiL : i < b.L.length
    · rw [isLogAt_append_lt hiL] at hl
      exact ((h4 i hiL hl).append _).mono ws
    · have : i = b.L.length := by simp at hi; omega
      subst this
      simp [isLogAt] at hl

theorem LInv.newLog {J : ℕ} {b b' : BSt K₀ K} (h : LInv J b) (hJ : b.L.length < J) (κ0 : K)
    (hκ : κ0 ≠ 0) (hL : b'.L = b.L ++ [LedgerE.logK b.L.length 1 κ0 false])
    (x : ℕ × AnnC K) (ha : b'.anns = b.anns ++ [x])
    (hlone : LoneAt (b.L ++ [LedgerE.logK b.L.length 1 κ0 false]) [x] b.L.length) : LInv J b' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold LInv
  rw [hL, ha]
  refine ⟨by simp; omega, fun i e he => ?_, fun e he i c bb ab hab => ?_, fun i hi hl => ?_⟩
  · by_cases hi : i < b.L.length
    · rw [List.getElem?_append_left hi] at he; exact h2 i e he
    · rw [List.getElem?_append_right (by omega)] at he
      have : i - b.L.length = 0 := by
        by_contra hne
        simp [List.getElem?_eq_none (by simp; omega :
          [LedgerE.logK b.L.length 1 κ0 false].length ≤ i - b.L.length)] at he
      rw [this] at he; simp at he; subst he; simp [LedgerE.idx]; omega
  · rcases List.mem_append.mp he with he | he
    · exact h3 e he i c bb ab hab
    · simp at he; subst he; cases hab; exact ⟨rfl, one_ne_zero, hκ⟩
  · by_cases hiL : i < b.L.length
    · rw [isLogAt_append_lt hiL] at hl
      exact ((h4 i hiL hl).append _).mono [x]
    · have : i = b.L.length := by simp at hi; omega
      subst this
      obtain ⟨pa, hpa, m, hm⟩ := hlone
      exact ⟨pa, List.mem_append_right _ hpa, m, hm⟩

theorem loneAt_unit (L : List (LedgerE K)) (κ : K) (N : ℕ) (k : List ℤ) (p : ℕ) :
    LoneAt (L ++ [LedgerE.logK L.length 1 κ false]) [(p, AnnC.rwL N k (unitV (L.length + 1) L.length 1))]
      L.length := by
  refine ⟨_, List.mem_singleton_self _, _, rfl, by simp [unitV], ?_, fun j _ hj _ => ?_⟩
  · simp [unitV, List.getD_eq_getElem?_getD]
  · simp only [unitV, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hjl : j < L.length + 1
    · rw [List.getElem?_range hjl]; simp [hj]
    · rw [List.getElem?_eq_none (by simpa using hjl)]; rfl

theorem logConstAnn_ledger {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} (hκ : κ ≠ 0)
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    L' = b.L ∨ (b.L.length < cf.J ∧ ∃ κ0, κ0 ≠ 0 ∧ L' = b.L ++ [LedgerE.logK b.L.length 1 κ0 false] ∧
      ∀ p, LoneAt L' [(p, a)] b.L.length) := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .inl rfl)
    | (cases h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, -⟩ := h
       exact .inr ⟨‹_›, κ, hκ, rfl, fun p => loneAt_unit _ κ N k p⟩)
    | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    refine .inr ⟨‹_›, _, ?_, rfl, fun p => loneAt_new _ N k p⟩
  all_goals first
    | exact hκ
    | (intro h0
       have hh := (‹_ ∧ _ * _ = κ›).2
       rw [h0, zero_mul] at hh
       exact hκ hh.symm)


theorem radProdK_ne_zero {n m : ℕ} (T : TowerK K n) (k : Fin n → ℤ) : radProdK k T.rad ≠ 0 := by
  unfold radProdK
  exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (TowerK.rad_specS T j).1

theorem kappa_ne_zero {n : ℕ} {T : TowerK K n} {v : LvlK K n} (hv : v ≠ 0) {N : ℕ} {k : Fin n → ℤ} {κ : K}
    (h : constOfK (npowB v N / radProdK k T.rad) = some κ) : κ ≠ 0 := by
  intro h0
  have hc := constOfK_spec h
  rw [h0, map_zero, eq_comm, div_eq_zero_iff, npowB_eq] at hc
  rcases hc with hc | hc
  · exact hv (pow_eq_zero_iff'.mp hc).1
  · exact radProdK_ne_zero (m := 0) T k hc

theorem StC.get_pushW (s : StC K) (st : StepK K s.n) (h : K) (q : ℕ) :
    (s.pushW st h).get q = (s.get q).map LvlK.up := by
  simp [StC.pushW, StC.get, List.find?_map, Function.comp_def]


theorem visitC_genW_eq {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {u : LW K} {hh : K} (h : visitC σ L sub s p (.genW u hh) = .ok s') : ∃ st, s' = s.pushW st hh := by
  simp only [visitC] at h
  by_cases h0 : LW.eval s.n u = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h0, pure, Except.pure] at h; exact ⟨_, h.symm⟩

theorem logRw_linv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hl : LInv cf.J b) (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : LInv cf.J b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨-, ha, hL⟩ := apply_fields h
    have hκ := kappa_ne_zero (hv _ ‹b.s.get (posOf sub c) = some _›) ‹constOfK _ = some _›
    rcases logConstAnn_ledger hκ ‹logConstAnn _ _ _ _ _ = Except.ok _› with hs | ⟨hJ, κ0, hκ0, hL', hlone⟩
    · exact hl.same (hL.trans hs) ⟨_, ha⟩
    · exact hl.newLog hJ κ0 hκ0 (hL.trans hL') _ ha (hL' ▸ hlone p)

theorem bstep_go_linv {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (hl : LInv cf.J b) (h : bstep cf rn sub sub0 b p = .go b') :
    LInv cf.J b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact hl.same (apply_fields h).2.2 ⟨_, (apply_fields h).2.1⟩
    | exact hl.newE ‹_› _ (apply_fields h).2.2 ⟨_, (apply_fields h).2.1⟩
    | (refine logRw_linv hl ?_ h
       intro v hv'
       revert hv'
       rw [‹b.s.get (posOf sub _) = some _›]
       intro hv'
       rw [← Option.some.inj hv']
       assumption)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       have hI := hl.same (apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2
         ⟨_, (apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.1⟩
       exact hI)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | skip
  all_goals
    refine logRw_linv ?_ ?_ h
    · refine (foldl_go_inv _ (fun bb : BSt K₀ K => LInv cf.J bb ∧
        ∀ q v, bb.s.get q = some v → (∀ v0, b.s.get q = some v0 → v0 ≠ 0) → v ≠ 0) ?_ _ _ ?_ _
        ‹List.foldl _ _ _ = BR.go _›).1
      · intro acc u hacc bb' hf
        cases acc with
        | go bb =>
          dsimp only at hf
          split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · exact hacc _ (by rw [hf])
            · split at hf
              · rename_i s' hvis
                cases hf
                obtain ⟨h1, h2⟩ := hacc bb rfl
                obtain ⟨st, rfl⟩ := visitC_genW_eq hvis
                refine ⟨h1.same rfl ⟨_, rfl⟩, fun q v hv' hq => ?_⟩
                rw [StC.get_pushW] at hv'
                cases hg : bb.s.get q with
                | none => rw [hg] at hv'; cases hv'
                | some v0 =>
                  rw [hg] at hv'
                  have hv2 : LvlK.up v0 = v := Option.some.inj hv'
                  rw [← hv2]
                  exact (map_ne_zero LvlK.up).mpr (h2 q v0 hg hq)
              · cases hf
        | _ => simp at hf
      · intro bb hbb; cases hbb
        exact ⟨hl.same rfl ⟨[], by simp⟩, fun q v hv' hq => hq v hv'⟩
    · intro v hv'
      refine (foldl_go_inv _ (fun bb : BSt K₀ K => LInv cf.J bb ∧
        ∀ q v, bb.s.get q = some v → (∀ v0, b.s.get q = some v0 → v0 ≠ 0) → v ≠ 0) ?_ _ _ ?_ _
        ‹List.foldl _ _ _ = BR.go _›).2 _ v hv' ?_
      · intro acc u hacc bb' hf
        cases acc with
        | go bb =>
          dsimp only at hf
          split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · exact hacc _ (by rw [hf])
            · split at hf
              · rename_i s' hvis
                cases hf
                obtain ⟨h1, h2⟩ := hacc bb rfl
                obtain ⟨st, rfl⟩ := visitC_genW_eq hvis
                refine ⟨h1.same rfl ⟨_, rfl⟩, fun q v hv' hq => ?_⟩
                rw [StC.get_pushW] at hv'
                cases hg : bb.s.get q with
                | none => rw [hg] at hv'; cases hv'
                | some v0 =>
                  rw [hg] at hv'
                  have hv2 : LvlK.up v0 = v := Option.some.inj hv'
                  rw [← hv2]
                  exact (map_ne_zero LvlK.up).mpr (h2 q v0 hg hq)
              · cases hf
        | _ => simp at hf
      · intro bb hbb; cases hbb
        exact ⟨hl.same rfl ⟨[], by simp⟩, fun q v hv' hq => hq v hv'⟩
      · intro v0 hv0
        revert hv0
        rw [‹b.s.get (posOf sub _) = some _›]
        intro hv0
        rw [← Option.some.inj hv0]
        assumption

end LedgerInv2


/-! ## L1: the tower of pass 1 is regular -/

section Regular

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem regular_snoc {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {st : StepK K n}
    (h : spanQS T.w (stepTargetS T st) = none) : IsRegularTowerK (T.snoc st) :=
  ((stepCheckS_spec T hT st).1).mp (by unfold stepCheckS; rw [h]; rfl)

theorem spanQS_none_iff {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) :
    spanQS g f = none ↔ ∀ r, combQK r g ≠ f := by
  constructor
  · exact (spanQS_spec g f).2
  · intro h
    cases hs : spanQS g f with
    | none => rfl
    | some r => exact absurd ((spanQS_spec g f).1 r hs) (h r)

/-- A rescaled, re-based exp generator stays outside the span when the argument's derivative is. -/
theorem spanQS_exp_arg {n : ℕ} (T : TowerK K n) (v : LvlK K n) (q : K) (c : Fin n → ℤ) {d : ℕ} (hd : d ≠ 0)
    (h : spanQS T.w (T.D v) = none) :
    spanQS T.w (T.D ((v - LvlK.cst n q + combZ c T.theta) / ((d : ℕ) : LvlK K n))) = none := by
  rw [spanQS_none_iff] at h ⊢
  intro r hr
  have hd' : ((d : ℕ) : LvlK K n) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hnum : T.D (v - LvlK.cst n q + combZ c T.theta) = T.D v + combQK (fun j => (c j : ℚ)) T.w := by
    rw [Derivation.map_add, Derivation.map_sub, StructureK.D_cst, sub_zero, combZ, D_combQKS]
    congr 1; unfold combQK; exact Finset.sum_congr rfl fun j _ => by simp only [TowerK.D_thetaS]
  have hdiv : ∀ x : LvlK K n, T.D (x / ((d : ℕ) : LvlK K n)) = T.D x / ((d : ℕ) : LvlK K n) := by
    intro x
    have hn : T.D ((d : ℕ) : LvlK K n) = 0 := by
      have := Run.deriv_ratCast (L := LvlK K n) (d : ℚ); simpa using this
    have key : T.D x = T.D (((d : ℕ) : LvlK K n) * (x / ((d : ℕ) : LvlK K n))) := by
      rw [mul_div_cancel₀ _ hd']
    rw [Derivation.leibniz, hn, smul_zero, add_zero, smul_eq_mul] at key
    rw [key, mul_div_cancel_left₀ _ hd']
  rw [hdiv, hnum] at hr
  apply h (fun j => (d : ℚ) * r j - (c j : ℚ))
  have : T.D v = ((d : ℕ) : LvlK K n) * combQK r T.w - combQK (fun j => (c j : ℚ)) T.w := by
    rw [hr]; field_simp; ring
  rw [this]
  unfold combQK
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring


theorem visitC_regular {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (hT : IsRegularTowerK s.T) (h : visitC σ L sub s p a = .ok s')
    (hL : ∀ hh b vb, vb ≠ 0 → a = .genL hh → sub[p]? = some (.log b) → s.get (posOf sub b) = some vb →
      spanQS s.T.w (s.T.D vb / vb) = none)
    (hE : ∀ d c q m b vb, a = .genE d c q m → sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb →
      spanQS s.T.w (s.T.D vb) = none)
    (hW : ∀ u hh, a = .genW u hh → spanQS s.T.w (s.T.D (u.eval s.n) / u.eval s.n) = none) :
    IsRegularTowerK s'.T := by
  cases a with
  | genW u hh =>
    simp only [visitC] at h
    by_cases h0 : LW.eval s.n u = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [h0, pure, Except.pure] at h; subst h
      exact regular_snoc hT (hW u hh rfl)
  | genL hh =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv with
    | genL b vb hv0 hh hn hb => exact regular_snoc hT (hL hh b vb hv0 rfl hn hb)
  | genE d c q m =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv with
    | genE b vb d c q m hn hb hd _ _ =>
      exact regular_snoc hT (spanQS_exp_arg s.T vb q _ hd (hE d c q m b vb rfl hn hb))
  | plain =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv <;> exact hT
  | rwE k m =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv; exact hT
  | rwL N k m =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv; exact hT

end Regular


section RegularStep

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem logRw_rinv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hT : IsRegularTowerK b.s.T) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    IsRegularTowerK b'.s.T := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨N', k', m', ha⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine visitC_regular hT (apply_fields h).1 ?_ ?_ ?_ <;> intros <;> simp_all

theorem bstep_go_rinv {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (hT : IsRegularTowerK b.s.T) (h : bstep cf rn sub sub0 b p = .go b') :
    IsRegularTowerK b'.s.T := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact logRw_rinv hT h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (refine visitC_regular hT (apply_fields h).1 ?_ ?_ ?_ <;> intros <;> simp_all; done)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hR := visitC_regular hT (apply_fields hap).1 (by intros; simp_all) (by intros; simp_all)
         (by intros; simp_all)
       exact hR)
    | skip
  all_goals
    refine logRw_rinv ?_ h
    refine foldl_go_inv _ (fun bb : BSt K₀ K => IsRegularTowerK bb.s.T) ?_ _ _ ?_ _
      ‹List.foldl _ _ _ = BR.go _›
    · intro acc u hacc bb' hf
      cases acc with
      | go bb =>
        dsimp only at hf
        split at hf
        · exact hacc _ (by rw [hf])
        · split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · rename_i s' hvis
              cases hf
              exact visitC_regular (hacc bb rfl) hvis (by intros; simp_all) (by intros; simp_all)
                (fun u' hh' ha => by cases ha; assumption)
            · cases hf
      | _ => simp at hf
    · intro bb hbb; cases hbb; exact hT

end RegularStep


/-! ## L7: pass 1's descent-free certificate passes the checker -/

section Pass1

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The invariants of pass 1 (all positions so far visited, in order). -/
def P1Inv (cf : BCfg K₀ K) (sub : List (ExprK K)) (l : List ℕ) (b : BSt K₀ K) : Prop :=
  WInv cf sub b ∧ LInv cf.J b ∧ IsRegularTowerK b.s.T ∧ b.s.val.map Prod.fst = l

theorem bpass_go_p1 (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (ps l : List ℕ) (b b' : BSt K₀ K), P1Inv cf sub l b → bpass.go cf rn sub sub0 ps b = .go b' →
      P1Inv cf sub (l ++ ps) b' := by
  intro ps
  induction ps with
  | nil => intro l b b' hb h; rw [bpass.go] at h; cases h; simpa using hb
  | cons p ps ih =>
    intro l b b' hb h
    rw [bpass.go] at h
    cases hst : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hst] at h
      obtain ⟨hw, hl, hr, hf⟩ := hb
      have := ih (l ++ [p]) b1 b' ⟨bstep_go_winv hw hst, bstep_go_linv hl hst, bstep_go_rinv hr hst,
        by rw [bstep_go_fst hst, hf]⟩ h
      simpa using this
    | _ => rw [hst] at h; cases h

theorem setFlags_self {L : List (LedgerE K)} {vs : List (ℕ × AnnC K)}
    (hf : ∀ i e, L[i]? = some e → ∀ j c bb ab, e = LedgerE.logK j c bb ab → ab = false ∧ oddLone L vs i = true) :
    setFlags L vs L = L := by
  unfold setFlags
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx]
  have he : L[i]? = some L[i] := List.getElem?_eq_getElem h2
  cases hL : L[i] with
  | logK j c bb ab =>
    obtain ⟨rfl, ho⟩ := hf i _ (hL ▸ he) j c bb ab rfl
    simp [ho]
  | expK j a => rfl


/-- **L7 (the reduced obligation, the lead 2026-11-27): pass 1's descent-free certificate passes the
checker.** -/
theorem pass1_cert_ok (cf : BCfg K₀ K) (rn : BRun K) (e₀ : ExprK K₀) (hσ : cf.σ.length = cf.J)
    {b1 : BSt K₀ K}
    (h : bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) = .go b1) :
    ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι)
      { b1.cert cf (e₀.mapC cf.ι).subterms with descent := none } = .ok o := by
  set sub := (e₀.mapC cf.ι).subterms with hsub
  have h0 : P1Inv cf sub [] (⟨StC.init, [], [], [], [], [], [], (some [] : Option (List (LedgerE K₀))).map
      fun L0 => (StC.init, [], L0), []⟩ : BSt K₀ K) :=
    ⟨rfl, ⟨Nat.zero_le _, fun i e he => by simp at he, fun e he => by simp at he,
      fun i hi => by simp at hi⟩, IsRegularTowerK.base, rfl⟩
  unfold bpass at h
  obtain ⟨hw, ⟨hJ, hidx, hdat, hlone⟩, hr, hf⟩ := bpass_go_p1 cf rn sub e₀.subterms _ [] _ _ h0 h
  simp only [List.nil_append] at hf
  -- the ledger's flags are unchanged
  have hflags : setFlags b1.L b1.anns b1.L = b1.L := by
    apply setFlags_self
    intro i e he j c bb ab hab
    subst hab
    have hmem : LedgerE.logK j c bb ab ∈ b1.L := List.mem_of_getElem? he
    have hi : i < b1.L.length := (List.getElem?_eq_some_iff.mp he).1
    refine ⟨(hdat _ hmem j c bb ab rfl).1, oddLone_of_loneAt (hlone i hi (by simp [isLogAt, he]))⟩
  have hcert : (b1.cert cf sub).visit = b1.anns ∧ (b1.cert cf sub).ledger = b1.L := by
    unfold BSt.cert; exact ⟨rfl, hflags⟩
  -- the checks
  have hlok : ledgerOK cf.J b1.L = true := by
    unfold ledgerOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hJ, fun ⟨e, i⟩ hm => ?_⟩
    have he := List.mem_zipIdx_iff_getElem?.mp hm
    have hix := hidx i e he
    cases e with
    | logK j c bb ab =>
      obtain ⟨-, hc, hb⟩ := hdat _ (List.mem_of_getElem? he) j c bb ab rfl
      simp only [LedgerE.idx] at hix
      simp [hix, hc, hb]
    | expK j a => simp only [LedgerE.idx] at hix; simp [hix]
  have hex : exactOK b1.L b1.anns = true := by
    unfold exactOK
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    cases he : b1.L[i]? with
    | none => rfl
    | some e =>
      cases e with
      | logK j c bb ab =>
        cases ab
        · exact oddLone_of_loneAt (hlone i hi (by simp [isLogAt, he]))
        · rfl
      | expK => rfl
  have hlen : b1.s.val.length = sub.length := by
    have := congrArg List.length hf; simpa using this
  have hne : 0 < sub.length := by
    obtain ⟨l, hl⟩ := ExprK.subterms_last (e₀.mapC cf.ι); rw [hsub, hl]; simp
  have hget : (b1.s.get (sub.length - 1)).isSome := by
    rw [StC.isSome_get_iff, hf]; simp; omega
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hget
  have hw' : walkC cf.σ b1.L (e₀.mapC cf.ι).subterms b1.anns = .ok b1.s := hw
  have hreg : regularS b1.s.T = true := (PF.regularS_iff _).mpr hr
  refine ⟨⟨b1.s.n, b1.s.T, b1.s.val, b1.s.sh, v, b1.L, none⟩, ?_⟩
  unfold repOfC
  simp only [hcert.1, hcert.2, hσ, ne_eq, not_true_eq_false, ↓reduceIte, hlok, Bool.not_true,
    Bool.false_eq_true, hex, bind, Except.bind, hw', ← hsub, hlen, StC.getE, hv, pure, Except.pure, hreg]
  rw [show walkC cf.σ b1.L sub b1.anns = .ok b1.s from hw]
  simp [hlen, hv, hreg]

end Pass1


/-! ## L1: pass 1's shifts are zero -/

section Shifts

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem visitC_sh_zero {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (hs : ∀ y ∈ s.sh, y = 0) (h : visitC σ L sub s p a = .ok s')
    (hL : ∀ hh, a = .genL hh → hh = 0) (hW : ∀ u hh, a = .genW u hh → hh = 0) : ∀ y ∈ s'.sh, y = 0 := by
  cases a with
  | genW u hh =>
    obtain ⟨st, rfl⟩ := visitC_genW_eq h
    intro y hy
    simp only [StC.pushW, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hs y hy
    · exact hW u _ rfl
  | _ =>
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
    cases hv <;> first
      | exact hs
      | (intro y hy
         simp only [StC.push, List.mem_append, List.mem_singleton] at hy
         rcases hy with hy | rfl
         · exact hs y hy
         · first | rfl | exact hL _ rfl)

end Shifts


section ShiftStep

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem lookD_nil {α : Type} (p : ℕ) (d : α) : lookD ([] : List (ℕ × α)) p d = d := rfl

theorem logRw_sinv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hs : ∀ y ∈ b.s.sh, y = 0) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    ∀ y ∈ b'.s.sh, y = 0 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨N', k', m', ha⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine visitC_sh_zero hs (apply_fields h).1 ?_ ?_ <;> intros <;> simp_all

theorem bstep_go_sinv {cf : BCfg K₀ K} {rn : BRun K} (hrn : rn.shift = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hs : ∀ y ∈ b.s.sh, y = 0)
    (h : bstep cf rn sub sub0 b p = .go b') : ∀ y ∈ b'.s.sh, y = 0 := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact logRw_sinv hs h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (refine visitC_sh_zero hs (apply_fields h).1 ?_ ?_ <;> intros <;> simp_all [lookD_nil]; done)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hS := visitC_sh_zero hs (apply_fields hap).1 (by intros; simp_all) (by intros; simp_all)
       exact hS)
    | skip
  all_goals
    refine logRw_sinv ?_ h
    refine foldl_go_inv _ (fun bb : BSt K₀ K => ∀ y ∈ bb.s.sh, y = 0) ?_ _ _ ?_ _ ‹List.foldl _ _ _ = BR.go _›
    · intro acc u hacc bb' hf
      cases acc with
      | go bb =>
        dsimp only at hf
        split at hf
        · exact hacc _ (by rw [hf])
        · split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · rename_i s' hvis
              cases hf
              exact visitC_sh_zero (hacc bb rfl) hvis (fun hh ha => by cases ha)
                (fun u' hh' ha => by cases ha; rw [hrn]; rfl)
            · cases hf
      | _ => simp at hf
    · intro bb hbb; cases hbb; exact hs

end ShiftStep


section Count

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem logConstAnn_grow {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    ∃ R, L' = b.L ++ R ∧ R.length ≤ 1 := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
       exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
       exact ⟨_, rfl, le_refl _⟩)
    | (cases h; done)

theorem logRw_grow {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') :
    ∃ R, b'.L = b.L ++ R ∧ R.length ≤ 1 := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    rw [(apply_fields h).2.2]
    exact logConstAnn_grow ‹logConstAnn _ _ _ _ _ = Except.ok _›

/-- **A step adds at most one ledger entry, and only at an exp or log position.** -/
theorem bstep_go_grow {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    ∃ R, b'.L = b.L ++ R ∧ R.length ≤ (match sub[p]? with
      | some (.exp _) | some (.log _) => 1 | _ => 0) := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (refine (fun hR => ?_) (logRw_grow h); obtain ⟨R, hR, hl⟩ := hR; refine ⟨R, hR, ?_⟩; simp_all; done)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (refine ⟨[], ?_, Nat.zero_le _⟩; rw [(apply_fields h).2.2, List.append_nil]; done)
    | (refine ⟨_, (apply_fields h).2.2, ?_⟩; simp_all; done)
    | skip
  all_goals first
    | (cases h
       have hL := (apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2
       exact ⟨[], by simpa using hL, Nat.zero_le _⟩)
    | skip
  all_goals
    obtain ⟨R, hR, hl⟩ := logRw_grow h
    refine ⟨R, ?_, ?_⟩
    swap; · simp_all
    rw [hR]
    congr 1
    refine foldl_go_inv _ (fun bb : BSt K₀ K => bb.L = b.L) ?_ _ _ ?_ _ ‹List.foldl _ _ _ = BR.go _›
    · intro acc u hacc bb' hf
      cases acc with
      | go bb =>
        dsimp only at hf
        split at hf
        · exact hacc _ (by rw [hf])
        · split at hf
          · exact hacc _ (by rw [hf])
          · split at hf
            · cases hf; exact hacc bb rfl
            · cases hf
      | _ => simp at hf
    · intro bb hbb; cases hbb; rfl



end Count



section NoInternal

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem apply_fail_visit {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {w : RefuseC} (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .fail w b') {s' : StC K}
    (hv : visitC cf.σ L sub b.s p a = .ok s') : False := by
  unfold BSt.apply at h; rw [hv] at h; cases h

theorem get_none_of_fst {s : StC K} {p : ℕ} (hf : s.val.map Prod.fst = List.range p) : s.get p = none := by
  cases h : s.get p with
  | none => rfl
  | some v =>
    have := (StC.isSome_get_iff s p).mp (by rw [h]; rfl)
    rw [hf, List.mem_range] at this; omega

theorem get_child {s : StC K} {e : ExprK K} {p : ℕ} (hf : s.val.map Prod.fst = List.range p)
    (hp : p < e.subterms.length) {c : ExprK K} (hc : c ∈ e.subterms[p].children) :
    ∃ v, s.get (posOf e.subterms c) = some v := by
  have hlt := posOf_child_ltK hp hc
  have : (s.get (posOf e.subterms c)).isSome := by
    rw [StC.isSome_get_iff, hf, List.mem_range]; exact hlt
  exact Option.isSome_iff_exists.mp this

theorem absEven_of_exact {L : List (LedgerE K)} (hL : ∀ e ∈ L, ∀ i c bb ab, e = LedgerE.logK i c bb ab → ab = false)
    (m : List ℤ) : absEven L m = true := by
  unfold absEven
  rw [List.all_eq_true]
  rintro ⟨e, z⟩ hez
  have he := (List.of_mem_zip hez).1
  cases e with
  | logK i c bb ab => rw [hL _ he i c bb ab rfl]; rfl
  | expK => rfl

theorem combA_eq_sum (σ : List K) (L : List (LedgerE K)) (m : List ℤ) (hm : m.length = L.length) :
    combA σ L m = ∑ j : Fin L.length, (m.getD j 0 : K) * (L.get j).a σ := by
  unfold combA
  induction L generalizing m with
  | nil => simp
  | cons e L ih =>
    cases m with
    | nil => simp at hm
    | cons z m =>
      simp only [List.zip_cons_cons, List.foldr_cons, List.length_cons] at hm ⊢
      rw [ih m (by simpa using hm), Fin.sum_univ_succ]
      simp

theorem solveZ_spec {σ : List K} {L : List (LedgerE K)} {Q : K} {m : List ℤ} (h : solveZ σ L Q = some m) :
    m.length = L.length ∧ combA σ L m = Q := by
  unfold solveZ at h
  dsimp only at h
  split at h
  · rename_i r hr
    split_ifs at h with hden
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp, ?_⟩
    have hc := (spanQS_spec _ _).1 r hr
    unfold combQK at hc
    have hc' : (∑ j, ((r j : ℚ) : K) * (L.map (·.a σ)).get j) = Q := by
      apply (LvlK.cst (K := K) 0).injective
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_ratCast]
    rw [combA_eq_sum _ _ _ (by simp), ← hc']
    simp only [List.all_eq_true, beq_iff_eq] at hden
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
    have hd := hden ((finCongr (by simp)) j) (List.mem_finRange _)
    have hr' : ((r ((finCongr (by simp)) j) : ℚ) : K) = (((r ((finCongr (by simp)) j)).num : ℤ) : K) := by
      rw [← Rat.cast_intCast, (Rat.den_eq_one_iff _).mp hd]
    rw [hr']
    simp [List.getD_eq_getElem?_getD, List.getElem_map]
    left; rfl
  · cases h

/-- Every child of the visited position has a value. -/
theorem child_val {sub : List (ExprK K)} {e : ExprK K} (hsub : sub = e.subterms) {s : StC K} {p : ℕ}
    (hf : s.val.map Prod.fst = List.range p) {node c : ExprK K} (hn : sub[p]? = some node)
    (hc : c ∈ node.children) : ∃ v, s.get (posOf sub c) = some v := by
  subst hsub
  obtain ⟨hp, hnode⟩ := List.getElem?_eq_some_iff.mp hn
  exact get_child hf hp (hnode ▸ hc)

/-- A plain visit of `x`, a constant, a sum, a product or a negation succeeds. -/
theorem plain_ok {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {e : ExprK K}
    (hsub : sub = e.subterms) {s : StC K} {p : ℕ} (hf : s.val.map Prod.fst = List.range p)
    {node : ExprK K} (hn : sub[p]? = some node)
    (hk : match node with | .x | .cst _ | .add _ _ | .mul _ _ | .neg _ => True | _ => False) :
    ∃ s', visitC σ L sub s p .plain = .ok s' := by
  have hg := get_none_of_fst hf
  cases node with
  | x => exact ⟨_, visitC_of_visited hg (.x hn)⟩
  | cst c => exact ⟨_, visitC_of_visited hg (.cst c hn)⟩
  | add a b =>
    obtain ⟨va, ha⟩ := child_val (c := a) hsub hf hn (by simp [ExprK.children])
    obtain ⟨vb, hb⟩ := child_val (c := b) hsub hf hn (by simp [ExprK.children])
    exact ⟨_, visitC_of_visited hg (.add a b va vb hn ha hb)⟩
  | mul a b =>
    obtain ⟨va, ha⟩ := child_val (c := a) hsub hf hn (by simp [ExprK.children])
    obtain ⟨vb, hb⟩ := child_val (c := b) hsub hf hn (by simp [ExprK.children])
    exact ⟨_, visitC_of_visited hg (.mul a b va vb hn ha hb)⟩
  | neg a =>
    obtain ⟨va, ha⟩ := child_val (c := a) hsub hf hn (by simp [ExprK.children])
    exact ⟨_, visitC_of_visited hg (.neg a va hn ha)⟩
  | _ => exact hk.elim

theorem try_cases {β : Type} {o1 o2 : Option β} {f g : β → AnnC K} {a : AnnC K}
    (h : (o1.map f <|> o2.map g) = some a) :
    (∃ x, o1 = some x ∧ a = f x) ∨ (∃ x, o2 = some x ∧ a = g x) := by
  cases o1 with
  | some x => left; simp at h; exact ⟨x, rfl, h.symm⟩
  | none =>
    cases o2 with
    | some x => right; simp at h; exact ⟨x, rfl, h.symm⟩
    | none => simp at h

theorem vecOf_map {n : ℕ} (f : Fin n → ℤ) : vecOf ((List.finRange n).map f) n = f := by
  funext j; simp [vecOf, List.getD_eq_getElem?_getD]

theorem exp_const {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {v : LvlK K n} {r : Fin n → ℚ}
    (hr : spanQS T.w (T.D v) = some r) (hden : ∀ j, (r j).den = 1) :
    ∃ q, constOfK (v - combZ (vecOf ((List.finRange n).map fun j => (r j).num) n) T.theta) = some q := by
  have hD : T.D (v - combZ (vecOf ((List.finRange n).map fun j => (r j).num) n) T.theta) = 0 := by
    rw [Derivation.map_sub, vecOf_map, combZ, D_combQKS, ← (spanQS_spec _ _).1 r hr]
    unfold combQK
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [TowerK.D_thetaS]
    rw [show ((((r j).num : ℤ) : ℚ)) = r j from (Rat.den_eq_one_iff _).mp (hden j), sub_self]
  obtain ⟨c, hc⟩ := hT _ hD
  exact ⟨c, by rw [hc]; exact constOfK_cst _ _⟩

theorem combA_unitV (σ : List K) (L : List (LedgerE K)) (i : ℕ) (hi : i < L.length) (z : ℤ) :
    combA σ L (unitV L.length i z) = (z : K) * (L[i]).a σ := by
  rw [combA_eq_sum _ _ _ (by simp [unitV])]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp [unitV, List.getD_eq_getElem?_getD, hi]
  · intro j _ hj
    have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp [unitV, List.getD_eq_getElem?_getD, j.2, this]
  · simp

theorem shK_zero {s : StC K} (hS : ∀ y ∈ s.sh, y = 0) (k : List ℤ) : s.shK k = 0 := by
  unfold StC.shK
  have key : ∀ (l : List K), (∀ y ∈ l, y = 0) → ∀ k : List ℤ,
      (k.zip l).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 = 0 := by
    intro l hl
    induction l with
    | nil => intro k; cases k <;> simp
    | cons y ys ih =>
      intro k
      cases k with
      | nil => simp
      | cons z k =>
        simp only [List.zip_cons_cons, List.foldr_cons]
        rw [hl y List.mem_cons_self, mul_zero, zero_add, ih (fun y h => hl y (List.mem_cons_of_mem _ h)) k]
  exact key _ hS k

end NoInternal

/-! ## L7: the log constants' annotation (`logConstAnn`'s placement) -/

section Place

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- `Π bⱼ^{nⱼ}` over indexed values. -/
def prodX (ps : List (ℕ × K)) (n : List ℤ) : K := (ps.zip n).foldr (fun en acc => zpowB en.1.2 en.2 * acc) 1

/-- The coefficient placed at an index. -/
def lookupI (ps : List (ℕ × K)) (ms : List ℤ) (i : ℕ) : Option ℤ := ((ps.zip ms).find? (·.1.1 = i)).map (·.2)

def exF (σ : List K) (L : List (LedgerE K)) (k : ℕ) : List (ℕ × K) :=
  (L.zipIdx k).filterMap fun ei => match ei.1 with | .expK j _ => some (ei.2, σ.getD j 0) | _ => none

def lgF (L : List (LedgerE K)) (k : ℕ) : List (ℕ × K) :=
  (L.zipIdx k).filterMap fun ei => match ei.1 with | .logK _ _ bb _ => some (ei.2, bb) | _ => none

theorem lookupI_cons_self (x : K) (z : ℤ) (ps : List (ℕ × K)) (ms : List ℤ) (k : ℕ) :
    lookupI ((k, x) :: ps) (z :: ms) k = some z := by simp [lookupI]

theorem lookupI_cons_ne (x : K) (z : ℤ) (ps : List (ℕ × K)) (ms : List ℤ) {k i : ℕ} (h : i ≠ k) :
    lookupI ((k, x) :: ps) (z :: ms) i = lookupI ps ms i := by
  simp [lookupI, List.find?_cons, Ne.symm h]

theorem lookupI_lt {ps : List (ℕ × K)} {ms : List ℤ} {i : ℕ} (h : ∀ q ∈ ps, i < q.1) :
    lookupI ps ms i = none := by
  unfold lookupI
  cases hf : (ps.zip ms).find? (·.1.1 = i) with
  | none => rfl
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hyi := List.find?_some hf
    simp only [decide_eq_true_eq] at hyi
    have := h y.1 (List.of_mem_zip hy).1
    omega

theorem exF_ge (σ : List K) (L : List (LedgerE K)) (k : ℕ) : ∀ q ∈ exF σ L k, k ≤ q.1 := by
  intro q hq
  unfold exF at hq
  obtain ⟨⟨e, i⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have := (List.mem_zipIdx hm).1
  cases e <;> simp at he
  subst he; exact this

theorem lgF_ge (L : List (LedgerE K)) (k : ℕ) : ∀ q ∈ lgF L k, k ≤ q.1 := by
  intro q hq
  unfold lgF at hq
  obtain ⟨⟨e, i⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have := (List.mem_zipIdx hm).1
  cases e <;> simp at he
  subst he; exact this

theorem lookupI_nil (ps : List (ℕ × K)) (i : ℕ) : lookupI ps [] i = none := by simp [lookupI]

/-- **The placement multiplies out**: `combB` over the placed coefficients is the product over the
log entries times the product over the exp entries (missing coefficients are `0`). -/
theorem combB_place (σ : List K) : ∀ (L : List (LedgerE K)) (k : ℕ) (lgm exm : List ℤ),
    combB σ L ((List.range L.length).map fun i =>
      (lookupI (lgF L k) lgm (k + i)).getD ((lookupI (exF σ L k) exm (k + i)).getD 0)) =
      prodX (lgF L k) lgm * prodX (exF σ L k) exm := by
  intro L
  induction L with
  | nil => intro k lgm exm; simp [combB, prodX, lgF, exF]
  | cons e L ih =>
    intro k lgm exm
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hcomb : ∀ (x : ℤ) (xs : List ℤ), combB σ (e :: L) (x :: xs) = zpowB (e.b σ) x * combB σ L xs := by
      intro x xs; simp [combB]
    cases e with
    | logK j c bb ab =>
      have hlg : lgF (LedgerE.logK j c bb ab :: L) k = (k, bb) :: lgF L (k + 1) := by
        simp [lgF, List.zipIdx_cons]
      have hex : exF σ (LedgerE.logK j c bb ab :: L) k = exF σ L (k + 1) := by
        simp [exF, List.zipIdx_cons]
      rw [hlg, hex]
      have hexk : lookupI (exF σ L (k + 1)) exm k = none :=
        lookupI_lt (fun q hq => by have := exF_ge σ L (k + 1) q hq; omega)
      cases lgm with
      | nil =>
        rw [hcomb, show k + 0 = k from rfl, lookupI_nil, Option.getD_none, hexk, Option.getD_none]
        have htail : ∀ i, (lookupI ((k, bb) :: lgF L (k + 1)) [] (k + (i + 1))).getD
            ((lookupI (exF σ L (k + 1)) exm (k + (i + 1))).getD 0) =
            (lookupI (lgF L (k + 1)) [] (k + 1 + i)).getD ((lookupI (exF σ L (k + 1)) exm (k + 1 + i)).getD 0) := by
          intro i; rw [lookupI_nil, lookupI_nil, show k + (i + 1) = k + 1 + i by omega]
        simp only [Function.comp_def, htail]
        rw [ih (k + 1) [] exm]
        simp [prodX, zpowB_eq]
      | cons z lgm =>
        rw [hcomb, show k + 0 = k from rfl, lookupI_cons_self, Option.getD_some]
        have htail : ∀ i, (lookupI ((k, bb) :: lgF L (k + 1)) (z :: lgm) (k + (i + 1))).getD
            ((lookupI (exF σ L (k + 1)) exm (k + (i + 1))).getD 0) =
            (lookupI (lgF L (k + 1)) lgm (k + 1 + i)).getD ((lookupI (exF σ L (k + 1)) exm (k + 1 + i)).getD 0) := by
          intro i
          rw [lookupI_cons_ne _ _ _ _ (by omega), show k + (i + 1) = k + 1 + i by omega]
        simp only [Function.comp_def, htail]
        rw [ih (k + 1) lgm exm]
        simp [prodX, LedgerE.b]
        ring
    | expK j a =>
      have hlg : lgF (LedgerE.expK j a :: L) k = lgF L (k + 1) := by simp [lgF, List.zipIdx_cons]
      have hex : exF σ (LedgerE.expK j a :: L) k = (k, σ.getD j 0) :: exF σ L (k + 1) := by
        simp [exF, List.zipIdx_cons]
      rw [hlg, hex]
      have hlgk : lookupI (lgF L (k + 1)) lgm k = none :=
        lookupI_lt (fun q hq => by have := lgF_ge L (k + 1) q hq; omega)
      cases exm with
      | nil =>
        rw [hcomb, show k + 0 = k from rfl, hlgk, Option.getD_none, lookupI_nil, Option.getD_none]
        have htail : ∀ i, (lookupI (lgF L (k + 1)) lgm (k + (i + 1))).getD
            ((lookupI ((k, σ.getD j 0) :: exF σ L (k + 1)) [] (k + (i + 1))).getD 0) =
            (lookupI (lgF L (k + 1)) lgm (k + 1 + i)).getD ((lookupI (exF σ L (k + 1)) [] (k + 1 + i)).getD 0) := by
          intro i; rw [lookupI_nil, lookupI_nil, show k + (i + 1) = k + 1 + i by omega]
        simp only [Function.comp_def, htail]
        rw [ih (k + 1) lgm []]
        simp [prodX, zpowB_eq]
      | cons z exm =>
        rw [hcomb, show k + 0 = k from rfl, hlgk, Option.getD_none, lookupI_cons_self, Option.getD_some]
        have htail : ∀ i, (lookupI (lgF L (k + 1)) lgm (k + (i + 1))).getD
            ((lookupI ((k, σ.getD j 0) :: exF σ L (k + 1)) (z :: exm) (k + (i + 1))).getD 0) =
            (lookupI (lgF L (k + 1)) lgm (k + 1 + i)).getD ((lookupI (exF σ L (k + 1)) exm (k + 1 + i)).getD 0) := by
          intro i
          rw [lookupI_cons_ne _ _ _ _ (by omega), show k + (i + 1) = k + 1 + i by omega]
        simp only [Function.comp_def, htail]
        rw [ih (k + 1) lgm exm]
        simp [prodX, LedgerE.b]
        ring


theorem prodX_scale (ps : List (ℕ × K)) (c : ℕ) : ∀ n : List ℤ,
    prodX ps (n.map ((c : ℤ) * ·)) = prodX ps n ^ c := by
  induction ps with
  | nil => intro n; simp [prodX]
  | cons x ps ih =>
    intro n
    cases n with
    | nil => simp [prodX]
    | cons z n =>
      have := ih n
      simp only [prodX, List.map_cons, List.zip_cons_cons, List.foldr_cons] at this ⊢
      rw [this, zpowB_eq, zpowB_eq, mul_pow, mul_comm (c : ℤ) z, zpow_mul]
      norm_cast

theorem prodX_zeros (ps : List (ℕ × K)) (n : List ℤ) (h : ∀ z ∈ n, z = 0) : prodX ps n = 1 := by
  induction ps generalizing n with
  | nil => simp [prodX]
  | cons x ps ih =>
    cases n with
    | nil => simp [prodX]
    | cons z n =>
      simp only [prodX, List.zip_cons_cons, List.foldr_cons] at ih ⊢
      rw [h z (by simp), zpowB_eq, zpow_zero, one_mul, ih n (fun z hz => h z (by simp [hz]))]

end Place



section LogAlg

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem vecOf_map_mul (k : List ℤ) (n : ℕ) (c : ℤ) : vecOf (k.map (c * ·)) n = fun j => c * vecOf k n j := by
  funext j
  simp only [vecOf]
  have := List.getD_map (f := (c * ·)) (l := k) (n := j) (d := 0)
  simpa using this

theorem radProdK_mul {n m : ℕ} (e : Fin m → ℤ) (ρ : Fin m → LvlK K n) (c : ℕ) :
    radProdK (fun j => (c : ℤ) * e j) ρ = radProdK e ρ ^ c := by
  unfold radProdK
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only []
  rw [mul_comm, zpow_mul]; norm_cast

theorem ident_scale {n : ℕ} {v κ' : LvlK K n} {R : LvlK K n} {N : ℕ} (hκv : v ^ N = κ' * R) (c : ℕ) :
    v ^ (c * N) = κ' ^ c * R ^ c := by
  rw [mul_comm c N, pow_mul, hκv, mul_pow]


theorem combB_append_one (σ : List K) (L : List (LedgerE K)) (e : LedgerE K) (xs : List ℤ) (z : ℤ)
    (hx : xs.length = L.length) : combB σ (L ++ [e]) (xs ++ [z]) = combB σ L xs * zpowB (e.b σ) z := by
  unfold combB
  rw [List.zip_append hx.symm, List.foldr_append]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldr_cons, List.foldr_nil, mul_one]
  generalize zpowB (e.b σ) z = w
  induction L generalizing xs with
  | nil => cases xs with | nil => simp | cons _ _ => simp at hx
  | cons a L ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.zip_cons_cons, List.foldr_cons]
      rw [ih xs (by simpa using hx), mul_assoc]

theorem range_map_set (f : ℕ → ℤ) (n : ℕ) (z : ℤ) :
    ((List.range (n + 1)).map f).set n z = (List.range n).map f ++ [z] := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  rw [List.set_append_right _ _ (by simp)]
  simp

end LogAlg


section LogIdent

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

variable {n : ℕ} {T : TowerK K n} {v : LvlK K n} {N : ℕ} {k : List ℤ} {κ κ0 : K}
  (lg ex : List (ℕ × K)) (nE : List ℤ)

theorem identA (hκv : v ^ N = LvlK.cst n κ * radProdK (vecOf k n) T.rad) (hP : κ0 * prodX ex nE = κ)
    (h1 : κ0 = 1) : v ^ N = LvlK.cst n (prodX lg [] * prodX ex nE) * radProdK (vecOf k n) T.rad := by
  rw [hκv, ← hP, h1]; simp [prodX]

theorem identB (hκv : v ^ N = LvlK.cst n κ * radProdK (vecOf k n) T.rad) (hP : κ0 * prodX ex nE = κ)
    (h2 : κ0 ^ 2 = 1) :
    v ^ (2 * N) = LvlK.cst n (prodX lg [] * prodX ex (nE.map ((2 : ℕ) * ·))) *
      radProdK (vecOf (k.map ((2 : ℕ) * ·)) n) T.rad := by
  rw [ident_scale hκv 2, vecOf_map_mul, radProdK_mul, prodX_scale]
  have : prodX ex nE ^ 2 = κ ^ 2 := by
    rw [← hP, mul_pow, h2, one_mul]
  have h1 : prodX lg [] = 1 := by simp [prodX]
  rw [h1, one_mul, this, map_pow]

theorem identC (hκv : v ^ N = LvlK.cst n κ * radProdK (vecOf k n) T.rad) (hP : κ0 * prodX ex nE = κ)
    (mm : List ℤ) (N2 : ℕ) (hrel : npowB κ0 (2 * N2) = prodX lg mm ^ 2) :
    v ^ (2 * N * N2) = LvlK.cst n (prodX lg (mm.map ((2 : ℕ) * ·)) * prodX ex (nE.map (((2 * N2 : ℕ) : ℤ) * ·))) *
      radProdK (vecOf (k.map (((2 * N2 : ℕ) : ℤ) * ·)) n) T.rad := by
  rw [show 2 * N * N2 = (2 * N2) * N by ring, ident_scale hκv, vecOf_map_mul, radProdK_mul, prodX_scale,
    prodX_scale]
  rw [npowB_eq] at hrel
  have : prodX lg mm ^ 2 * prodX ex nE ^ (2 * N2) = κ ^ (2 * N2) := by
    rw [← hrel, ← mul_pow, hP]
  rw [this, map_pow]

theorem identD (hκv : v ^ N = LvlK.cst n κ * radProdK (vecOf k n) T.rad) (hP : κ0 * prodX ex nE = κ) :
    v ^ N = LvlK.cst n (prodX lg [] * prodX ex nE * zpowB κ0 1) * radProdK (vecOf k n) T.rad := by
  have h1 : prodX lg [] = 1 := by simp [prodX]
  rw [hκv, zpowB_eq, zpow_one, ← hP, h1, one_mul, mul_comm (prodX ex nE) κ0]

end LogIdent


section LogConst

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- `logConstAnn`'s placement (with `k = 0`). -/
theorem unitV_last (n : ℕ) (z : ℤ) : unitV (n + 1) n z = (List.range n).map (fun _ => (0 : ℤ)) ++ [z] := by
  unfold unitV
  rw [List.range_succ, List.map_append, List.map_singleton, if_pos rfl]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [if_neg (by simp at hj; omega)]

theorem combB_zeros (σ : List K) : ∀ (L : List (LedgerE K)) (m : List ℤ), (∀ z ∈ m, z = 0) →
    combB σ L m = 1
  | [], _, _ => by simp [combB]
  | _ :: _, [], _ => by simp [combB]
  | e :: L, z :: m, h => by
    have hz := h z (List.mem_cons_self ..)
    have := combB_zeros σ L m (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold combB at this ⊢
    simp only [List.zip_cons_cons, List.foldr_cons, hz]
    rw [this, zpowB_eq, zpow_zero, one_mul]

theorem combB_place0 (σ : List K) (L : List (LedgerE K)) (lgm exm : List ℤ) :
    combB σ L ((List.range L.length).map fun i =>
      (lookupI (lgF L 0) lgm i).getD ((lookupI (exF σ L 0) exm i).getD 0)) =
      prodX (lgF L 0) lgm * prodX (exF σ L 0) exm := by
  simpa using combB_place σ L 0 lgm exm

/-- `logConstAnn`'s relation check. -/
def relCheck (κ0 : K) (lg : List (ℕ × K)) (o : Option (ℕ × List ℤ)) : Option (ℕ × List ℤ) :=
  match o with
  | some (N2, m) => if 0 < N2 ∧ m.length = lg.length ∧ npowB κ0 (2 * N2) = (prodX lg m) ^ 2
      then some (N2, m) else none
  | none => none

theorem relCheck_spec {κ0 : K} {lg : List (ℕ × K)} {o : Option (ℕ × List ℤ)} {N2 : ℕ} {m : List ℤ}
    (h : relCheck κ0 lg o = some (N2, m)) : 0 < N2 ∧ npowB κ0 (2 * N2) = (prodX lg m) ^ 2 := by
  unfold relCheck at h
  split at h
  · split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc.1, hc.2.2⟩
  · cases h

/-- `logConstAnn`, restated with the named helpers (proofs only; equal by `rfl`). -/
def logConstAnn' (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    Except RefuseC (AnnC K × List (LedgerE K) × Bool) :=
  let L := b.L
  let wfl : List Bool := b.anns.filterMap fun pa => match pa.2 with
    | .genE .. | .genL _ => some false | .genW .. => some true | _ => none
  if (List.range k.length).any (fun j => k.getD j 0 != 0 && wfl.getD j false) then
    if L.length < cf.J then
      .ok (.rwL N k (unitV (L.length + 1) L.length 1), L ++ [.logK L.length 1 κ false], true)
    else .error (.internal "ledger full")
  else
  let ex := exF cf.σ L 0
  let lg := lgF L 0
  let (κ0, nE) : K × List ℤ := match cf.ops.splitSym (ex.map (·.2)) κ with
    | some (κ0, n) => if n.length = ex.length ∧ κ0 * prodX ex n = κ then (κ0, n)
        else (κ, ex.map fun _ => 0)
    | none => (κ, ex.map fun _ => 0)
  let place (lgm : List ℤ) (exm : List ℤ) (len : ℕ) : List ℤ :=
    (List.range len).map fun i => (lookupI lg lgm i).getD ((lookupI ex exm i).getD 0)
  if κ0 = 1 then .ok (.rwL N k (place [] nE L.length), L, false)
  else if κ0 ^ 2 = 1 then
    if b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
      .ok (.rwL (2 * N) (k.map (2 * ·)) (place [] (nE.map (2 * ·)) L.length), L, false)
    else .error .undefined
  else
    match relCheck κ0 lg (cf.ops.logRel (lg.map (·.2)) κ0) with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κ0 false]
        .ok (.rwL N k (place [] nE L'.length |>.set i 1), L', true)
      else .error (.internal "ledger full")

theorem logConstAnn_eq (cf : BCfg K₀ K) (b : BSt K₀ K) (N : ℕ) (k : List ℤ) (κ : K) :
    logConstAnn cf b N k κ = logConstAnn' cf b N k κ := rfl

theorem logConstAnn_visit {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} {n : ℕ} {T : TowerK K n} {v : LvlK K n}
    (hκv : v ^ N = LvlK.cst n κ * radProdK (vecOf k n) T.rad) (hN : N ≠ 0)
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    ∃ N' k' m', a = .rwL N' k' m' ∧ N' ≠ 0 ∧ k'.length = k.length ∧ m'.length ≤ L'.length ∧
      v ^ N' = LvlK.cst n (combB cf.σ L' m') * radProdK (vecOf k' n) T.rad := by
  rw [logConstAnn_eq] at h
  unfold logConstAnn' at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
  all_goals
    refine ⟨_, _, _, rfl, ?_, by simp, by simp [unitV], ?_⟩
    · first
        | exact hN
        | omega
        | exact Nat.mul_ne_zero (by omega) (by have := (relCheck_spec ‹relCheck _ _ _ = _›).1; omega)
    · first
        | (rw [combB_place0]; exact identA _ _ _ hκv (‹_ ∧ _›).2 ‹_›)
        | (rw [combB_place0]; exact identA (κ0 := κ) _ _ _ hκv (by rw [prodX_zeros _ _ (by simp)]; simp) ‹_›)
        | (rw [combB_place0]; exact identB _ _ _ hκv (‹_ ∧ _›).2 ‹_›)
        | (rw [combB_place0]; exact identB (κ0 := κ) _ _ _ hκv (by rw [prodX_zeros _ _ (by simp)]; simp) ‹_›)
        | (rw [combB_place0]; exact identC _ _ _ hκv (‹_ ∧ _›).2 _ _ (relCheck_spec ‹relCheck _ _ _ = _›).2)
        | (rw [combB_place0]
           exact identC (κ0 := κ) _ _ _ hκv (by rw [prodX_zeros _ _ (by simp)]; simp) _ _
             (relCheck_spec ‹relCheck _ _ _ = _›).2)
        | (rw [unitV_last, combB_append_one _ _ _ _ _ (by simp),
              combB_zeros _ _ _ (by simp), one_mul, zpowB_eq, zpow_one]
           exact hκv)
        | (rw [List.length_append, List.length_singleton, range_map_set,
              combB_append_one _ _ _ _ _ (by simp), combB_place0]
           first
             | exact identD _ _ _ hκv (‹_ ∧ _›).2
             | exact identD (κ0 := κ) _ _ _ hκv (by rw [prodX_zeros _ _ (by simp)]; simp))
        | skip

end LogConst


section LogConstOk

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- On a regular tower, the log constant `vᴺ / ∏ρᵏ` of an in-span log argument is a constant. -/
theorem log_const {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {v : LvlK K n} (hv : v ≠ 0)
    {r : Fin n → ℚ} (hr : spanQS T.w (T.D v / v) = some r) :
    ∃ κ, constOfK (npowB v (denL r) /
      radProdK (vecOf ((List.finRange n).map fun j => ((denL r : ℚ) * r j).num) n) T.rad) = some κ := by
  rw [vecOf_map]
  obtain ⟨hz, hlog⟩ := radProdK_denL_specS T r
  set z := radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad
  have hDv : T.D v = v * combQK r T.w := by
    rw [(spanQS_spec _ _).1 r hr]; field_simp
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hDz : T.D z = z * ((denL r : LvlK K n) * combQK r T.w) := by
    rw [← hlog]; field_simp
  have hD : T.D (npowB v (denL r) / z) = 0 := by
    rw [npowB_eq, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow, hDv,
      hDz]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    obtain ⟨N', hN'⟩ : ∃ N', denL r = N' + 1 := ⟨denL r - 1, by have := denL_pos r; omega⟩
    rw [hN', Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  obtain ⟨c, hc⟩ := hT _ hD
  exact ⟨c, by rw [hc]; exact constOfK_cst _ _⟩

end LogConstOk


section LogRwOk

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **`logRw` never answers `internal`** on pass 1's states, given that the argument is now in span
(L6 provides it after a split). -/
theorem logRw_ne_internal {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {e : ExprK K} (hsub : sub = e.subterms) {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hn : sub[p]? = some (.log c)) (hf : b.s.val.map Prod.fst = List.range p) (hT : IsRegularTowerK b.s.T)
    (hflags : ∀ e ∈ b.L, ∀ i c bb ab, e = LedgerE.logK i c bb ab → ab = false) (hJ : b.L.length < cf.J)
    (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (hspan : ∀ v, b.s.get (posOf sub c) = some v → (spanQS b.s.T.w (b.s.T.D v / v)).isSome) {m : String}
    (h : bstep.logRw cf sub sub0 b p c = .fail (.internal m) b') : False := by
  have hg := get_none_of_fst hf
  obtain ⟨v, hgv⟩ := child_val (c := c) hsub hf hn (by simp [ExprK.children])
  have hv0 := hv v hgv
  unfold bstep.logRw at h
  simp only [hgv] at h
  cases hsp : spanQS b.s.T.w (b.s.T.D v / v) with
  | none => have := hspan v hgv; rw [hsp] at this; cases this
  | some r =>
    simp only [hsp] at h
    obtain ⟨κ, hκ⟩ := log_const hT hv0 hsp
    simp only [hκ] at h
    split at h
    · rename_i w hw
      cases h
      -- the only internal refusal of `logConstAnn` is "ledger full"
      unfold logConstAnn at hw
      dsimp only at hw
      repeat' (split at hw)
      all_goals first | (cases hw; done) | (simp at hw; done) | skip
      all_goals (rename_i hJn; exact hJn hJ)
    · rename_i a L' isNew hl
      have hcst := constOfK_spec hκ
      have hκv : v ^ denL r = LvlK.cst b.s.n κ *
          radProdK (vecOf ((List.finRange b.s.n).map fun j => ((denL r : ℚ) * r j).num) b.s.n) b.s.T.rad := by
        rw [hcst, ← npowB_eq, div_mul_cancel₀ _ (radProdK_ne_zero (m := 0) _ _)]
      obtain ⟨N', k', m', rfl, hN', hk', hm', hid⟩ :=
        logConstAnn_visit hκv (Nat.pos_iff_ne_zero.mp (denL_pos r)) hl
      have hflags' : ∀ e ∈ L', ∀ i c bb ab, e = LedgerE.logK i c bb ab → ab = false := by
        rcases logConstAnn_ledger (kappa_ne_zero hv0 hκ) hl with rfl | ⟨-, κ0, -, rfl, -⟩
        · exact hflags
        · intro e he i c bb ab hab
          rcases List.mem_append.mp he with he | he
          · exact hflags e he i c bb ab hab
          · simp at he; subst he; cases hab; rfl
      refine apply_fail_visit h (visitC_of_visited hg (VisitedC.rwL c v N' k' m' hn hgv hv0 hN'
        ⟨by rw [hk']; simp, hm', absEven_of_exact hflags' _⟩ hid))

end LogRwOk



section NoInternalMain

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem bstep_ne_internal {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {e : ExprK K} (hsub : sub = e.subterms) {b b' : BSt K₀ K} {p : ℕ} (hp : p < sub.length)
    (hP : P1Inv cf sub (List.range p) b) (hS : ∀ y ∈ b.s.sh, y = 0) (hrn : rn.shift = [])
    (hsc : ∀ q, lookD rn.scale q 1 ≠ 0) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0)
    (hJ : ∀ c, sub[p]? = some (.exp c) ∨ sub[p]? = some (.log c) → b.L.length < cf.J)
    (hB : BaseOK b.s.n b.base) (hc : BCov b.s b.base) {m : String}
    (h : bstep cf rn sub sub0 b p = .fail (.internal m) b') : False := by
  obtain ⟨hw, ⟨hJ', hidx, hdat, hlone⟩, hreg, hf⟩ := hP
  have hg := get_none_of_fst hf
  have hflags : ∀ e ∈ b.L, ∀ i c bb ab, e = LedgerE.logK i c bb ab → ab = false :=
    fun e he i c bb ab hab => (hdat e he i c bb ab hab).1
  obtain ⟨node, hn⟩ : ∃ node, sub[p]? = some node := ⟨_, List.getElem?_eq_getElem hp⟩
  unfold bstep at h
  simp only [hn] at h
  cases node with
  | inv c =>
    obtain ⟨v, hv⟩ := child_val (c := c) hsub hf hn (by simp [ExprK.children])
    simp only [hv] at h
    split_ifs at h with h0
    · cases h
    · exact apply_fail_visit h (visitC_of_visited hg (.inv c v hn hv h0))
  | zpow c z =>
    obtain ⟨v, hv⟩ := child_val (c := c) hsub hf hn (by simp [ExprK.children])
    simp only [hv] at h
    split_ifs at h with h0
    · cases h
    · exact apply_fail_visit h (visitC_of_visited hg (.zpow c z v hn hv (fun hz hv0 => h0 ⟨hz, hv0⟩)))
  | x =>
    obtain ⟨s', hs'⟩ := plain_ok (σ := cf.σ) (L := b.L) hsub hf hn trivial
    exact apply_fail_visit h hs'
  | cst c =>
    obtain ⟨s', hs'⟩ := plain_ok (σ := cf.σ) (L := b.L) hsub hf hn trivial
    exact apply_fail_visit h hs'
  | add a c =>
    obtain ⟨s', hs'⟩ := plain_ok (σ := cf.σ) (L := b.L) hsub hf hn trivial
    exact apply_fail_visit h hs'
  | mul a c =>
    obtain ⟨s', hs'⟩ := plain_ok (σ := cf.σ) (L := b.L) hsub hf hn trivial
    exact apply_fail_visit h hs'
  | neg a =>
    obtain ⟨s', hs'⟩ := plain_ok (σ := cf.σ) (L := b.L) hsub hf hn trivial
    exact apply_fail_visit h hs'
  | exp c =>
    obtain ⟨v, hv⟩ := child_val (c := c) hsub hf hn (by simp [ExprK.children])
    simp only [hv] at h
    split at h
    · -- not in span: a new exp generator
      rename_i hsp
      split at h
      · rename_i a ha
        split at h
        · cases h
        · rcases try_cases ha with ⟨mm, hm, rfl⟩ | ⟨mm, hm, rfl⟩
          · obtain ⟨hl, hc⟩ := solveZ_spec hm
            refine apply_fail_visit h (visitC_of_visited hg (.genE c v _ _ _ mm hn hv (hsc p) ⟨by simp, ?_,
              absEven_of_exact hflags _⟩ hc.symm))
            simp [hl]
          · obtain ⟨hl, hc⟩ := solveZ_spec hm
            refine apply_fail_visit h (visitC_of_visited hg (.genE c v _ _ _ mm hn hv (hsc p) ⟨by simp, ?_,
              absEven_of_exact hflags _⟩ hc.symm))
            simp [hl]
      · -- the second try always succeeds
        rename_i hnone
        simp only [shK_zero hS, sub_zero, solveZ_zero] at hnone
        simp at hnone
    · rename_i r hr
      split_ifs at h with h1 h2 h3
      all_goals first | (cases h; done) | (split at h <;> cases h; done) | skip
      all_goals
        have hden : ∀ j, (r j).den = 1 := by
          intro j
          by_contra hj
          apply h3
          exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩)
        obtain ⟨q, hq⟩ := exp_const hreg hr hden
        rw [hq] at h
        simp only at h
      all_goals first
        | (rename_i hJn; exact hJn (hJ c (.inl hn)))
        | skip
      all_goals
        have hvq : ∀ k, LvlK.cst b.s.n q = v - combZ (vecOf k b.s.n) b.s.T.theta →
            v = combZ (vecOf k b.s.n) b.s.T.theta + LvlK.cst b.s.n q := fun k hk => by rw [hk]; ring
        have hflags' : ∀ a', ∀ e ∈ b.L ++ [LedgerE.expK b.L.length a'], ∀ i c bb ab,
            e = LedgerE.logK i c bb ab → ab = false := by
          intro a' e he i c bb ab hab
          rcases List.mem_append.mp he with he | he
          · exact hflags e he i c bb ab hab
          · simp at he; subst he; cases hab
        split at h
        all_goals (try split_ifs at h)
        all_goals first
          | (cases h; done)
          | (refine apply_fail_visit h (visitC_of_visited hg (VisitedC.rwE c v _ _ q hn hv
              ⟨by simp, by simp [unitV], absEven_of_exact (hflags' _) _⟩ (hvq _ (constOfK_spec hq)) ?_))
             rw [combA_unitV _ _ _ (by simp)]
             have hed' : ((lookD rn.ediv p 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (hed p)
             simp [hed']
             done)
          | skip
        all_goals first
          | (refine apply_fail_visit h (visitC_of_visited hg (VisitedC.rwE c v _ _ q hn hv
              ⟨by simp, by simp, absEven_of_exact hflags _⟩ (hvq _ (constOfK_spec hq)) ?_))
             rename_i rr hrr hfr
             have hall : ∀ j, (rr j).den = 1 := by
               intro j; by_contra hj
               exact (List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩)) hfr
             have hz : solveZ cf.σ b.L (q + b.s.shK (List.map (fun j => (r j).num) (List.finRange b.s.n))) =
                 some ((List.finRange (List.map (fun x => LedgerE.a cf.σ x) b.L).length).map fun j => (rr j).num) := by
               unfold solveZ; simp only [hrr]; simp [hall]
             exact (solveZ_spec hz).2.symm)
          | skip
        all_goals
          refine apply_fail_visit h (visitC_of_visited hg (VisitedC.rwE c v _ _ q hn hv
              ⟨by simp, by simp [unitV], absEven_of_exact (hflags' _) _⟩ (hvq _ (constOfK_spec hq)) ?_))
          rw [combA_unitV _ _ _ (by simp)]
          have hed' : ((lookD rn.ediv p 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (hed p)
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, LedgerE.a]
          push_cast
          field_simp
  | log c =>
    obtain ⟨v, hv⟩ := child_val (c := c) hsub hf hn (by simp [ExprK.children])
    simp only [hv] at h
    repeat' (split at h)
    all_goals first
      | (cases h; done)
      | exact apply_fail_visit h (visitC_of_visited hg (.genL c v ‹_› _ hn hv))
      | (exact logRw_ne_internal hsub hn hf hreg hflags (hJ c (.inr hn))
          (fun v' hv' => by rw [hv] at hv'; cases hv'; assumption)
          (fun v' hv' => by rw [hv] at hv'; cases hv'; rw [‹spanQS _ _ = some _›]; rfl) h)
      | skip
    -- the split: L6 (`split_cover`)
    all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
    all_goals
      obtain ⟨bb, hbb, hext, hbase, hL, -, -, v', hv', hv'0, hsp'⟩ :=
        split_cover cf sub sub0 p rn b hB hc v ‹¬v = 0› (posOf sub c) hv
    all_goals first
      | (-- the pushes never fail
         have h' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := h
         rw [hbb] at h'; cases h')
      | (have h' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
         rw [hbb] at h'
         injection h' with h''
         subst h''
         have hreg' : IsRegularTowerK bb.s.T := by
           refine foldl_go_inv _ (fun bb : BSt K₀ K => IsRegularTowerK bb.s.T) ?_ _ _ ?_ _ hbb
           · intro acc u hacc bb' hf
             cases acc with
             | go bb =>
               unfold pushF at hf
               dsimp only at hf
               split at hf
               · exact hacc _ (by rw [hf])
               · split at hf
                 · exact hacc _ (by rw [hf])
                 · split at hf
                   · rename_i s' hvis
                     cases hf
                     exact visitC_regular (hacc bb rfl) hvis (by intros; simp_all) (by intros; simp_all)
                       (fun u' hh' ha => by cases ha; assumption)
                   · cases hf
             | _ => simp [pushF] at hf
           · intro bb hbb; cases hbb; exact hreg
         have hfst' : List.map Prod.fst bb.s.val = List.map Prod.fst b.s.val := by
           refine foldl_go_inv _ (fun bb : BSt K₀ K => bb.s.val.map Prod.fst = b.s.val.map Prod.fst) ?_ _ _
             ?_ _ hbb
           · intro acc u hacc bb' hf
             cases acc with
             | go bb =>
               unfold pushF at hf
               dsimp only at hf
               split at hf
               · exact hacc _ (by rw [hf])
               · split at hf
                 · exact hacc _ (by rw [hf])
                 · split at hf
                   · rename_i s' hvis
                     cases hf
                     have h1 := hacc bb rfl
                     have h2 := visitC_fst_of hvis
                     simp only [AnnC.isW, ite_true, List.append_nil] at h2
                     simp only [h2, h1]
                   · cases hf
             | _ => simp [pushF] at hf
           · intro bb hbb; cases hbb; rfl
         refine logRw_ne_internal hsub hn (hfst'.trans hf) hreg' (by rw [hL]; exact hflags)
           (by rw [hL]; exact hJ c (.inr hn)) (fun v'' h'' => ?_) (fun v'' h'' => ?_) h
         · rw [hv'] at h''; cases h''; exact hv'0
         · rw [hv'] at h''; cases h''; exact (InSp_iff _ _).mpr hsp')

end NoInternalMain


/-! ## L6: the base invariant along a pass -/

section BaseInv

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem apply_base {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') : b'.base = base := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; rfl

theorem apply_ext {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') : Ext b.s b'.s :=
  visitC_ext (apply_fields h).1

theorem apply_binv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ}
    (hB : BaseOK b.s.n b.base) (hc : BCov b.s b.base)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos b.base = .go b') :
    BaseOK b'.s.n b'.base ∧ BCov b'.s b'.base := by
  rw [apply_base h]
  exact ⟨hB.mono (apply_ext h).1, hc.ext (apply_ext h) hB⟩

theorem logRw_base {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') :
    Ext b.s b'.s ∧ b'.base = b.base := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals exact ⟨apply_ext h, apply_base h⟩

theorem logRw_binv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hB : BaseOK b.s.n b.base) (hc : BCov b.s b.base)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : BaseOK b'.s.n b'.base ∧ BCov b'.s b'.base := by
  obtain ⟨he, hb⟩ := logRw_base h
  rw [hb]
  exact ⟨hB.mono he.1, hc.ext he hB⟩

theorem visitC_genE_shape {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {d : ℕ} {c : List ℤ} {q : K} {m : List ℤ} (h : visitC σ L sub s p (.genE d c q m) = .ok s') :
    ∃ arg f, s' = s.push (.exp arg) p 0 f := by
  obtain ⟨-, hv⟩ := visitC_ok (fun u hh h => by cases h) h
  cases hv
  exact ⟨_, _, rfl⟩

theorem visitC_genL_shape {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {hh : K} {c : ExprK K} {v : LvlK K s.n} (h : visitC σ L sub s p (.genL hh) = .ok s')
    (hn : sub[p]? = some (.log c)) (hv : s.get (posOf sub c) = some v) :
    ∃ hv0 f, s' = s.push (.log v hv0) p hh f := by
  obtain ⟨-, hvis⟩ := visitC_ok (fun u hh h => by cases h) h
  cases hvis with
  | genL b vb hv0 hh hn' hb =>
    rw [hn] at hn'
    cases hn'
    rw [hv] at hb
    cases hb
    exact ⟨hv0, _, rfl⟩

/-- **L6: the base invariant is kept by every step.** -/
theorem bstep_go_base {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {e : ExprK K} (hsub : sub = e.subterms) {b b' : BSt K₀ K} {p : ℕ}
    (hf : b.s.val.map Prod.fst = List.range p)
    (hB : BaseOK b.s.n b.base) (hc : BCov b.s b.base) (h : bstep cf rn sub sub0 b p = .go b') :
    BaseOK b'.s.n b'.base ∧ BCov b'.s b'.base := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact apply_binv hB hc h
    | exact logRw_binv hB hc h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hv := (apply_fields hap).1
       have hb1 := apply_base hap
       rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
       · rw [hm] at hv
         obtain ⟨arg, f, hs1⟩ := visitC_genE_shape hv
         have key := exp_X_ok b.s b.base hB hc arg p f
         rw [← hs1, ← hb1] at key
         exact key)
    | skip
  -- the single-piece split
  all_goals first
    | (obtain ⟨hv0, f, hs1⟩ := visitC_genL_shape (apply_fields h).1 ‹sub[p]? = some (.log _)›
         ‹b.s.get (posOf sub _) = some _›
       rw [hs1, apply_base h]
       exact single_cover b.s b.base hB hc _ _ _ ‹(decompLv b.s.n _).1 = [(_, 1)]› _
         ‹(splitIn b.base (decompLv b.s.n _).1).2 = [_]› p _ f)
    | skip
  -- the split's pushes, then the rewrite (L6)
  all_goals
    have hgv := ‹b.s.get (posOf sub _) = some _›
    obtain ⟨bb, hbb, hext, hbase, hL, hB', hc', -⟩ :=
      split_cover cf sub sub0 p rn b hB hc _ (by assumption) _ hgv
    have h' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
    rw [hbb] at h'
    injection h' with h''
    subst h''
    exact logRw_binv hB' hc' h

end BaseInv


/-! ## The run's choices: shifts empty, scales and divisors nonzero -/

section Choices

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- A restart's recorded scales and divisors are denominators, hence nonzero. -/
theorem bstep_restart_den {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b : BSt K₀ K} {p : ℕ} :
    (∀ upd p' b', bstep cf rn sub sub0 b p = .rescale upd p' b' → ∀ x ∈ upd, x.2.1 ≠ 0) ∧
    (∀ upd p' b', bstep cf rn sub sub0 b p = .rescaleE upd p' b' → ∀ x ∈ upd, x.2 ≠ 0) := by
  refine ⟨fun upd p' b' h => ?_, fun upd p' b' h => ?_⟩ <;>
  · unfold bstep at h
    dsimp only at h
    repeat' (split at h)
    all_goals first | (cases h; done) | skip
    all_goals first
      | (simpa [BR.isGF] using apply_isGF' h)
      | (simpa [BR.isGF] using logRw_isGF' h)
      | (have hgf := foldl_isGF' h ?_ trivial
         · simp [BR.isGF] at hgf
         · intro acc u hacc
           cases acc with
           | go bb =>
             dsimp only
             split
             · trivial
             · split
               · trivial
               · split <;> trivial
           | _ => exact hacc)
      | (cases h
         intro x hx
         simp only [List.mem_cons, List.mem_map, List.mem_filter] at hx
         rcases hx with rfl | ⟨j, -, rfl⟩
         · first
             | exact (Rat.den_pos _).ne'
             | (rename_i u hu
                obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hu
                obtain ⟨cl, -, rfl⟩ := Option.map_eq_some_iff.mp he
                exact (Rat.den_pos _).ne')
         · exact (Rat.den_pos _).ne')
      | (cases h
         intro x hx
         simp only [List.mem_map, List.mem_filter] at hx
         obtain ⟨j, -, rfl⟩ := hx
         exact (Rat.den_pos _).ne')
      | skip
    all_goals done


theorem lookD_filter_append {α : Type} (l : List (ℕ × α)) (p q : ℕ) (x d : α) :
    lookD ((l.filter (·.1 ≠ p)) ++ [(p, x)]) q d = if q = p then x else lookD l q d := by
  unfold lookD
  rw [List.find?_append]
  by_cases hq : q = p
  · subst hq
    have : (l.filter (·.1 ≠ q)).find? (·.1 = q) = none := by
      rw [List.find?_eq_none]; intro y hy; simp at hy ⊢; exact hy.2
    rw [this]; simp
  · have : (l.filter (·.1 ≠ p)).find? (·.1 = q) = l.find? (·.1 = q) := by
      rw [List.find?_filter]
      congr 1; funext y; by_cases hy : y.1 = q <;> simp [hy] <;> omega
    rw [this, ite_eq_right_iff.mpr (fun h => absurd h hq)]
    cases l.find? (·.1 = q) <;> simp [Ne.symm hq]

theorem mergeE_ne_zero (old upd : List (ℕ × ℕ)) (hold : ∀ q, lookD old q 1 ≠ 0) (hupd : ∀ x ∈ upd, x.2 ≠ 0) :
    ∀ q, lookD (mergeE old upd) q 1 ≠ 0 := by
  unfold mergeE
  induction upd generalizing old with
  | nil => exact hold
  | cons x upd ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun y hy => hupd y (by simp [hy]))
    intro q
    rw [lookD_filter_append]
    split_ifs
    · exact Nat.mul_ne_zero (hold _) (hupd x (by simp))
    · exact hold q

theorem mergeScale_ne_zero (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ))) (upd : List (ℕ × ℕ × List (ℕ × ℤ)))
    (hold : ∀ q, lookD old.1 q 1 ≠ 0) (hupd : ∀ x ∈ upd, x.2.1 ≠ 0) :
    ∀ q, lookD (mergeScale old upd).1 q 1 ≠ 0 := by
  unfold mergeScale
  induction upd generalizing old with
  | nil => exact hold
  | cons x upd ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun y hy => hupd y (by simp [hy]))
    intro q
    simp only
    rw [lookD_filter_append]
    split_ifs
    · exact Nat.mul_ne_zero (hold _) (hupd x (by simp))
    · exact hold q

/-- The run's choices along pass 1's restarts. -/
def RunOK (rn : BRun K) : Prop :=
  rn.shift = [] ∧ (∀ q, lookD rn.scale q 1 ≠ 0) ∧ (∀ q, lookD rn.ediv q 1 ≠ 0)

theorem bpass_go_den (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K),
      (∀ upd p' b', bpass.go cf rn sub sub0 ps b = .rescale upd p' b' → ∀ x ∈ upd, x.2.1 ≠ 0) ∧
      (∀ upd p' b', bpass.go cf rn sub sub0 ps b = .rescaleE upd p' b' → ∀ x ∈ upd, x.2 ≠ 0) := by
  intro ps
  induction ps with
  | nil =>
    intro b
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> (rw [bpass.go] at h; cases h)
  | cons p ps ih =>
    intro b
    rw [bpass.go]
    cases hst : bstep cf rn sub sub0 b p with
    | go b1 => exact ih b1
    | rescale upd p' b' =>
      refine ⟨fun u q bb h => ?_, fun u q bb h => ?_⟩
      · simp only at h; cases h; exact bstep_restart_den.1 _ _ _ hst
      · simp only at h; cases h
    | rescaleE upd p' b' =>
      refine ⟨fun u q bb h => ?_, fun u q bb h => ?_⟩
      · simp only at h; cases h
      · simp only at h; cases h; exact bstep_restart_den.2 _ _ _ hst
    | _ => refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;> (simp only at h; cases h)

theorem reached_runOK {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : RunOK rn := by
  induction hr with
  | init => exact ⟨rfl, fun q => by simp [lookD], fun q => by simp [lookD]⟩
  | @step rn rn' tw tw' b _ hstep ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hd := bpass_go_den cf rn sub sub0 (List.range sub.length)
      ⟨StC.init, [], [], [], [], [], [], (some [] : Option (List (LedgerE K₀))).map fun L0 => (StC.init, [], L0), []⟩
    unfold loopStep at hstep
    dsimp only at hstep
    split at hstep
    · rename_i upd p b' hb
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      exact ⟨h1, mergeScale_ne_zero _ _ h2 (hd.1 _ _ _ hb), h3⟩
    · split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      exact ⟨h1, h2, h3⟩
    · rename_i upd p b' hb
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      exact ⟨h1, h2, mergeE_ne_zero _ _ h3 (hd.2 _ _ _ hb)⟩
    · simp at hstep

end Choices


/-! ## L1 + L7 (with L6): a pass never answers `internal` -/

section PassNoInternal

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- An exp or log node at a position. -/
def isELat (sub : List (ExprK K)) (q : ℕ) : Bool :=
  match sub[q]? with | some (.exp _) | some (.log _) => true | _ => false

/-- The exp/log positions before `p`. -/
def cntEL (sub : List (ExprK K)) (p : ℕ) : ℕ := ((List.range p).filter (isELat sub)).length

theorem cntEL_succ (sub : List (ExprK K)) (p : ℕ) :
    cntEL sub (p + 1) = cntEL sub p + (if isELat sub p then 1 else 0) := by
  unfold cntEL; rw [List.range_succ, List.filter_append]; split_ifs with h <;> simp [h]

theorem cntEL_mono (sub : List (ExprK K)) {p q : ℕ} (h : p ≤ q) : cntEL sub p ≤ cntEL sub q := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [cntEL_succ]; omega

theorem grow_le {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    b'.L.length ≤ b.L.length + (if isELat sub p then 1 else 0) := by
  obtain ⟨R, hR, hl⟩ := bstep_go_grow h
  rw [hR, List.length_append]
  unfold isELat
  split at hl <;> simp_all <;> omega

/-- The invariants of pass 1 before position `p`. -/
def PInv (cf : BCfg K₀ K) (sub : List (ExprK K)) (p : ℕ) (b : BSt K₀ K) : Prop :=
  P1Inv cf sub (List.range p) b ∧ (∀ y ∈ b.s.sh, y = 0) ∧ b.L.length ≤ cntEL sub p ∧
    BaseOK b.s.n b.base ∧ BCov b.s b.base

theorem bpass_go_ne_internal (cf : BCfg K₀ K) (rn : BRun K) (hrn : RunOK rn) {sub : List (ExprK K)}
    (sub0 : List (ExprK K₀)) {e : ExprK K} (hsub : sub = e.subterms) (hJt : cntEL sub sub.length ≤ cf.J) :
    ∀ (k p : ℕ) (b : BSt K₀ K), p + k = sub.length → PInv cf sub p b →
      ∀ m b', bpass.go cf rn sub sub0 (List.range' p k) b ≠ .fail (.internal m) b' := by
  intro k
  induction k with
  | zero => intro p b _ _ m b' h; simp [bpass.go] at h
  | succ k ih =>
    intro p b hpk hI m b' h
    obtain ⟨hP, hS, hcnt, hB, hbc⟩ := hI
    rw [List.range'_succ, bpass.go] at h
    have hp : p < sub.length := by omega
    cases hst : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hst] at h
      refine ih (p + 1) b1 (by omega) ⟨?_, bstep_go_sinv hrn.1 hS hst, ?_,
        bstep_go_base hsub hP.2.2.2 hB hbc hst⟩ m b' h
      · obtain ⟨hw, hl, hr, hf⟩ := hP
        exact ⟨bstep_go_winv hw hst, bstep_go_linv hl hst, bstep_go_rinv hr hst,
          by rw [bstep_go_fst hst, hf, List.range_succ]⟩
      · have := grow_le hst; rw [cntEL_succ]; omega
    | _ =>
      rw [hst] at h
      cases h
      all_goals
        refine bstep_ne_internal hsub hp hP hS hrn.1 hrn.2.1 hrn.2.2 (fun c hc => ?_) hB hbc hst
        have hEL : isELat sub p = true := by unfold isELat; rcases hc with hc | hc <;> rw [hc]
        have h1 := cntEL_mono sub (show p + 1 ≤ sub.length by omega)
        rw [cntEL_succ, hEL] at h1
        simp at h1
        omega


/-- `loopA`'s outcome: the fuel ran out, a repeat was refused, or a pass from reached choices. -/
theorem loopA_spec {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b : BSt K₀ K), Reached cf sub sub0 rn →
      (∃ bb, (loopA cf sub sub0 f rn tw b).1 = .fail (.outOfScope "fuel") bb) ∨
      (∃ bb, (loopA cf sub sub0 f rn tw b).1 = .fail (.outOfScope "repeat") bb) ∨
      (Reached cf sub sub0 (loopA cf sub sub0 f rn tw b).2.1 ∧
        bpass cf (loopA cf sub sub0 f rn tw b).2.1 sub sub0 [] [] (some []) = (loopA cf sub sub0 f rn tw b).1 ∧
        (loopA cf sub sub0 f rn tw b).1.isGF)
  | 0, rn, tw, b, _ => .inl ⟨b, rfl⟩
  | f + 1, rn, tw, b, hr => by
    rw [loopA]
    cases hs : loopStep cf sub sub0 rn tw with
    | inl x =>
      obtain ⟨r, rn1, tw1⟩ := x
      simp only
      unfold loopStep at hs
      dsimp only at hs
      split at hs
      all_goals first
        | (split_ifs at hs
           · simp only [Sum.inl.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, -, -⟩ := hs
             exact .inr (.inl ⟨_, rfl⟩))
        | (simp only [Sum.inl.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl, -⟩ := hs
           refine .inr (.inr ⟨hr, rfl, ?_⟩)
           rename_i x1 x2 x3 x4
           revert x2 x3 x4
           cases bpass cf rn sub sub0 [] [] (some []) <;> intros <;> simp_all [BR.isGF])
        | (split_ifs at hs; simp at hs)
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      exact loopA_spec f rn' tw' b2 (.step hr hs)

theorem pickC_ok_of_mem (cf : BCfg K₀ K) (e₀ : ExprK K₀) :
    ∀ (cs : List (RepCertC K₀ K)) (i : ℕ) (m : Option String),
      (∃ c ∈ cs, ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o) →
      ∀ w, (pickC cf e₀ cs i m).1 ≠ .error w
  | [], i, m, ⟨c, hc, _⟩, _ => absurd hc (List.not_mem_nil)
  | c' :: cs, i, m, ⟨c, hc, o, ho⟩, w => by
    unfold pickC
    split
    · simp
    · rename_i m' hm'
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [ho] at hm'; cases hm'
      · exact pickC_ok_of_mem cf e₀ cs _ _ ⟨c, hc, o, ho⟩ w


theorem cntEL_full : ∀ (l : List (ExprK K)), cntEL l l.length = (l.filter isEL).length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp [cntEL]
  | append_singleton l a ih =>
    have hpre : ∀ q, q < l.length → isELat (l ++ [a]) q = isELat l q := by
      intro q hq; simp [isELat, List.getElem?_append_left hq]
    have hc : cntEL (l ++ [a]) l.length = cntEL l l.length := by
      unfold cntEL
      congr 1
      apply List.filter_congr
      intro q hq
      exact hpre q (List.mem_range.mp hq)
    rw [List.length_append, List.length_singleton, cntEL_succ, hc, ih, List.filter_append,
      List.length_append]
    have : isELat (l ++ [a]) l.length = isEL a := by
      simp only [isELat, List.getElem?_append_right (le_refl _), Nat.sub_self]
      cases a <;> rfl
    rw [this]
    cases h : isEL a <;> simp [h]

theorem isEL_mapC {K₀' : Type} [Field K₀'] [DecidableEq K₀'] (φ : K₀' → K) (x : ExprK K₀') :
    isEL (x.mapC φ) = isEL x := by cases x <;> rfl

/-- **TB-S6's `internal` clause (stage 2a, L1 + L7): the builder never answers `internal`**, on every
input and for every representative. -/
theorem buildFQ_ne_internal (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (m : String) :
    buildFQ rep k e₀ ≠ .error (.internal m) := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hJt : cntEL (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms.length ≤
      (cfFQ rep k (nEL e₀)).J := by
    rw [cntEL_full, subterms_mapC hι, List.filter_map, List.length_map, nEL_eq]
    apply le_of_eq; congr 1; apply List.filter_congr; intro x _; exact isEL_mapC _ x
  have hσ : (cfFQ rep k (nEL e₀)).σ.length = (cfFQ rep k (nEL e₀)).J := symsFQ_length k _
  have hb : ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn →
      ∀ w b', bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] []
        (some []) ≠ .fail (.internal w) b' := by
    intro rn hr w b' h
    unfold bpass at h
    rw [List.range_eq_range'] at h
    refine bpass_go_ne_internal _ rn (reached_runOK hr) e₀.subterms rfl hJt _ 0 _ (by omega) ?_ w b' h
    exact ⟨⟨rfl, ⟨Nat.zero_le _, fun i e he => by simp at he, fun e he => by simp at he,
        fun i hi => by simp at hi⟩, IsRegularTowerK.base, rfl⟩, fun y hy => by simp [StC.init] at hy,
        by simp, BaseOK.nil _, BCov.nil _⟩
  unfold buildFQ buildC buildCT
  dsimp only
  rcases loopA_spec (cf := cfFQ rep k (nEL e₀)) (sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms)
      (sub0 := e₀.subterms) (fuelOf e₀) {} false BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hR, hbp, hgf⟩
  · split
    · rename_i w b _ _ hla; rw [hla] at hf; cases hf
      intro heq; split_ifs at heq <;> simp at heq
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  · split
    · rename_i w b _ _ hla; rw [hla] at hf; cases hf
      intro heq; split_ifs at heq <;> simp at heq
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  · split
    · rename_i w b rn tw hla
      rw [hla] at hbp hR
      intro heq
      split_ifs at heq
      · simp at heq
      · simp only [Except.error.injEq] at heq
        subst heq
        exact hb rn hR m b hbp
    all_goals first
      | (rename_i hla; rw [hla] at hgf; exact hgf.elim)
      | skip
    all_goals
      rename_i b1 rn tw hla
      rw [hla] at hbp hR
      have hc1 := pass1_cert_ok _ rn e₀ hσ hbp
      intro heq
      split_ifs at heq
      · exact pickC_ok_of_mem _ _ _ _ _ ⟨_, by simp, hc1⟩ _ heq
      · split at heq
        · split_ifs at heq
          · exact pickC_ok_of_mem _ _ _ _ _ ⟨_, by simp, hc1⟩ _ heq
          · exact pickC_ok_of_mem _ _ _ _ _ ⟨_, by simp, hc1⟩ _ heq
        · exact pickC_ok_of_mem _ _ _ _ _ ⟨_, by simp, hc1⟩ _ heq

end PassNoInternal

end Risch.TB
