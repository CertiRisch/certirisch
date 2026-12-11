import Risch.TB.Absorbed

/-!
# ADR 0055, stage 2: TB-S12b (`charged_le`) and TB-S12c (`reached_charged_kinds`)

TB-S12b: the charged pairs, coded `2p` or `2p + 1`, inject into twice the exp/log positions.
TB-S12c: along a pass every generator's position is an exp (exp generators) or a log (log and
witness generators) of the walk's subterms (`GInv`, preserved by every `bstep` step); a restart
(`rescale`, `rescaleE`) is at the exp position being visited, a split lists log generators'
positions (`bstep_restart`, `bpass_restart`); by induction on `Reached`.
-/

namespace Risch.TB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- An exp or a log node. -/
def isEL : ExprK K₀ → Bool
  | .exp _ | .log _ => true
  | _ => false

/-- The exp/log positions of a list. -/
def elPos (l : List (ExprK K₀)) : Finset ℕ :=
  (Finset.range l.length).filter fun p => isEL (l.getD p .x) = true

theorem nEL_eq (e : ExprK K₀) : nEL e = (e.subterms.filter isEL).length := by
  unfold nEL; congr 1

theorem card_elPos (l : List (ExprK K₀)) : (elPos l).card = (l.filter isEL).length := by
  induction l using List.reverseRecOn with
  | nil => simp [elPos]
  | append_singleton l a ih =>
    have hsplit : elPos (l ++ [a]) = elPos l ∪
        (if isEL a = true then {l.length} else ∅) := by
      ext p
      simp only [elPos, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton,
        Finset.mem_union]
      constructor
      · rintro ⟨hp, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · left; refine ⟨hp, ?_⟩
          rwa [List.getD_append _ _ _ _ hp] at hm
        · right; rw [List.getD_append_right _ _ _ _ le_rfl] at hm; simp at hm; simp [hm]
      · rintro (⟨hp, hm⟩ | h)
        · exact ⟨by omega, by rwa [List.getD_append _ _ _ _ hp]⟩
        · split_ifs at h with ha
          · simp at h; subst h
            exact ⟨by omega, by rw [List.getD_append_right _ _ _ _ le_rfl]; simpa using ha⟩
          · simp at h
    rw [hsplit, List.filter_append, List.length_append, ← ih]
    split_ifs with ha
    · rw [Finset.card_union_of_disjoint]
      · simp [List.filter, ha]
      · simp [elPos]
    · simp only [Finset.union_empty]
      simp [List.filter, Bool.not_eq_true] at ha ⊢
      simp [ha]

/-- The positions of a list where `P` holds (generalizes `elPos`). -/
def posP (P : ExprK K₀ → Bool) (l : List (ExprK K₀)) : Finset ℕ :=
  (Finset.range l.length).filter fun p => P (l.getD p .x) = true

theorem card_posP (P : ExprK K₀ → Bool) (l : List (ExprK K₀)) : (posP P l).card = (l.filter P).length := by
  induction l using List.reverseRecOn with
  | nil => simp [posP]
  | append_singleton l a ih =>
    have hsplit : posP P (l ++ [a]) = posP P l ∪
        (if P a = true then {l.length} else ∅) := by
      ext p
      simp only [posP, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton,
        Finset.mem_union]
      constructor
      · rintro ⟨hp, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · left; refine ⟨hp, ?_⟩
          rwa [List.getD_append _ _ _ _ hp] at hm
        · right; rw [List.getD_append_right _ _ _ _ le_rfl] at hm; simp at hm; simp [hm]
      · rintro (⟨hp, hm⟩ | h)
        · exact ⟨by omega, by rwa [List.getD_append _ _ _ _ hp]⟩
        · split_ifs at h with ha
          · simp at h; subst h
            exact ⟨by omega, by rw [List.getD_append_right _ _ _ _ le_rfl]; simpa using ha⟩
          · simp at h
    rw [hsplit, List.filter_append, List.length_append, ← ih]
    split_ifs with ha
    · rw [Finset.card_union_of_disjoint]
      · simp [List.filter, ha]
      · simp [posP]
    · simp only [Finset.union_empty]
      simp [List.filter, Bool.not_eq_true] at ha ⊢
      simp [ha]

/-- An exp node. -/
def isE : ExprK K₀ → Bool
  | .exp _ => true
  | _ => false

theorem nE_eq (e : ExprK K₀) : nE e = (posP isE e.subterms).card := by
  rw [card_posP]; unfold nE; congr 1

/-- **(known debt 27, the restart alternative) The kind-`1` pairs are at most `nE`**: they are at
distinct exp positions. -/
theorem charged1_le (e₀ : ExprK K₀) (charged : List (ℕ × ℕ))
    (hc : ∀ kp ∈ charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c))
    (hnd : charged.Nodup) : (charged.filter (·.1 = 1)).length ≤ nE e₀ := by
  have hnd' := hnd.filter (fun kp : ℕ × ℕ => decide (kp.1 = 1))
  have hinj : Set.InjOn Prod.snd {kp | kp ∈ charged.filter (fun kp => decide (kp.1 = 1))} := by
    rintro ⟨k₁, p₁⟩ h₁ ⟨k₂, p₂⟩ h₂ heq
    simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at h₁ h₂
    simp only at heq
    rw [h₁.2, h₂.2, heq]
  have himg : ((charged.filter (fun kp => decide (kp.1 = 1))).toFinset.image Prod.snd) ⊆
      posP isE e₀.subterms := by
    intro z hz
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
    obtain ⟨⟨k, p⟩, ⟨hkp, hk⟩, rfl⟩ := hz
    obtain ⟨hlt, -, he⟩ := hc _ hkp
    simp only at hk
    obtain ⟨-, c, hc'⟩ := he (by simp only; omega)
    simp only [posP, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, by simp only at hc'; rw [hc']; rfl⟩
  have h1 : (charged.filter (fun kp => decide (kp.1 = 1))).length =
      ((charged.filter (fun kp => decide (kp.1 = 1))).toFinset.image Prod.snd).card := by
    rw [Finset.card_image_of_injOn (by intro a ha b hb; exact hinj (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)),
      List.toFinset_card_of_nodup hnd']
  have h2 := Finset.card_le_card himg
  rw [← nE_eq] at h2
  omega

/-- **TB-S12b (v4, re-review L-1). The measure is bounded:** the charged pairs are `(0, p)`, `(1, p)`
for exp positions `p` and `(2, p)` for log positions `p`, without repetition, so at most
`2·nEL e₀`. -/
theorem charged_le (e₀ : ExprK K₀) (rn : BRun K)
    (hc : ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c))
    (hnd : rn.charged.Nodup) : rn.charged.length ≤ 2 * nEL e₀ := by
  let code : ℕ × ℕ → ℕ := fun kp => 2 * kp.2 + (if kp.1 = 1 then 1 else 0)
  have hinj : Set.InjOn code {kp | kp ∈ rn.charged} := by
    rintro ⟨k₁, p₁⟩ h₁ ⟨k₂, p₂⟩ h₂ heq
    simp only [code] at heq
    obtain ⟨-, h1l, h1e⟩ := hc _ h₁
    obtain ⟨-, h2l, h2e⟩ := hc _ h₂
    have ha : (if k₁ = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hb : (if k₂ = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hp : p₁ = p₂ := by omega
    subst hp
    simp only [Prod.mk.injEq, and_true]
    by_cases hk1 : k₁ = 2 <;> by_cases hk2 : k₂ = 2
    · omega
    · obtain ⟨c, hc1⟩ := h1l hk1; obtain ⟨-, c', hc2⟩ := h2e hk2; rw [hc1] at hc2; cases hc2
    · obtain ⟨c, hc1⟩ := h2l hk2; obtain ⟨-, c', hc2⟩ := h1e hk1; rw [hc1] at hc2; cases hc2
    · have := (h1e hk1).1; have := (h2e hk2).1
      have e1 : (if k₁ = 1 then 1 else 0) = (if k₂ = 1 then 1 else 0) := by omega
      by_cases h1 : k₁ = 1 <;> by_cases h2 : k₂ = 1 <;> simp [h1, h2] at e1 <;> omega
  have himg : (rn.charged.toFinset.image code) ⊆
      (elPos e₀.subterms).biUnion fun p => {2 * p, 2 * p + 1} := by
    intro z hz
    simp only [Finset.mem_image, List.mem_toFinset] at hz
    obtain ⟨⟨k, p⟩, hkp, rfl⟩ := hz
    obtain ⟨hlt, hl, he⟩ := hc _ hkp
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨p, ?_, ?_⟩
    · simp only [elPos, Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, ?_⟩
      by_cases hk : k = 2
      · obtain ⟨c, hc'⟩ := hl hk; simp only at hc'; rw [hc']; rfl
      · obtain ⟨-, c, hc'⟩ := he hk; simp only at hc'; rw [hc']; rfl
    · simp only [code]; split_ifs <;> simp
  have h1 : rn.charged.length = (rn.charged.toFinset.image code).card := by
    rw [Finset.card_image_of_injOn (by intro a ha b hb; exact hinj (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)),
      List.toFinset_card_of_nodup hnd]
  have h2 := Finset.card_le_card himg
  have h3 : ((elPos e₀.subterms).biUnion fun p => ({2 * p, 2 * p + 1} : Finset ℕ)).card ≤
      2 * (elPos e₀.subterms).card := by
    calc _ ≤ ∑ p ∈ elPos e₀.subterms, ({2 * p, 2 * p + 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ elPos e₀.subterms, 2 := Finset.sum_le_sum fun p _ => Finset.card_le_two
      _ = 2 * (elPos e₀.subterms).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h4 : (elPos e₀.subterms).card = nEL e₀ := by rw [card_elPos, nEL_eq]
  omega

/-! ## TB-S12c: the generators' positions along a pass -/

section Kinds

theorem apply_cases (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) (epos : List ℕ) (base : List (Piece K × Bool)) :
    (∃ b', b.apply cf sub sub0 p a L a0 gen ev epos base = .go b' ∧
      ∃ s', visitC cf.σ L sub b.s p a = .ok s' ∧ b'.s = s' ∧
        b'.isExp = b.isExp ++ (gen.map ([·])).getD [] ∧ b'.gpos = b.gpos ++ (gen.map fun _ => [p]).getD []) ∨
    (∃ w b', b.apply cf sub sub0 p a L a0 gen ev epos base = .fail w b') := by
  unfold BSt.apply
  cases h : visitC cf.σ L sub b.s p a with
  | ok s' => exact .inl ⟨_, rfl, s', rfl, rfl, rfl, rfl⟩
  | error m => exact .inr ⟨_, _, rfl⟩

/-- Whether an annotation pushes a generator. -/
def AnnC.pushes : AnnC K → Bool
  | .genL _ | .genE .. | .genW .. => true
  | _ => false

theorem visitC_genW {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {u : LW K} {hh : K} (h : visitC σ L sub s p (.genW u hh) = .ok s') : s'.n = s.n + 1 := by
  simp only [visitC] at h
  by_cases h0 : LW.eval s.n u = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h0, pure, Except.pure] at h; subst h; rfl

/-- A visit's effect on the number of generators. -/
theorem visitC_n {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K} {p : ℕ}
    {a : AnnC K} (h : visitC σ L sub s p a = .ok s') :
    s'.n = s.n + (if a.pushes then 1 else 0) := by
  by_cases hw : ∃ u hh, a = .genW u hh
  · obtain ⟨u, hh, rfl⟩ := hw
    rw [visitC_genW h]; rfl
  · push Not at hw
    obtain ⟨-, hv⟩ := visitC_ok (fun u hh => hw u hh) h
    cases hv <;> simp [StC.set, StC.push, AnnC.pushes]

/-- The generators' positions: one per generator, at an exp (exp generators) or a log (log and
witness generators) of the walk's subterms. -/
def GInv (sub : List (ExprK K)) (b : BSt K₀ K) : Prop :=
  b.gpos.length = b.s.n ∧ b.isExp.length = b.s.n ∧ ∀ j < b.s.n,
    (b.isExp.getD j false = true → ∃ c, sub[b.gpos.getD j 0]? = some (.exp c)) ∧
    (b.isExp.getD j false = false → ∃ c, sub[b.gpos.getD j 0]? = some (.log c))

theorem GInv.extend {sub : List (ExprK K)} {b : BSt K₀ K} (hg : GInv sub b) (gen : Option Bool) (p : ℕ) (b' : BSt K₀ K)
    (hn : b'.s.n = b.s.n + (if gen.isSome then 1 else 0))
    (hi : b'.isExp = b.isExp ++ (gen.map ([·])).getD [])
    (hp : b'.gpos = b.gpos ++ (gen.map fun _ => [p]).getD [])
    (hk : ∀ e, gen = some e → if e then ∃ c, sub[p]? = some (.exp c) else ∃ c, sub[p]? = some (.log c)) :
    GInv sub b' := by
  obtain ⟨hgl, hil, hj⟩ := hg
  cases gen with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero, Option.map_none,
      Option.getD_none, List.append_nil] at hn hi hp
    refine ⟨by rw [hp, hn, hgl], by rw [hi, hn, hil], fun j hjn => ?_⟩
    rw [hi, hp]; exact hj j (hn ▸ hjn)
  | some e =>
    simp only [Option.isSome_some, ite_true, Option.map_some, Option.getD_some] at hn hi hp
    refine ⟨by rw [hp, hn, List.length_append, hgl]; rfl, by rw [hi, hn, List.length_append, hil]; rfl,
      fun j hjn => ?_⟩
    rw [hi, hp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hn ▸ hjn) with hlt | rfl
    · rw [List.getD_append _ _ _ _ (hil ▸ hlt), List.getD_append _ _ _ _ (hgl ▸ hlt)]
      exact hj j hlt
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have hk' := hk e rfl
      simp only [hil, hgl, Nat.sub_self, List.getD_cons_zero]
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hk' <;> simp [hk']

theorem apply_ginv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (hg : GInv sub b) (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hpush : a.pushes = gen.isSome)
    (hk : ∀ e, gen = some e → if e then ∃ c, sub[p]? = some (.exp c) else ∃ c, sub[p]? = some (.log c)) :
    GInv sub b' := by
  rcases apply_cases cf sub sub0 b p a L a0 gen ev epos base with ⟨b'', h1, s', hv, hs, hi, hp⟩ | ⟨w, b'', h1⟩
  · rw [h] at h1; cases h1
    refine hg.extend gen p b' ?_ hi hp hk
    rw [hs, visitC_n hv, hpush]
  · rw [h] at h1; cases h1

theorem try_genE {β : Type} {o1 o2 : Option β} {f g : β → AnnC K} {a : AnnC K}
    (h : (o1.map f <|> o2.map g) = some a) : (∃ x, a = f x) ∨ (∃ x, a = g x) := by
  cases o1 with
  | some x => left; simp at h; exact ⟨x, h.symm⟩
  | none =>
    cases o2 with
    | some x => right; simp at h; exact ⟨x, h.symm⟩
    | none => simp at h

theorem foldl_go_inv {α : Type} (f : BR K₀ K → α → BR K₀ K) (Q : BSt K₀ K → Prop)
    (hf : ∀ acc u, (∀ bb, acc = .go bb → Q bb) → ∀ bb', f acc u = .go bb' → Q bb') :
    ∀ (l : List α) acc, (∀ bb, acc = .go bb → Q bb) → ∀ bb', l.foldl f acc = .go bb' → Q bb'
  | [], acc, h => h
  | u :: l, acc, h => foldl_go_inv f Q hf l (f acc u) (hf acc u h)

theorem logConstAnn_rwL {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    ∃ N' k' m', a = .rwL N' k' m' := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h; exact ⟨_, _, _, rfl⟩) | (cases h; done) | skip

theorem logRw_ginv {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hg : GInv sub b) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    GInv sub b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first | exact apply_ginv hg h rfl (fun e he => by cases he) | skip
  all_goals
    obtain ⟨N', k', m', hh⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    exact (‹∀ (N' : ℕ) (k' m' : List ℤ), _ = AnnC.rwL N' k' m' → False› _ _ _ hh).elim

theorem bstep_go_ginv {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (hg : GInv sub b) (h : bstep cf rn sub sub0 b p = .go b') :
    GInv sub b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (refine apply_ginv hg h rfl ?_; intro e he; cases he; done)
    | exact logRw_ginv hg h
    | (refine apply_ginv hg h rfl ?_; intro e he; cases he; simp only [Bool.false_eq_true, ite_false]
       exact ⟨_, ‹sub[p]? = some (ExprK.log _)›⟩)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       refine apply_ginv hg hap ?_ ?_
       · rcases try_genE ‹(_ <|> _) = some _› with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rfl
       · intro e he; cases he; rw [if_pos rfl]; exact ⟨_, ‹sub[p]? = some (ExprK.exp _)›⟩)
    | (refine logRw_ginv (foldl_go_inv _ (GInv sub) ?_ _ _ ?_ _ ‹List.foldl _ _ _ = BR.go _›) h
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
                 refine (hacc bb rfl).extend (some false) p _ ?_ rfl rfl ?_
                 · simp only [Option.isSome_some, ite_true]; exact visitC_genW hvis
                 · intro e he; cases he; simp only [Bool.false_eq_true, ite_false]
                   exact ⟨_, ‹sub[p]? = some (ExprK.log _)›⟩
               · cases hf
         | _ => simp at hf
       · intro bb hbb; cases hbb; exact hg)
    | skip
  all_goals
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have hG := apply_ginv hg hap (by
      rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [hm] <;> rfl) (by
      intro e he; cases he; rw [if_pos rfl]; exact ⟨_, ‹sub[p]? = some (ExprK.exp _)›⟩)
    exact hG

/-- A result of a pass step that is not a restart. -/
def BR.isGF : BR K₀ K → Prop
  | .go _ | .fail _ _ => True
  | _ => False

theorem foldl_isGF {α : Type} (f : BR K₀ K → α → BR K₀ K)
    (hf : ∀ acc u, acc.isGF → (f acc u).isGF) : ∀ (l : List α) acc, acc.isGF → (l.foldl f acc).isGF
  | [], _, h => h
  | u :: l, acc, h => foldl_isGF f hf l (f acc u) (hf acc u h)

theorem foldl_isGF' {α : Type} {f : BR K₀ K → α → BR K₀ K} {l : List α} {acc r : BR K₀ K}
    (h : l.foldl f acc = r) (hf : ∀ acc u, acc.isGF → (f acc u).isGF) (hacc : acc.isGF) : r.isGF :=
  h ▸ foldl_isGF f hf l acc hacc

theorem apply_isGF (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) (epos : List ℕ) (base : List (Piece K × Bool)) :
    (b.apply cf sub sub0 p a L a0 gen ev epos base).isGF := by
  rcases apply_cases cf sub sub0 b p a L a0 gen ev epos base with ⟨b', h, -⟩ | ⟨w, b', h⟩ <;>
    rw [h] <;> trivial

theorem logRw_isGF (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (c : ExprK K) : (bstep.logRw cf sub sub0 b p c).isGF := by
  unfold bstep.logRw
  dsimp only
  repeat' split
  all_goals first | trivial | exact apply_isGF _ _ _ _ _ _ _ _ _ _ _ _

theorem apply_isGF' {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {r : BR K₀ K} (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) : r.isGF :=
  h ▸ apply_isGF _ _ _ _ _ _ _ _ _ _ _ _

theorem logRw_isGF' {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {c : ExprK K} {r : BR K₀ K} (h : bstep.logRw cf sub sub0 b p c = r) : r.isGF :=
  h ▸ logRw_isGF _ _ _ _ _ _

/-- **A restart's position and kind** (TB-S12c's step): a tower rescale or a re-basing is at the
exp position being visited; a split lists log positions (the log generators' `gpos`). -/
theorem bstep_restart {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b : BSt K₀ K} {p : ℕ} (hg : GInv sub b) :
    (∀ upd p' b', bstep cf rn sub sub0 b p = .rescale upd p' b' → p' = p ∧ ∃ c, sub[p]? = some (.exp c)) ∧
    (∀ upd p' b', bstep cf rn sub sub0 b p = .rescaleE upd p' b' → p' = p ∧ ∃ c, sub[p]? = some (.exp c)) ∧
    (∀ ps b', bstep cf rn sub sub0 b p = .rescaleS ps b' → ∀ g ∈ ps, ∃ c, sub[g]? = some (.log c)) := by
  obtain ⟨hgl, hil, hj⟩ := hg
  refine ⟨fun upd p' b' h => ?_, fun upd p' b' h => ?_, fun ps b' h => ?_⟩ <;>
  · unfold bstep at h
    dsimp only at h
    repeat' (split at h)
    all_goals first | (cases h; done) | skip
    all_goals first
      | (cases h; exact ⟨rfl, _, ‹sub[p]? = some (ExprK.exp _)›⟩)
      | (simpa [BR.isGF] using apply_isGF' h)
      | (simpa [BR.isGF] using logRw_isGF' h)
      | (cases h
         intro g hg'
         simp only [List.mem_eraseDups, List.mem_filter, List.mem_map] at hg'
         obtain ⟨⟨l, hl, rfl⟩, -⟩ := hg'
         simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
           decide_eq_true_eq] at hl
         exact (hj l.1 l.2).2 (by simpa using hl.2))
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
      | skip


theorem nodup_eraseDups' {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- (stage 2b) A split request lists new, distinct, unsplit log positions. -/
theorem bstep_rescaleS_fresh {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ} {ps : List ℕ} {b' : BSt K₀ K}
    (h : bstep cf rn sub sub0 b p = .rescaleS ps b') :
    ps ≠ [] ∧ ps.Nodup ∧ ∀ g ∈ ps, g ∉ rn.splitAt := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (cases h
       refine ⟨fun he => ?_, nodup_eraseDups' _, fun g hg' hs => ?_⟩
       · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ‹_ ≠ []›
         have : x ∈ List.eraseDups _ := List.mem_eraseDups.mpr hx
         rw [he] at this
         exact List.not_mem_nil this
       · rw [List.mem_eraseDups, List.mem_filter] at hg'
         have := hg'.2
         simp [List.contains_iff_mem, hs] at this)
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
    | skip

theorem bpass_go_rescaleS_fresh (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K))
    (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), GInv sub b → ∀ qs b',
      bpass.go cf rn sub sub0 ps b = .rescaleS qs b' → qs ≠ [] ∧ qs.Nodup ∧ ∀ g ∈ qs, g ∉ rn.splitAt
  | [], b, _ => by intros; simp_all [bpass.go]
  | p :: ps, b, hg => by
    intro qs b' h
    rw [bpass.go] at h
    cases hst : bstep cf rn sub sub0 b p with
    | go b₁ =>
      rw [hst] at h
      exact bpass_go_rescaleS_fresh cf rn sub sub0 ps b₁ (bstep_go_ginv hg hst) qs b' h
    | rescaleS u b₁ =>
      rw [hst] at h
      cases h
      exact bstep_rescaleS_fresh hst
    | _ => rw [hst] at h; cases h

theorem bpass_rescaleS_fresh (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K))
    (sub0 : List (ExprK K₀)) (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀)))
    {qs : List ℕ} {b' : BSt K₀ K} (h : bpass cf rn sub sub0 L epos L0 = .rescaleS qs b') :
    qs ≠ [] ∧ qs.Nodup ∧ ∀ g ∈ qs, g ∉ rn.splitAt := by
  unfold bpass at h
  exact bpass_go_rescaleS_fresh cf rn sub sub0 _ _
    ⟨rfl, rfl, fun j hj => by simp [StC.init] at hj⟩ qs b' h

/-- A restart's kinds and positions, along a pass. -/
def RestartOK (sub : List (ExprK K)) (r : BR K₀ K) : Prop :=
  (∀ upd p' b', r = .rescale upd p' b' → ∃ c, sub[p']? = some (.exp c)) ∧
  (∀ upd p' b', r = .rescaleE upd p' b' → ∃ c, sub[p']? = some (.exp c)) ∧
  (∀ ps b', r = .rescaleS ps b' → ∀ g ∈ ps, ∃ c, sub[g]? = some (.log c))

theorem bpass_go_restart (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), GInv sub b → RestartOK sub (bpass.go cf rn sub sub0 ps b)
  | [], b, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [bpass.go]
  | p :: ps, b, hg => by
    rw [bpass.go]
    cases hst : bstep cf rn sub sub0 b p with
    | go b' => exact bpass_go_restart cf rn sub sub0 ps b' (bstep_go_ginv hg hst)
    | fail w b' => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
    | rescale upd p' b' =>
      obtain ⟨h1, -, -⟩ := bstep_restart (rn := rn) (cf := cf) (sub0 := sub0) (p := p) hg
      obtain ⟨rfl, hc⟩ := h1 upd p' b' hst
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
    | rescaleE upd p' b' =>
      obtain ⟨-, h1, -⟩ := bstep_restart (rn := rn) (cf := cf) (sub0 := sub0) (p := p) hg
      obtain ⟨rfl, hc⟩ := h1 upd p' b' hst
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
    | rescaleS qs b' =>
      obtain ⟨-, -, h1⟩ := bstep_restart (rn := rn) (cf := cf) (sub0 := sub0) (p := p) hg
      have := h1 qs b' hst
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all

theorem bpass_restart (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) :
    RestartOK sub (bpass cf rn sub sub0 L epos L0) := by
  unfold bpass
  exact bpass_go_restart cf rn sub sub0 _ _ ⟨rfl, rfl, fun j hj => by simp [StC.init] at hj⟩

end Kinds

section S12c

/-- The charged pairs' positions, on a list of subterms (TB-S12c's invariant). -/
def ChargedOK (sub0 : List (ExprK K₀)) (charged : List (ℕ × ℕ)) : Prop :=
  ∀ kp ∈ charged, kp.2 < sub0.length ∧
    (kp.1 = 2 → ∃ c, sub0.getD kp.2 .x = .log c) ∧
    (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, sub0.getD kp.2 .x = .exp c)

theorem reached_chargedOK {cf : BCfg K₀ K} {sub0 : List (ExprK K₀)} {rn : BRun K}
    (hι : Function.Injective cf.ι)
    (hr : Reached cf (sub0.map (ExprK.mapC cf.ι)) sub0 rn) : ChargedOK sub0 rn.charged := by
  have kinds : ∀ (p : ℕ) (c : ExprK K), (sub0.map (ExprK.mapC cf.ι))[p]? = some c →
      p < sub0.length ∧ ∃ y, sub0.getD p .x = y ∧ ExprK.mapC cf.ι y = c := by
    intro p c h
    rw [List.getElem?_map] at h
    cases h0 : sub0[p]? with
    | none => simp [h0] at h
    | some y =>
      rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨(List.getElem?_eq_some_iff.mp h0).1, y, by simp [List.getD_eq_getElem?_getD, h0], h⟩
  have hexp : ∀ p c, (sub0.map (ExprK.mapC cf.ι))[p]? = some (.exp c) →
      p < sub0.length ∧ ∃ c, sub0.getD p .x = .exp c := by
    intro p c h
    obtain ⟨hl, y, hx, hm⟩ := kinds p _ h
    refine ⟨hl, ?_⟩
    cases y <;> simp [ExprK.mapC] at hm
    exact ⟨_, hx⟩
  have hlog : ∀ p c, (sub0.map (ExprK.mapC cf.ι))[p]? = some (.log c) →
      p < sub0.length ∧ ∃ c, sub0.getD p .x = .log c := by
    intro p c h
    obtain ⟨hl, y, hx, hm⟩ := kinds p _ h
    refine ⟨hl, ?_⟩
    cases y <;> simp [ExprK.mapC] at hm
    exact ⟨_, hx⟩
  induction hr with
  | init => intro kp hkp; simp at hkp
  | @step rn rn' tw tw' b _ hstep ih =>
    unfold loopStep at hstep
    dsimp only at hstep
    have hR := bpass_restart cf rn (sub0.map (ExprK.mapC cf.ι)) sub0 [] [] (some [])
    split at hstep
    · rename_i upd p b' hb
      obtain ⟨c, hc⟩ := hR.1 upd p b' hb
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      intro kp hkp
      simp only [List.mem_append, List.mem_singleton, List.mem_filter] at hkp
      rcases hkp with ⟨hkp, -⟩ | rfl
      · exact ih kp hkp
      · obtain ⟨hl, c', hc'⟩ := hexp p c hc
        exact ⟨hl, fun h => by simp at h, fun _ => ⟨by omega, c', hc'⟩⟩
    · rename_i ps b' hb
      have hps := hR.2.2 ps b' hb
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      intro kp hkp
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hkp
      rcases hkp with ⟨hkp, -⟩ | ⟨g, hg, rfl⟩
      · exact ih kp hkp
      · obtain ⟨c, hc⟩ := hps g hg
        obtain ⟨hl, c', hc'⟩ := hlog g c hc
        exact ⟨hl, fun _ => ⟨c', hc'⟩, fun h => absurd rfl h⟩
    · rename_i upd p b' hb
      obtain ⟨c, hc⟩ := hR.2.1 upd p b' hb
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      intro kp hkp
      simp only [List.mem_append, List.mem_singleton] at hkp
      rcases hkp with hkp | rfl
      · exact ih kp hkp
      · obtain ⟨hl, c', hc'⟩ := hexp p c hc
        exact ⟨hl, fun h => by simp at h, fun _ => ⟨by omega, c', hc'⟩⟩
    · simp at hstep

/-- **TB-S12c (signed off 2026-11-25, review of v5 L-2). The charged pairs' positions:** the fourth
invariant of `Reached`, `charged_le`'s `hc`. Every pair charged on choices reached from `{}` is at a
position of `e₀`'s subterms of the matching kind: `(2, p)` at a log, `(0, p)` and `(1, p)` at an exp.
Proof: `rescaleS` lists log positions (`gpos` of log generators, `GInv`); `.rescale`/`.rescaleE`
carry the exp position being visited (`bstep_restart`); `(e₀.mapC ι).subterms` and `e₀.subterms`
agree position by position. -/
theorem reached_charged_kinds (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (rn : BRun (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn) :
    ∀ kp ∈ rn.charged, kp.2 < e₀.subterms.length ∧
      (kp.1 = 2 → ∃ c, e₀.subterms.getD kp.2 .x = .log c) ∧
      (kp.1 ≠ 2 → kp.1 < 2 ∧ ∃ c, e₀.subterms.getD kp.2 .x = .exp c) := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  rw [subterms_mapC hι] at hr
  exact reached_chargedOK hι hr

end S12c


/-! ## TB-S12a (restated, by construction) and TB-S12 (restated) -/

section S12

/-- A pass's refusals are never `outOfScope`. -/
def BR.notOOS : BR K₀ K → Prop
  | .fail (.outOfScope _) _ => False
  | _ => True

theorem apply_notOOS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {r : BR K₀ K} (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) : r.notOOS := by
  subst h; unfold BSt.apply; split <;> trivial

theorem logConstAnn_notOOS {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {w : RefuseC}
    (h : logConstAnn cf b N k κ = .error w) : ∀ m, w ≠ .outOfScope m := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | (cases h; intro m hm; cases hm) | skip

theorem logRw_notOOS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {c : ExprK K} {r : BR K₀ K} (h : bstep.logRw cf sub sub0 b p c = r) : r.notOOS := by
  subst h
  unfold bstep.logRw
  dsimp only
  repeat' split
  all_goals first | trivial | exact apply_notOOS rfl | skip
  all_goals
    rename_i hl
    have hn := logConstAnn_notOOS hl
    revert hn
    rename_i w
    cases w <;> simp [BR.notOOS]

theorem foldl_pred {α : Type} (P : BR K₀ K → Prop) (f : BR K₀ K → α → BR K₀ K)
    (hf : ∀ acc u, P acc → P (f acc u)) : ∀ (l : List α) acc, P acc → P (l.foldl f acc)
  | [], _, h => h
  | u :: l, acc, h => foldl_pred P f hf l (f acc u) (hf acc u h)

theorem bstep_notOOS {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b : BSt K₀ K} {p : ℕ} : (bstep cf rn sub sub0 b p).notOOS := by
  unfold bstep
  dsimp only
  repeat' split
  all_goals first | trivial | exact apply_notOOS rfl | exact logRw_notOOS rfl | skip
  all_goals
    refine foldl_pred BR.notOOS _ ?_ _ _ trivial
    intro acc u hacc
    cases acc with
    | go bb =>
      dsimp only
      split
      · trivial
      · split
        · trivial
        · split <;> trivial
    | _ => exact hacc

theorem bpass_notOOS (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀))) :
    (bpass cf rn sub sub0 L epos L0).notOOS := by
  unfold bpass
  generalize List.range sub.length = ps
  generalize (⟨StC.init, [], L, epos, [], [], [], L0.map fun L0 => (StC.init, [], L0), []⟩ : BSt K₀ K) = b
  induction ps generalizing b with
  | nil => rw [bpass.go]; trivial
  | cons p ps ih =>
    rw [bpass.go]
    have := bstep_notOOS (cf := cf) (rn := rn) (sub := sub) (sub0 := sub0) (b := b) (p := p)
    split
    · exact ih _
    · assumption

theorem pickC_ne_oos (cf : BCfg K₀ K) (e₀ : ExprK K₀) (str : String) :
    ∀ (cs : List (RepCertC K₀ K)) (i : ℕ) (m : Option String),
      (pickC cf e₀ cs i m).1 ≠ .error (.outOfScope str)
  | [], i, m => by simp [pickC]
  | c :: cs, i, m => by
    unfold pickC
    split
    · simp
    · exact pickC_ne_oos cf e₀ str cs _ _

/-- A restart charges a nonempty list of new, pairwise distinct pairs (by construction). -/
theorem loopStep_inr {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {rn rn' : BRun K} {tw tw' : Bool} {b : BSt K₀ K}
    (h : loopStep cf sub sub0 rn tw = .inr (rn', tw', b)) :
    ∃ new, new ≠ [] ∧
      ((rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 = 1) ∨
        (rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)) ∧
      (∀ kp ∈ new, kp ∉ rn.charged) ∧ new.Nodup ∧ rn'.passes = rn.passes + 1 := by
  unfold loopStep at h
  dsimp only at h
  split at h
  all_goals first | (simp at h; done) | skip
  all_goals
    split_ifs at h with hf
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true,
      List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hf
    refine ⟨_, hf.1.1, ?_, fun kp hkp hmem => ?_, hf.2, rfl⟩
    · first
        | exact .inl ⟨rfl, by simp⟩
        | exact .inr ⟨rfl, by simp⟩
    · have := hf.1.2 kp hkp
      simp_all

/-- (stage 2b) Every charged split position is in `splitAt`. -/
theorem reached_split {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : ∀ g, (2, g) ∈ rn.charged → g ∈ rn.splitAt := by
  induction hr with
  | init => intro g hg; simp at hg
  | @step rn rn' tw tw' b _ hstep ih =>
    unfold loopStep at hstep
    dsimp only at hstep
    split at hstep
    all_goals first | (simp at hstep; done) | skip
    all_goals
      split_ifs at hstep
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, -, -⟩ := hstep
      intro g hg
      simp only [List.mem_append, List.mem_singleton, List.mem_map, Prod.mk.injEq,
        List.mem_filter] at hg ⊢
      first
        | (rcases hg with ⟨hg, -⟩ | ⟨h1, -⟩
           · exact ih g hg
           · omega)
        | (rcases hg with hg | ⟨h1, -⟩
           · exact ih g hg
           · omega)
        | (rcases hg with ⟨hg, -⟩ | ⟨g', hg', h1, rfl⟩
           · exact Or.inl (ih g hg)
           · exact Or.inr hg')

/-- (stage 2b) **A split never refuses `"repeat"`** on choices reached from `{}`. -/
theorem loopStep_rescaleS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {rn : BRun K} {tw : Bool} {ps : List ℕ} {b : BSt K₀ K} (hr : Reached cf sub sub0 rn)
    (h : bpass cf rn sub sub0 [] [] (some []) = .rescaleS ps b) :
    ∃ x, loopStep cf sub sub0 rn tw = .inr x := by
  obtain ⟨hne, hnd, hns⟩ := bpass_rescaleS_fresh cf rn sub sub0 [] [] (some []) h
  have hsp := reached_split hr
  have hf : (!(ps.map ((2, ·))).isEmpty && (ps.map ((2, ·))).all (fun kp => !rn.charged.contains kp) &&
      decide (ps.map ((2, ·))).Nodup) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨by simpa using hne, fun kp hkp => ?_⟩, hnd.map (fun a b h => by simpa using h)⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hkp
    have : (2, g) ∉ rn.charged := fun hm => hns g hg (hsp g hm)
    simpa [List.contains_iff_mem] using this
  unfold loopStep
  dsimp only
  rw [h]
  simp only [hf, Bool.not_true, Bool.false_eq_true, if_false]
  exact ⟨_, rfl⟩

/-- (known debt 27, option (a′), the lead 2026-12-09) **Both re-basing sites are guarded:** `bstep`
re-bases only at an uncharged position (as on `main`). -/
theorem bstep_rescaleE_fresh {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ} (hg : GInv sub b) {upd : List (ℕ × ℕ)} {p' : ℕ}
    {b' : BSt K₀ K} (h : bstep cf rn sub sub0 b p = .rescaleE upd p' b') : (1, p') ∉ rn.charged := by
  obtain ⟨-, h1, -⟩ := bstep_restart (rn := rn) (cf := cf) (sub0 := sub0) (p := p) hg
  obtain ⟨rfl, -⟩ := h1 upd p' b' h
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (cases h
       rename_i hc
       simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
       intro hm
       have h2 := hc.2
       rw [List.contains_iff_mem.mpr hm] at h2
       exact Bool.noConfusion h2)
    | (rename_i hc
       intro hm
       rw [List.contains_iff_mem.mpr hm, if_pos rfl] at hc
       cases hc)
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
    | skip

theorem bpass_go_rescaleE_fresh (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K))
    (sub0 : List (ExprK K₀)) :
    ∀ (ps : List ℕ) (b : BSt K₀ K), GInv sub b → ∀ upd p' b',
      bpass.go cf rn sub sub0 ps b = .rescaleE upd p' b' → (1, p') ∉ rn.charged
  | [], b, _ => by intros; simp_all [bpass.go]
  | p :: ps, b, hg => by
    intro upd p' b' h
    rw [bpass.go] at h
    cases hst : bstep cf rn sub sub0 b p with
    | go b₁ =>
      rw [hst] at h
      exact bpass_go_rescaleE_fresh cf rn sub sub0 ps b₁ (bstep_go_ginv hg hst) upd p' b' h
    | rescaleE u q b₁ =>
      rw [hst] at h
      cases h
      exact bstep_rescaleE_fresh hg hst
    | _ => rw [hst] at h; cases h

/-- **No re-basing repeats** (the lead's fallback, 2026-11-28): a pass's re-basing request names a
position not yet charged. -/
theorem bpass_rescaleE_fresh (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K))
    (sub0 : List (ExprK K₀)) (L : List (LedgerE K)) (epos : List ℕ) (L0 : Option (List (LedgerE K₀)))
    {upd : List (ℕ × ℕ)} {p' : ℕ} {b' : BSt K₀ K}
    (h : bpass cf rn sub sub0 L epos L0 = .rescaleE upd p' b') : (1, p') ∉ rn.charged := by
  unfold bpass at h
  exact bpass_go_rescaleE_fresh cf rn sub sub0 _ _
    ⟨rfl, rfl, fun j hj => by simp [StC.init] at hj⟩ upd p' b' h

/-- (stage 2b; known debt 27, the restart alternative) **A re-basing at an uncharged position
never refuses `"repeat"`** (within an epoch the positions strictly increase, TB-S8). -/
theorem loopStep_rescaleE {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {rn : BRun K} {tw : Bool} {upd : List (ℕ × ℕ)} {p : ℕ} {b : BSt K₀ K}
    (h : bpass cf rn sub sub0 [] [] (some []) = .rescaleE upd p b) (hf : (1, p) ∉ rn.charged) :
    ∃ x, loopStep cf sub sub0 rn tw = .inr x := by
  unfold loopStep
  dsimp only
  rw [h]
  simp only [hf, if_false]
  cases tw <;> simp [hf]

/-- A restart's outcome is a pass's result (never `outOfScope`) or the `"repeat"` refusal. -/
theorem loopStep_inl {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {rn rn' : BRun K} {tw tw' : Bool} {r : BR K₀ K}
    (h : loopStep cf sub sub0 rn tw = .inl (r, rn', tw')) :
    r.notOOS ∨ ∃ b, r = .fail (.outOfScope "repeat") b := by
  unfold loopStep at h
  dsimp only at h
  have hb := bpass_notOOS cf rn sub sub0 [] [] (some [])
  split at h
  all_goals first
    | (split_ifs at h <;> simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        obtain ⟨rfl, -, -⟩ := h <;> exact .inr ⟨_, rfl⟩)
    | (simp only [Sum.inl.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h
       exact .inl hb)

theorem reached_nodup {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {rn : BRun K}
    (hr : Reached cf sub sub0 rn) : rn.charged.Nodup := by
  induction hr with
  | init => exact List.nodup_nil
  | step _ hstep ih =>
    obtain ⟨new, -, he, hfresh, hnd, -⟩ := loopStep_inr hstep
    rcases he with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he, List.nodup_append]
      exact ⟨ih, hnd, fun a ha b hb hab => hfresh b hb (hab ▸ ha)⟩
    · rw [he, List.nodup_append]
      exact ⟨ih.filter _, hnd, fun a ha b hb hab => hfresh b hb (hab ▸ (List.mem_filter.mp ha).1)⟩

/-- The fuel is never exhausted while the measure has room. -/
theorem loopA_not_fuel {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} (M : ℕ)
    (hM : ∀ rn, Reached cf sub sub0 rn → rn.passes ≤ M) :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b : BSt K₀ K), Reached cf sub sub0 rn →
      M < f + rn.passes → ∀ b', (loopA cf sub sub0 f rn tw b).1 ≠ .fail (.outOfScope "fuel") b'
  | 0, rn, tw, b, hr, hlt, b' => by have := hM rn hr; omega
  | f + 1, rn, tw, b, hr, hlt, b' => by
    rw [loopA]
    cases hs : loopStep cf sub sub0 rn tw with
    | inl r =>
      obtain ⟨r0, rn1, tw1⟩ := r
      rcases loopStep_inl hs with h | ⟨bb, rfl⟩
      · intro heq; simp only at heq; rw [heq] at h; exact h
      · intro heq; simp only [BR.fail.injEq, RefuseC.outOfScope.injEq] at heq
        exact absurd heq.1 (by decide)
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      obtain ⟨-, -, -, -, -, hp⟩ := loopStep_inr hs
      exact loopA_not_fuel M hM f rn' tw' b2 (.step hr hs) (by omega) b'

/-- **TB-S12a (restated, the lead 2026-11-27, option 2; per epoch, known debt 27, the restart
alternative, signed off 2026-12-09). Each restart is charged to fresh pairs**, by construction: a
restart that would charge an already-charged pair is refused (`"repeat"`). A re-basing (kind `1`)
appends its pair; a tower rescale or a split (kinds `0`, `2`) starts a new epoch: it clears the
kind-`1` pairs and appends its own. The whole list stays duplicate-free. (The signed-off text also
assumed `sfIn e₀`; it is not needed.) -/
theorem loopStep_fresh (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (rn rn' : BRun (FQ (k + nEL e₀))) (tw tw' : Bool) (b : BSt (FQ k) (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn)
    (hstep : loopStep (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
      rn tw = .inr (rn', tw', b)) :
    ∃ new, new ≠ [] ∧
      ((rn'.charged = rn.charged ++ new ∧ ∀ kp ∈ new, kp.1 = 1) ∨
        (rn'.charged = rn.charged.filter (·.1 ≠ 1) ++ new ∧ ∀ kp ∈ new, kp.1 ≠ 1)) ∧
      rn'.charged.Nodup :=
  have := reached_nodup (Reached.step hr hstep)
  let ⟨new, hne, he, _, _, _⟩ := loopStep_inr hstep
  ⟨new, hne, he, this⟩

/-- **The passes, per epoch** (known debt 27, the restart alternative): on reached choices, each
epoch's passes are bounded by its kind-`1` pairs, so the passes are at most
`1 + #(kinds 0, 2)·(nE + 1) + #(kind 1)` (the first pass counts as one). -/
theorem reached_passes {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} (B : ℕ)
    (hB : ∀ rn, Reached cf sub sub0 rn → (rn.charged.filter (·.1 = 1)).length ≤ B)
    {rn : BRun K} (hr : Reached cf sub sub0 rn) :
    rn.passes ≤ 1 + (rn.charged.filter (·.1 ≠ 1)).length * (B + 1) + (rn.charged.filter (·.1 = 1)).length := by
  induction hr with
  | init => show 1 ≤ 1 + _ * _ + _; omega
  | @step rn rn' tw tw' b hr0 hstep ih =>
    obtain ⟨new, hne, he, -, -, hp⟩ := loopStep_inr hstep
    have hB0 := hB rn hr0
    rcases he with ⟨he, h1⟩ | ⟨he, h1⟩
    · have e1 : new.filter (·.1 ≠ 1) = [] := List.filter_eq_nil_iff.mpr (fun kp hkp => by simp [h1 kp hkp])
      have e2 : new.filter (·.1 = 1) = new := List.filter_eq_self.mpr (fun kp hkp => by simp [h1 kp hkp])
      have hl := List.length_pos_iff.mpr hne
      rw [he, List.filter_append, List.filter_append, e1, e2, List.length_append, List.length_append, hp]
      simp only [List.length_nil, add_zero]
      omega
    · have e1 : new.filter (·.1 ≠ 1) = new := List.filter_eq_self.mpr (fun kp hkp => by simp [h1 kp hkp])
      have e2 : new.filter (·.1 = 1) = [] := List.filter_eq_nil_iff.mpr (fun kp hkp => by simp [h1 kp hkp])
      have e3 : (rn.charged.filter (·.1 ≠ 1)).filter (·.1 ≠ 1) = rn.charged.filter (·.1 ≠ 1) :=
        List.filter_eq_self.mpr (fun kp hkp => (List.mem_filter.mp hkp).2)
      have e4 : (rn.charged.filter (·.1 ≠ 1)).filter (·.1 = 1) = [] :=
        List.filter_eq_nil_iff.mpr (fun kp hkp => by
          have := (List.mem_filter.mp hkp).2; simp only [ne_eq, decide_eq_true_eq] at this; simp [this])
      have hl := List.length_pos_iff.mpr hne
      rw [he, List.filter_append, List.filter_append, e1, e2, e3, e4, List.length_append, hp]
      simp only [List.length_nil, List.append_nil]
      nlinarith

/-- **(ADR 0063 step 2)** The passes bound behind TB-S12, on every reached choice of every input. -/
theorem reached_passes_le (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (rn : BRun (FQ (k + nEL e₀)))
    (hr : Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn) :
    rn.passes ≤ 1 + 2 * nEL e₀ * (nE e₀ + 1) + nE e₀ := by
  have hB : ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms rn → (rn.charged.filter (·.1 = 1)).length ≤ nE e₀ :=
    fun rn hr => charged1_le e₀ rn.charged (reached_charged_kinds rep k e₀ rn hr) (reached_nodup hr)
  have h1 := reached_passes (nE e₀) hB hr
  have h2 := charged_le e₀ rn (reached_charged_kinds rep k e₀ rn hr) (reached_nodup hr)
  have h3 := hB rn hr
  have h4 : (rn.charged.filter (·.1 ≠ 1)).length ≤ rn.charged.length := List.length_filter_le _ _
  have h5 : (rn.charged.filter (·.1 ≠ 1)).length * (nE e₀ + 1) ≤ 2 * nEL e₀ * (nE e₀ + 1) :=
    Nat.mul_le_mul_right _ (h4.trans h2)
  omega

theorem passes_bound_lt (e₀ : ExprK K₀) :
    1 + 2 * nEL e₀ * (nE e₀ + 1) + nE e₀ < (fuelOf e₀ + 1) + 0 := by
  simp only [fuelOf]; ring_nf; omega

/-- **TB-S12 (restated, the lead 2026-11-27, option 2; known debt 27, the restart alternative). The
fuel suffices on every input in class** (ADR 0063 S2-S3, amended by S4-S2b: `sfIn` or `NoWitRun`;
the proof does not use the class): under the `"repeat"` refusal at most `2·nEL e₀` pairs of
kinds `0`/`2` are charged (TB-S12a with TB-S12b and TB-S12c), so at most `2·nEL e₀ + 1` epochs, and
within an epoch at most `nE e₀` re-basings (kind `1`, at distinct exp positions); so
`fuelOf e₀ = (2·nEL e₀ + 1)·(nE e₀ + 1)` passes never run out. (The signed-off text assumed the class;
with the refusal it holds without it. Completeness, TB-S8, must show the refusal never happens on
in-class inputs.) -/
theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel") := by
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  have hB : ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms rn → (rn.charged.filter (·.1 = 1)).length ≤ nE e₀ :=
    fun rn hr => charged1_le e₀ rn.charged (reached_charged_kinds rep k e₀ rn hr) (reached_nodup hr)
  have hM : ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms rn → rn.passes ≤ 1 + 2 * nEL e₀ * (nE e₀ + 1) + nE e₀ := by
    intro rn hr
    have h1 := reached_passes (nE e₀) hB hr
    have h2 := charged_le e₀ rn (reached_charged_kinds rep k e₀ rn hr) (reached_nodup hr)
    have h3 := hB rn hr
    have h4 : (rn.charged.filter (·.1 ≠ 1)).length ≤ rn.charged.length := List.length_filter_le _ _
    have h5 : (rn.charged.filter (·.1 ≠ 1)).length * (nE e₀ + 1) ≤ 2 * nEL e₀ * (nE e₀ + 1) :=
      Nat.mul_le_mul_right _ (h4.trans h2)
    omega
  have hL := loopA_not_fuel (1 + 2 * nEL e₀ * (nE e₀ + 1) + nE e₀) hM (fuelOf e₀) {} false BSt.init .init
    (by simp only [fuelOf]; show _ < _ + 1; ring_nf; omega)
  unfold buildFQ buildC buildCT
  dsimp only
  split
  · rename_i w b _ _ hla
    intro heq
    simp only [Except.error.injEq] at heq
    split_ifs at heq
    all_goals first | (simp at heq; done) | (subst heq; exact hL b (by rw [hla]))
  all_goals
    intro heq
    repeat' (split at heq)
    all_goals first | exact pickC_ne_oos _ _ _ _ _ _ heq | simp at heq

end S12

end Risch.TB
