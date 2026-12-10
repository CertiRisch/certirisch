import Risch.S2b.FreeF
import Risch.S2b.RelFQS
import Risch.TB.CrossPassRestart

/-!
# ADR 0051 known debt 27, steps 3–4: the strictly increasing claim on the widened scope

Within an epoch the re-basing restarts are charged at strictly increasing exp positions, so on
S2b's scope (no witness generator, no fallback-(a) entry) neither guard of option (a′) fires: every
pass is its uncharged pass (`go_charged_eq`). The next pass runs, before the previous restart
position, as the re-based image of the previous pass (`bpass_mapRebase_upTo`, here along the path:
`go_mapRebase_path`), and does not re-base again at that position (`bstep_restart_noRE`).

This file: the path form of the cross-pass lemma, and the facts the step lemma `bstep_mapRebase`
needs along a pass (`epos`, the mirror ledger, `RebaseOK` of prefixes, the divisor relation).
-/

namespace Risch.S2b

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0

section Epos

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem logConstAnn_isNew {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K}
    {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    (isNew = false ∧ L' = b.L) ∨
      (isNew = true ∧ ∃ c bb ab, L' = b.L ++ [LedgerE.logK b.L.length c bb ab]) := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl⟩)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
       exact .inr ⟨rfl, _, _, _, rfl⟩)
    | (cases h; done)

theorem logRw_epos {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b') :
    (b'.L = b.L ∧ b'.epos = b.epos) ∨ (∃ e, b'.L = b.L ++ [e] ∧ b'.epos = b.epos ++ [p]) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    have hL := (apply_fields h).2.2
    have hE := apply_epos h
    rcases logConstAnn_isNew ‹logConstAnn _ _ _ _ _ = Except.ok _› with ⟨hn, hs⟩ | ⟨hn, c', bb', ab', hs⟩
    · left; exact ⟨by rw [hL, hs], by rw [hE]; try simp_all⟩
    · right; exact ⟨_, by rw [hL, hs], by rw [hE]; try simp_all⟩

/-- **A step adds at most one ledger entry, with its creating position.** -/
theorem bstep_go_epos' {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = [])
    {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    (b'.L = b.L ∧ b'.epos = b.epos) ∨ (∃ e, b'.L = b.L ++ [e] ∧ b'.epos = b.epos ++ [p]) := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact logRw_epos h
    | (simp [hsp] at *; done)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (left; exact ⟨(apply_fields h).2.2, apply_epos h⟩)
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       left; exact ⟨(apply_fields hap).2.2, apply_epos hap⟩)
    | (right; exact ⟨_, (apply_fields h).2.2, apply_epos h⟩)
    | skip
  all_goals
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    injection h with h
    subst h
    have e1 := apply_epos hap
    have e2 := (apply_fields hap).2.2
    exact .inl ⟨e2, e1⟩

theorem bstep_go_epos {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} (h : bstep cf rn sub sub0 b p = .go b') :
    b.L <+: b'.L ∧ b.epos <+: b'.epos := by
  rcases bstep_go_epos' hsp h with ⟨hL, hE⟩ | ⟨e, hL, hE⟩
  · rw [hL, hE]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  · rw [hL, hE]; exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩

/-- **The mirror ledger's shape**: its length is the ledger's, and its log entries are the
ledger's. -/
def MirI (b : BSt K₀ K) : Prop :=
  ∀ m ∈ b.m0, m.2.2.length = b.L.length ∧ ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true

theorem apply_m0 {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
    ∀ m ∈ b'.m0, ∃ x ∈ a0, m.2.2 = x.2 := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error e => rw [hv] at h; cases h
  | ok s' =>
    rw [hv] at h
    simp only [BR.go.injEq] at h
    subst h
    intro m hm
    simp only [Option.mem_def] at hm
    cases hb : b.m0 with
    | none => simp [hb] at hm
    | some bm =>
      cases ha : a0 with
      | none => simp [hb, ha] at hm
      | some x =>
        refine ⟨x, rfl, ?_⟩
        simp only [hb, ha] at hm
        change (match visitC (List.replicate cf.J 0) x.2 sub0 bm.1 p x.1 with
          | Except.ok s0' => some (s0', bm.2.1 ++ [(p, x.1)], x.2)
          | Except.error _ => none) = some m at hm
        split at hm
        · cases hm; rfl
        · cases hm

theorem MirI.same {b b' : BSt K₀ K} (h : MirI b) (hL : b'.L = b.L)
    (hm : ∀ m ∈ b'.m0, ∃ L0 ∈ b.m0.map (·.2.2), m.2.2 = L0) : MirI b' := by
  intro m hmm
  obtain ⟨L0, hL0, he⟩ := hm m hmm
  obtain ⟨m', hm', rfl⟩ := Option.mem_map.1 hL0
  rw [he, hL]; exact h m' hm'

theorem MirI.snoc {b b' : BSt K₀ K} (h : MirI b) {e : LedgerE K} (hL : b'.L = b.L ++ [e])
    (hm : ∀ m ∈ b'.m0, ∃ L0 ∈ b.m0.map (·.2.2), ∃ e0 : LedgerE K₀,
      m.2.2 = L0 ++ [e0] ∧ (isLogAt [e0] 0 = true → isLogAt [e] 0 = true)) : MirI b' := by
  intro m hmm
  obtain ⟨L0, hL0, e0, he, hlog⟩ := hm m hmm
  obtain ⟨m', hm', rfl⟩ := Option.mem_map.1 hL0
  obtain ⟨hlen, hl⟩ := h m' hm'
  rw [he, hL]
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  unfold isLogAt at hi ⊢
  by_cases hlt : i < m'.2.2.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.getElem?_append_left (by omega)]
    exact hl i (by unfold isLogAt; exact hi)
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_append_right (by omega), show i - b.L.length = i - m'.2.2.length by omega]
    by_cases h0 : i - m'.2.2.length = 0
    · rw [h0] at hi ⊢; exact hlog hi
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi

theorem logRw_MirI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hM : MirI b) (h : bstep.logRw cf sub sub0 b p c = .go b') : MirI b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    have hL := (apply_fields h).2.2
    have hm := apply_m0 h
  all_goals
    rcases logConstAnn_isNew ‹logConstAnn _ _ _ _ _ = Except.ok _› with ⟨hn, hs⟩ | ⟨hn, c', bb', ab', hs⟩
    all_goals
      intro m hmm
      obtain ⟨x, hx, he⟩ := hm m hmm
      rw [hL, hs, he]
      cases hb : b.m0 with
      | none => simp [hb] at hx
      | some bm =>
        obtain ⟨hlen, hlg⟩ := hM bm (by rw [hb]; rfl)
        simp only [hb, Option.map_some, Option.mem_def] at hx
        first
          | (cases hx; exact ⟨hlen, hlg⟩)
          | (simp_all; done)
          | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
             obtain ⟨L0, hL0, v0, -, m0, hm0, hx⟩ := hx
             cases hL0; cases hm0
             split_ifs at hx
             simp only [Option.bind_eq_some_iff] at hx
             obtain ⟨κ0, -, hx⟩ := hx
             cases hx
             refine ⟨by simp [hlen], fun i hi => ?_⟩
             unfold isLogAt at hi ⊢
             by_cases hlt : i < bm.2.2.length
             · rw [List.getElem?_append_left hlt] at hi
               rw [List.getElem?_append_left (by omega)]
               exact hlg i (by unfold isLogAt; exact hi)
             · rw [List.getElem?_append_right (by omega)]
               by_cases h0 : i - b.L.length = 0
               · rw [h0]; rfl
               · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega)] at hi
                 cases hi)

theorem bstep_go_MirI {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hM : MirI b)
    (h : bstep cf rn sub sub0 b p = .go b') : MirI b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact logRw_MirI hM h
    | (simp [hsp] at *; done)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (refine hM.same (apply_fields h).2.2 fun m hmm => ?_
       obtain ⟨x, hx, he⟩ := apply_m0 h m hmm
       obtain ⟨L0, hL0, rfl⟩ := Option.mem_map.1 hx
       exact ⟨L0, hL0, he⟩)
    | (have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       injection h with h
       subst h
       have hm := apply_m0 hap
       have hL := (apply_fields hap).2.2
       refine MirI.same (b' := _) hM hL fun m hmm => ?_
       obtain ⟨x, hx, he⟩ := hm m hmm
       obtain ⟨L0, hL0, rfl⟩ := Option.mem_map.1 hx
       exact ⟨L0, hL0, he⟩)
    | skip
  all_goals
    have hm := apply_m0 h
    have hL := (apply_fields h).2.2
    refine MirI.snoc hM hL fun m hmm => ?_
    obtain ⟨x, hx, he⟩ := hm m hmm
    cases hb : b.m0 with
    | none => simp [hb] at hx
    | some bm =>
      simp only [hb, Option.map_some, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨L0, hL0, v0, -, m0, hm0, hx⟩ := hx
      cases hL0; cases hm0
      split_ifs at hx
      simp only [Option.bind_eq_some_iff] at hx
      obtain ⟨q0, -, hx⟩ := hx
      cases hx
      exact ⟨bm.2.2, rfl, _, he, by simp [isLogAt]⟩

end Epos


section Path

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

theorem go_append {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (qs1 qs2 : List ℕ) (b : BSt K₀ K),
      bpass.go cf rn sub sub0 (qs1 ++ qs2) b = match bpass.go cf rn sub sub0 qs1 b with
        | .go bb => bpass.go cf rn sub sub0 qs2 bb
        | r => r
  | [], qs2, b => by simp [bpass.go]
  | p :: qs1, qs2, b => by
    simp only [List.cons_append, bpass.go]
    cases bstep cf rn sub sub0 b p with
    | go b1 => exact go_append qs1 qs2 b1
    | _ => rfl

/-- **The pass, lifted, along its path**: the step lemma is needed only at the states the pass
reaches. -/
theorem go_mapRebase_path {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} :
    ∀ (ps : List ℕ) (b : BSt K₀ K) {b' : BSt K₀ K},
    (∀ qs1 p qs2 bb bb1, ps = qs1 ++ p :: qs2 → bpass.go cf rn sub sub0 qs1 b = .go bb →
      bstep cf rn sub sub0 bb p = .go bb1 →
      bstep cf rn' sub sub0 (bb.mapRebase cf fd) p = .go (bb1.mapRebase cf fd)) →
    bpass.go cf rn sub sub0 ps b = .go b' →
    bpass.go cf rn' sub sub0 ps (b.mapRebase cf fd) = .go (b'.mapRebase cf fd)
  | [], b, b', _, h => by simp only [bpass.go] at h ⊢; cases h; rfl
  | p :: ps, b, b', hpres, h => by
    simp only [bpass.go] at h ⊢
    cases hs : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hs] at h
      rw [hpres [] p ps b b1 rfl rfl hs]
      refine go_mapRebase_path ps b1 (fun qs1 q qs2 bb bb1 hps hgo hst => ?_) h
      exact hpres (p :: qs1) q qs2 bb bb1 (by rw [hps]; rfl) (by simp only [bpass.go, hs]; exact hgo) hst
    | _ => rw [hs] at h; cases h

/-- A pass's states grow its ledger. -/
theorem go_prefix {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = []) {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} :
    ∀ (ps : List ℕ) (b : BSt K₀ K) {b' : BSt K₀ K}, bpass.go cf rn sub sub0 ps b = .go b' →
      b.L <+: b'.L ∧ b.epos <+: b'.epos
  | [], b, b', h => by simp only [bpass.go] at h; cases h; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | p :: ps, b, b', h => by
    simp only [bpass.go] at h
    cases hs : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := go_prefix hsp ps b1 h
      obtain ⟨hL, hE⟩ := bstep_go_epos hsp hs
      exact ⟨hL.trans h1, hE.trans h2⟩
    | _ => rw [hs] at h; cases h

end Path

end Risch.S2b
