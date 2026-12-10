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


section Merge

theorem lookD_upd (l : List (ℕ × ℕ)) (k v e d : ℕ) :
    lookD (l.filter (·.1 ≠ k) ++ [(k, v)]) e d = if e = k then v else lookD l e d := by
  unfold lookD
  rw [List.find?_append]
  split_ifs with he
  · subst he
    have : (l.filter (·.1 ≠ e)).find? (·.1 = e) = none := by
      rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2
    rw [this]; simp
  · have : (l.filter (·.1 ≠ k)).find? (·.1 = e) = l.find? (·.1 = e) := by
      rw [List.find?_filter]
      congr 1; funext x
      by_cases hx : x.1 = e
      · simp [hx, he]
      · simp [hx]
    rw [this]
    cases h : l.find? (·.1 = e) <;> simp [he, Ne.symm he]

/-- **`mergeE` multiplies each divisor by the updates at its key.** -/
theorem lookD_mergeE (e : ℕ) : ∀ (upd old : List (ℕ × ℕ)),
    lookD (mergeE old upd) e 1 = lookD old e 1 * ((upd.filter (·.1 = e)).map (·.2)).prod
  | [], old => by simp [mergeE]
  | pd :: upd, old => by
    have hstep : mergeE old (pd :: upd) =
        mergeE ((old.filter (·.1 ≠ pd.1)) ++ [(pd.1, lookD old pd.1 1 * pd.2)]) upd := rfl
    rw [hstep, lookD_mergeE e upd, lookD_upd]
    by_cases he : e = pd.1
    · subst he; simp [List.filter_cons, mul_assoc]
    · have : ¬ pd.1 = e := Ne.symm he
      simp [List.filter_cons, he, this]

end Merge

section Rebase

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **A lawful re-basing of any ledger** whose entries are at their own index and whose re-based
keys are symbols and not log entries. -/
theorem rebaseOK_gen {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)} {L : List (LedgerE K)}
    (hnd : (fd.map (·.1)).Nodup) (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    (hlog : ∀ jd ∈ fd, isLogAt L jd.1 = false)
    (hidx : ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i) :
    RebaseOK (rebaseMap cf fd) cf.σ fd L := by
  intro i e he
  refine ⟨lookD_pos fd (fun jd h' => (hfd jd h').2) i, ?_, ?_⟩
  · rw [hidx i e he]
    by_cases hi : i < cf.σ.length
    · exact rebaseMap_sym cf h fd hnd hfd i hi
    · have h1 : lookD fd i 1 = 1 := by
        apply lookD_not_mem
        intro hm
        obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hm
        exact hi (hfd jd hjd).1
      rw [h1, pow_one, List.getD_eq_default _ _ (by omega), ← rebaseRH_coe cf h fd, map_zero]
  · intro i' c bb ab hab
    subst hab
    apply lookD_not_mem
    intro hm
    obtain ⟨jd, hjd, rfl⟩ := List.mem_map.mp hm
    have := hlog jd hjd
    simp [isLogAt, he] at this

/-- Unique coordinates from independence. -/
theorem qindep_of_listInd {as : List K} (h : ListInd as) :
    QIndep (fun j : Fin as.length => LvlK.cst 0 (as.get j)) := by
  intro r r' hr
  rw [combQK_cst, combQK_cst] at hr
  exact h.coeff_eq r r' (RingHom.injective (LvlK.cst (K := K) 0) hr)

/-- The exp entries' symbols, by index. -/
theorem exOf_mem {σ : List K} {L : List (LedgerE K)}
    (hidx : ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i) :
    ∀ e ∈ exOf σ L, e.1 < L.length ∧ e.2 = σ.getD e.1 0 := by
  intro e he
  unfold exOf at he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨x, i⟩, hx, hxe⟩ := he
  rw [List.mem_zipIdx_iff_getElem?] at hx
  simp only at hx
  cases x with
  | logK => cases hxe
  | expK j a =>
    simp only [Option.some.injEq] at hxe
    subst hxe
    have hj := hidx i _ hx
    simp only [LedgerE.idx] at hj
    exact ⟨(List.getElem?_eq_some_iff.mp hx).1, by rw [hj]⟩

/-- The factors of a key: with distinct keys, the product over the key's entries is its value. -/
theorem prod_filter_key : ∀ (fd : List (ℕ × ℕ)), (fd.map (·.1)).Nodup → ∀ i,
    ((fd.filter (·.1 = i)).map (·.2)).prod = lookD fd i 1
  | [], _, i => by simp [lookD]
  | (j, d) :: fd, hnd, i => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [lookD_cons]
    by_cases hj : j = i
    · subst hj
      have hnil : fd.filter (·.1 = j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxj
        exact hnd.1 (List.mem_map.2 ⟨x, hx, by simpa using hxj⟩)
      simp [List.filter_cons, hnil]
    · simp [List.filter_cons, hj, prod_filter_key fd hnd.2 i]

/-- **The divisor relation at a new exp entry**: the merged divisor at its creating position is
the old one times the entry's re-basing factor (`epos` without repeats). -/
theorem lookD_merge_new {fd : List (ℕ × ℕ)} (hnd : (fd.map (·.1)).Nodup) {epos : List ℕ}
    (hep : epos.Nodup) (hk : ∀ jd ∈ fd, jd.1 < epos.length) (ediv : List (ℕ × ℕ)) {i p : ℕ}
    (hi : epos[i]? = some p) :
    lookD (mergeE ediv (fd.map fun jd => (epos.getD jd.1 0, jd.2))) p 1 =
      lookD ediv p 1 * lookD fd i 1 := by
  rw [lookD_mergeE, ← prod_filter_key fd hnd i]
  congr 2
  rw [List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro jd hjd
  have hlt := hk jd hjd
  have hil : i < epos.length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [Function.comp, decide_eq_decide]
  rw [List.getD_eq_getElem _ _ hlt]
  constructor
  · intro he
    have := (List.getElem?_eq_some_iff.mp hi).2
    exact (List.Nodup.getElem_inj_iff hep).1 (he.trans this.symm)
  · rintro rfl
    exact (List.getElem?_eq_some_iff.mp hi).2

end Rebase


section Scope

/-- **On the widened scope every exp argument is `noLX`** (no log, no `x`-dependent exp or log):
`sfIn` and no log in an exp's argument. -/
theorem exp_args_noLX {k : ℕ} {e₀ : ExprK (FQ k)} (hsf : sfIn e₀ = true)
    (hnl : expArgHasLog e₀ = false) : ∀ b, ExprK.exp b ∈ e₀.subterms → noLX b = true := by
  intro b hb
  have hlog : hasLogS b = false := by
    by_contra hl
    obtain ⟨t, ht, c, rfl⟩ := exists_log_of_hasLogS b (by simpa using hl)
    have : expArgHasLog e₀ = true := by
      unfold expArgHasLog
      rw [List.any_eq_true]
      exact ⟨_, hb, by simp only; rw [List.any_eq_true]; exact ⟨_, ht, rfl⟩⟩
    rw [hnl] at this; cases this
  simp only [noLX, hlog, Bool.not_false, Bool.and_true]
  by_cases hx : xFreeE (ExprK.exp b) = true
  · exact noXEL_of_xFree b (by simpa [xFreeE] using hx)
  · simp only [Bool.not_eq_true] at hx
    exact noXEL_of_shape b ((shape_exp hx).2 (sfIn_sub hsf _ hb)) hlog

theorem noXEL_mapC' {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
    [DecidableEq K] [CharZero K] [ConstSpan K] (φ : K₀ → K) : ∀ e : ExprK K₀, noXEL (e.mapC φ) = noXEL e
  | .x | .cst _ => rfl
  | .add a b | .mul a b => by simp [ExprK.mapC, noXEL, noXEL_mapC' φ a, noXEL_mapC' φ b]
  | .neg a | .inv a | .zpow a _ => by simp [ExprK.mapC, noXEL, noXEL_mapC' φ a]
  | .exp a | .log a => by simp only [ExprK.mapC, noXEL]; exact xFreeE_mapC φ _

theorem exp_args_noLX_mapC {k J : ℕ} {ι : FQ k → FQ (k + J)} (hι : Function.Injective ι)
    {e₀ : ExprK (FQ k)} (h : ∀ b, ExprK.exp b ∈ e₀.subterms → noLX b = true) :
    ∀ b, ExprK.exp b ∈ (e₀.mapC ι).subterms → noLX b = true := by
  intro b hb
  rw [subterms_mapC hι] at hb
  obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
  cases y <;> simp [ExprK.mapC] at hyb
  rename_i b₀
  subst hyb
  have := h b₀ hy
  simp only [noLX, Bool.and_eq_true, Bool.not_eq_true'] at this ⊢
  rw [noXEL_mapC', hasLogS_mapC]; exact this

end Scope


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


section PassFQ

open Risch.TB.R3 Risch.TB.L5 Risch.TB.Sat Risch.TB.AI Risch.Analytic CompPoly
open scoped Differential

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

/-- **`epos` invariant:** one creating position per entry, strictly increasing, all visited. -/
def EP (b : BSt (FQ k) KJ) : Prop :=
  b.epos.length = b.L.length ∧ b.epos.Pairwise (· < ·) ∧ ∀ e ∈ b.epos, e < b.s.val.length

theorem bstep_go_EP {cf : BCfg (FQ k) KJ} {rn : BRun KJ} (hsp : rn.splitAt = [])
    {sub : List (ExprK KJ)} {sub0 : List (ExprK (FQ k))} {b b' : BSt (FQ k) KJ} {a : ℕ}
    (hpos : b.s.val.map Prod.fst = List.range a) (hE : EP b)
    (h : bstep cf rn sub sub0 b a = .go b') : EP b' := by
  obtain ⟨hl, hp, hb⟩ := hE
  have hf := bstep_go_fst h
  have hla : b.s.val.length = a := by simpa using congrArg List.length hpos
  have hla' : b'.s.val.length = a + 1 := by
    have := congrArg List.length hf; simp at this; omega
  rcases bstep_go_epos' hsp h with ⟨hL, hE⟩ | ⟨e, hL, hE⟩
  · unfold EP; rw [hL, hE, hla']
    exact ⟨hl, hp, fun x hx => by have := hb x hx; omega⟩
  · unfold EP; rw [hL, hE, hla']
    refine ⟨by simp [hl], ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hp, List.pairwise_singleton _ _, fun x hx y hy => by
        simp at hy; subst hy; have := hb x hx; omega⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := hb x hx; omega
      · simp at hx; omega

theorem go_fst {cf : BCfg (FQ k) KJ} {rn : BRun KJ} {sub : List (ExprK KJ)}
    {sub0 : List (ExprK (FQ k))} : ∀ (ps : List ℕ) (b : BSt (FQ k) KJ) {b' : BSt (FQ k) KJ},
    bpass.go cf rn sub sub0 ps b = .go b' → b'.s.val.map Prod.fst = b.s.val.map Prod.fst ++ ps
  | [], b, b', h => by simp only [bpass.go] at h; cases h; simp
  | p :: ps, b, b', h => by
    simp only [bpass.go] at h
    cases hs : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hs] at h
      rw [go_fst ps b1 h, bstep_go_fst hs]; simp
    | _ => rw [hs] at h; cases h

/-- The invariants along a pass that do not depend on the final ledger. -/
def PassI (sub : List (ExprK KJ)) (b : BSt (FQ k) KJ) : Prop :=
  L0Inv sub b.s ∧ LedJ J b.L ∧ LogFr b ∧ W0.hasW b = false ∧ (∀ y ∈ b.s.sh, y = 0) ∧
    GInv sub b ∧ MirI b ∧ EP b

/-- The invariants along a pass relative to a final ledger `Lf`. -/
def PassF (Lf : List (LedgerE KJ)) (sub : List (ExprK KJ)) (b : BSt (FQ k) KJ) : Prop :=
  IInvX (φ := (FA k J Lf).subtype) sub b.s ∧ LedIF Lf b.L ∧ ListInd (b.L.map (·.a (symsFQ k J)))

/-- The pass's start state. -/
abbrev initB : BSt (FQ k) KJ := ⟨StC.init, [], [], [], [], [], [], some (StC.init, [], []), []⟩

/-- **Along an uncharged restart pass on the widened scope, every state reached keeps the pass
invariants**, and those relative to any final ledger its ledger is a prefix of. -/
theorem pass_facts (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {rn : BRun KJ} (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    (hshift : rn.shift = []) (hc0 : rn.charged = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0) :
    ∀ (a : ℕ) (bb : BSt (FQ k) KJ),
      bpass.go (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms (List.range a)
        initB = .go bb →
      IsRegularTowerK bb.s.T ∧ bb.s.val.map Prod.fst = List.range a ∧
        PassI (e₀.mapC (liftHom k J)).subterms bb ∧
        ∀ Lf, bb.L <+: Lf → PassF Lf (e₀.mapC (liftHom k J)).subterms bb := by
  intro a bb hgo
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hsf' : ∀ y ∈ (e₀.mapC (liftHom k J)).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  have hnl' := noLogArg_of (J := J) hι hnl
  have hexpX := exp_args_noLX_mapC (J := J) hι (exp_args_noLX hsfin hnl)
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC (liftHom k J)).subterms) => cst_mem_mapC hι hc
  have hok := logRelOK_FQ rep hrep k J
  have hκ' : ∀ c, (((algebraMap ℂ (M (r : ℂ))).comp κ) c)′ = 0 := fun c => const_deriv _ _
  set sub := (e₀.mapC (liftHom k J)).subterms with hsubdef
  let Q : BSt (FQ k) KJ → Prop := fun b => PassI sub b ∧ ∀ Lf, b.L <+: Lf → PassF Lf sub b
  have hstep : ∀ (a : ℕ) (b b' : BSt (FQ k) KJ),
      PInv (liftHom k J) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn a b → Q b →
      bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b' → Q b' := by
    intro a b b' hP hQ hs
    obtain ⟨-, hS, hB, hT, -, -, hpos⟩ := hP
    obtain ⟨⟨hL0, hJ, hlf, hw, hsh, hg, hM, hE⟩, hF⟩ := hQ
    refine ⟨⟨bstep_go_L0 hlc rfl hsf' hnl' hcst hS hB hL0 hs, bstep_go_LedJ hsp hJ hs,
      bstep_go_logfr hok hsp hw hlf hs, bstep_go_noW hsp hw hs, Risch.TB.bstep_go_sinv hshift hsh hs,
      bstep_go_ginv hg hs, bstep_go_MirI hsp hM hs, bstep_go_EP hsp hpos hE hs⟩, fun Lf hpre => ?_⟩
    have hpre0 : b.L <+: Lf := (bstep_go_epos hsp hs).1.trans hpre
    obtain ⟨hI, hD, hAI⟩ := hF Lf hpre0
    exact ⟨bstep_go_IInvF rep rfl hexpX hlc hsp hT hS hL0 hD hJ hpre hI hs,
      bstep_go_LedIF rep rfl hexpX hsp hT hL0 hD hI hs,
      bstep_go_LIndF rep rfl hexpX hc0 hsp hed hT hL0 hD hJ hw hpre hI hAI hs⟩
  have hP0 := pinv_start' (φ := liftHom k J) (S := cS r) (e₀ := e₀) hκ' κ rn [] []
    (some (StC.init, [], []))
  have hQ0 : Q initB := by
    refine ⟨⟨⟨by simp [StC.init, ExpArgsL0], fun pv hpv => (by cases hpv)⟩,
      ⟨Nat.zero_le _, fun i e he => by simp at he⟩,
      ⟨fun i hi => by simp [logBs] at hi, fun x hx => by simp [logBs] at hx⟩, rfl,
      fun y hy => by simp [StC.init] at hy, ⟨by simp [StC.init], by simp [StC.init],
        fun j hj => by simp [StC.init] at hj⟩,
      fun m hm => by simp at hm; subst hm; simp [isLogAt],
      ⟨rfl, List.Pairwise.nil, fun e he => by cases he⟩⟩, fun Lf _ => ?_⟩
    refine ⟨⟨by simp [StC.init, ExpArgsI], fun pv hpv => (by cases hpv), ⟨rfl, fun j => j.elim0⟩⟩,
      fun e he => (by cases he), ListInd.nil⟩
  have hW := walk_inv hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hcst
    (cf := cfFQ rep k J) hscale hlc Q hstep a 0 initB hP0 hQ0
  obtain ⟨m, hPm, -⟩ := walk_all hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hcst
    (cf := cfFQ rep k J) hscale hlc a 0 initB hP0
  have hlast : W0.lastGo (cfFQ rep k J) rn sub e₀.subterms (List.range' 0 a) initB = bb := by
    rw [← List.range_eq_range'] at *
    rcases W0.bpass_go_last rn sub e₀.subterms (List.range a) initB with h1 | ⟨p, h1, h2⟩
    · rw [hgo] at h1; cases h1; rfl
    · rw [hgo] at h1; exact absurd h1.symm (h2 _)
  rw [hlast] at hW hPm
  have hfst := go_fst (List.range a) initB hgo
  simp [StC.init] at hfst
  exact ⟨hPm.2.2.2.1, hfst, hW.1, hW.2⟩

theorem inpassFd_keys_nodup {m : ℕ} (rr : Fin m → ℚ) : ((inpassFd rr).map (·.1)).Nodup := by
  unfold inpassFd
  rw [List.map_map]
  exact (List.nodup_finRange _).filter _ |>.map Fin.val_injective

theorem range_prefix {n : ℕ} {A B : List ℕ} (h : List.range n = A ++ B) : A = List.range A.length := by
  have hlen : A.length ≤ n := by have := congrArg List.length h; simp at this; omega
  calc A = (List.range n).take A.length := by rw [h]; simp
    _ = List.range (min A.length n) := List.take_range
    _ = List.range A.length := by rw [Nat.min_eq_left hlen]

theorem idx_snoc {L : List (LedgerE KJ)} (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i)
    {e : LedgerE KJ} (he : e.idx = L.length) :
    ∀ (i : ℕ) (e' : LedgerE KJ), (L ++ [e])[i]? = some e' → e'.idx = i := by
  intro i e' h
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at h; exact hidx i e' h
  · rw [List.getElem?_append_right (by omega)] at h
    by_cases h0 : i - L.length = 0
    · rw [h0] at h; simp at h; subst h; rw [he]; omega
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- **The step lemma's hypotheses along the pass, up to its re-basing stop.** -/
theorem path_step (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {rn rn' : BRun KJ} (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    (hshift : rn.shift = []) (hc0 : rn.charged = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0)
    (hsc' : rn'.scale = rn.scale) (hlc' : rn'.lc = rn.lc) (hsp' : rn'.splitAt = rn.splitAt)
    (hshift' : rn'.shift = []) (hc0' : rn'.charged = [])
    {qs rest : List ℕ} {p : ℕ} {bp : BSt (FQ k) KJ}
    (hcut : List.range (e₀.mapC (liftHom k J)).subterms.length = qs ++ p :: rest)
    (hgo : bpass.go (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms qs initB = .go bp)
    {fd : List (ℕ × ℕ)} (hnd : (fd.map (·.1)).Nodup)
    (hfd : ∀ jd ∈ fd, jd.1 < bp.L.length ∧ 0 < jd.2 ∧ isLogAt bp.L jd.1 = false)
    (hediv : rn'.ediv = mergeE rn.ediv (fd.map fun jd => (bp.epos.getD jd.1 0, jd.2))) :
    ∀ qs1 q qs2 bb bb1, qs = qs1 ++ q :: qs2 →
      bpass.go (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms qs1 initB = .go bb →
      bstep (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms bb q = .go bb1 →
      bstep (cfFQ rep k J) rn' (e₀.mapC (liftHom k J)).subterms e₀.subterms
        (bb.mapRebase (cfFQ rep k J) fd) q = .go (bb1.mapRebase (cfFQ rep k J) fd) := by
  intro qs1 q qs2 bb bb1 hqs hgo1 hst
  set cf := cfFQ rep k J with hcf
  set sub := (e₀.mapC (liftHom k J)).subterms with hsubdef
  have hσ : cf.σ.length = J := by simp [hcf, cfFQ, symsFQ]
  -- the path positions
  have hq1 : qs1 = List.range qs1.length :=
    range_prefix (B := q :: (qs2 ++ p :: rest)) (by rw [hcut, hqs]; simp)
  have hqq : q = qs1.length := by
    have h3 : List.range sub.length = qs1 ++ q :: (qs2 ++ p :: rest) := by rw [hcut, hqs]; simp
    have h4 := congrArg (fun l => l[qs1.length]?) h3
    have hlt : qs1.length < sub.length := by have := congrArg List.length h3; simp at this; omega
    simp only [List.getElem?_range hlt, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h4
    exact h4.symm
  have hqs0 : qs = List.range qs.length := range_prefix hcut
  -- facts at bb, bb1 and bp
  obtain ⟨hreg, hpos, ⟨hL0, hJ, hlf, hw, hsh, hg, hM, hE⟩, hF⟩ :=
    pass_facts rep hrep κ r hdef hsfin hnl hscale hlc hsp hshift hc0 hed qs1.length bb (hq1 ▸ hgo1)
  have hgo1' : bpass.go cf rn sub e₀.subterms (qs1 ++ [q]) initB = .go bb1 := by
    rw [go_append, hgo1]; simp only [bpass.go, hst]
  have hrestgo : bpass.go cf rn sub e₀.subterms qs2 bb1 = .go bp := by
    rw [hqs, show qs1 ++ q :: qs2 = (qs1 ++ [q]) ++ qs2 by simp, go_append, hgo1'] at hgo
    exact hgo
  have hpre1 : bb1.L <+: bp.L := (go_prefix hsp qs2 bb1 hrestgo).1
  have hpreE1 : bb1.epos <+: bp.epos := (go_prefix hsp qs2 bb1 hrestgo).2
  have hpre0 : bb.L <+: bb1.L := (bstep_go_epos hsp hst).1
  obtain ⟨-, -, ⟨-, -, -, hw1, -, -, -, -⟩, -⟩ :=
    pass_facts rep hrep κ r hdef hsfin hnl hscale hlc hsp hshift hc0 hed (qs1 ++ [q]).length bb1
      (by rw [← range_prefix (B := qs2 ++ p :: rest) (by rw [hcut, hqs]; simp)]; exact hgo1')
  obtain ⟨-, -, ⟨-, hJp, -, -, -, -, -, hEp⟩, -⟩ :=
    pass_facts rep hrep κ r hdef hsfin hnl hscale hlc hsp hshift hc0 hed qs.length bp (hqs0 ▸ hgo)
  obtain ⟨hI, hD, hAI⟩ := hF bp.L (hpre0.trans hpre1)
  have hlogk : ∀ jd ∈ fd, ∀ L : List (LedgerE KJ), L <+: bp.L → isLogAt L jd.1 = false := by
    intro jd hjd L hL
    have := (hfd jd hjd).2.2
    unfold isLogAt at this ⊢
    by_cases hlt : jd.1 < L.length
    · obtain ⟨t, ht⟩ := hL
      rw [← ht, List.getElem?_append_left hlt] at this; exact this
    · rw [List.getElem?_eq_none (by omega)]
  have hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2 := fun jd hjd =>
    ⟨by rw [hσ]; have := (hfd jd hjd).1; have := hJp.1; omega, (hfd jd hjd).2.1⟩
  have hRL := rebaseLawful_cfFQ rep k J
  have hidx := hJ.2
  have hJl := hJ.1
  refine bstep_mapRebase_ch (rn := rn) (rn' := rn') (rebaseCtx_cfFQ rep k J e₀) (liftHom k J) rfl hfdk hnd
    hsc' hlc' hsp' hshift hshift' hreg hsh (qindep_of_listInd hAI)
    (rebaseOK_gen hRL hnd hfdk (fun jd hjd => hlogk jd hjd _ (hpre0.trans hpre1)) hidx)
    (fun m hm i hi => (hM m hm).2 i hi) (fun m hm => (hM m hm).1) ?hed ?hokE ?hlogN ?hokL ?hsplit ?hrel
    hw1 ?hgf hst
  case hgf =>
    have hrn : ({ rn with charged := [] } : BRun KJ) = rn := by
      rcases rn with ⟨sc, lc, sh, ed, sp, ch, ps⟩
      dsimp only at hc0
      subst hc0; rfl
    rw [hrn]
    show (bstep cf rn sub e₀.subterms bb q).isRE = false
    rw [hst]; rfl
  case hed =>
    rintro ⟨a, hL1⟩
    rw [hediv]
    rcases bstep_go_epos' hsp hst with ⟨hL, -⟩ | ⟨e, -, hE1⟩
    · rw [hL] at hL1; simpa using congrArg List.length hL1
    · refine lookD_merge_new hnd (hEp.2.1.imp (fun h => Nat.ne_of_lt h))
        (fun jd hjd => by rw [hEp.1]; exact (hfd jd hjd).1) rn.ediv ?_
      obtain ⟨t, ht⟩ := hpreE1
      rw [← ht, hE1, List.append_assoc, List.getElem?_append_right (by rw [hE.1]),
        hE.1, Nat.sub_self]
      rfl
  case hokE =>
    intro a
    refine rebaseOK_gen hRL hnd hfdk (fun jd hjd => ?_) (idx_snoc hidx (by rfl))
    by_cases hlt : jd.1 < bb.L.length
    · rw [isLogAt_append_lt hlt]; exact hlogk jd hjd _ (hpre0.trans hpre1)
    · unfold isLogAt
      by_cases he : jd.1 = bb.L.length
      · rw [he, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)]
  case hlogN =>
    intro hl
    apply lookD_not_mem
    intro hm
    obtain ⟨jd, hjd, hjk⟩ := List.mem_map.mp hm
    have h1 := (hfd jd hjd).2.2
    rw [hjk, LogPre.of_prefix hpre1 _ hl] at h1
    cases h1
  case hokL =>
    intro hl y
    refine rebaseOK_gen hRL hnd hfdk (fun jd hjd => ?_) (idx_snoc hidx (by rfl))
    by_cases hlt : jd.1 < bb.L.length
    · rw [isLogAt_append_lt hlt]; exact hlogk jd hjd _ (hpre0.trans hpre1)
    · unfold isLogAt
      by_cases he : jd.1 = bb.L.length
      · exfalso
        have h1 := (hfd jd hjd).2.2
        rw [he, LogPre.of_prefix hpre1 _ hl] at h1
        cases h1
      · rw [List.getElem?_eq_none (by simp; omega)]
  case hsplit =>
    intro κ' hκ'
    exact Risch.TB.FQOps.hsplit_FQ rep hrep k J fd (fun jd hjd => ⟨by have := (hfd jd hjd).1; have := hJp.1; omega,
      (hfd jd hjd).2.1⟩) hnd (exOf cf.σ bb.L)
      (fun e he => ⟨by have := (exOf_mem hidx e he).1; omega, (exOf_mem hidx e he).2⟩) κ' hκ'
  case hrel =>
    intro κ0
    exact hrel_FQ rep hrep k J fd bb.L hlf κ0

/-- A cut of `List.range n` is at its own index. -/
theorem cut_range {n q : ℕ} {A B : List ℕ} (h : List.range n = A ++ q :: B) :
    A = List.range q ∧ q < n := by
  have hA := range_prefix h
  have hlt : A.length < n := by have := congrArg List.length h; simp at this; omega
  have h4 := congrArg (fun l => l[A.length]?) h
  simp only [List.getElem?_range hlt, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at h4
  subst h4
  exact ⟨hA, hlt⟩

theorem range_split {p q : ℕ} (h : q < p) :
    List.range p = List.range q ++ q :: (List.range p).drop (q + 1) := by
  conv_lhs => rw [← List.take_append_drop q (List.range p)]
  rw [List.take_range, Nat.min_eq_left h.le]
  congr 1
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp


theorem go_split {cf : BCfg (FQ k) KJ} {rn : BRun KJ} {sub : List (ExprK KJ)}
    {sub0 : List (ExprK (FQ k))} {A B : List ℕ} {q : ℕ} {b b' : BSt (FQ k) KJ}
    (h : bpass.go cf rn sub sub0 (A ++ q :: B) b = .go b') :
    ∃ bq bq1, bpass.go cf rn sub sub0 A b = .go bq ∧ bstep cf rn sub sub0 bq q = .go bq1 ∧
      bpass.go cf rn sub sub0 B bq1 = .go b' := by
  rw [go_append] at h
  cases hA : bpass.go cf rn sub sub0 A b with
  | go bq =>
    rw [hA] at h
    simp only [bpass.go] at h
    cases hs : bstep cf rn sub sub0 bq q with
    | go bq1 => rw [hs] at h; exact ⟨bq, bq1, rfl, hs, h⟩
    | _ => rw [hs] at h; cases h
  | _ => rw [hA] at h; cases h

/-- **The strictly increasing claim** (known debt 27, the restart alternative; decisions 1–2: no
witness generator, no fallback-(a) entry, here on the widened scope). On choices the run reaches,
the uncharged pass asks for a re-basing only after every charged position. -/
theorem reached_claim (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) {rn : BRun KJ}
    (hr : Reached (cfFQ rep k J) (e₀.mapC (liftHom k J)).subterms e₀.subterms rn) :
    ∀ qs q rest bp, List.range (e₀.mapC (liftHom k J)).subterms.length = qs ++ q :: rest →
      bpass.go (cfFQ rep k J) { rn with charged := [] } (e₀.mapC (liftHom k J)).subterms
        e₀.subterms qs initB = .go bp →
      (bstep (cfFQ rep k J) { rn with charged := [] } (e₀.mapC (liftHom k J)).subterms e₀.subterms
        bp q).isRE = true →
      ∀ q', (1, q') ∈ rn.charged → q' < q := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := J) hι hnl
  set cf := cfFQ rep k J with hcf
  set sub := (e₀.mapC (liftHom k J)).subterms with hsubdef
  induction hr with
  | init => intro _ _ _ _ _ _ _ q' hq'; simp at hq'
  | @step rn rn' tw tw' b hr hs ih =>
    have hr' : Reached cf sub e₀.subterms rn' := .step hr hs
    obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k J) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hr
    have hsp : rn.splitAt = [] := reached_noS (φ := liftHom k J) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hnl' hr
    have hsp' : rn'.splitAt = [] := reached_noS (φ := liftHom k J) hι κ (fun _ => rfl)
      (fun y hy => ANZ.of_Pc hy) hdef hsf hch hnl' hr'
    have hshift := Risch.TB.Ex.reached_shift hr
    have hed := (reached_runOK hr).2.2
    -- the charged pass is the uncharged one (the induction hypothesis)
    have hU : ∀ ps, ps = List.range sub.length →
        bpass.go cf rn sub e₀.subterms ps initB = bpass.go cf { rn with charged := [] } sub e₀.subterms ps initB := by
      intro ps hps
      refine go_charged_eq ps initB fun qs q rest bp hcut hgo hre => ?_
      rw [List.contains_eq_any_beq, List.any_eq_false]
      intro kp hkp heq
      have hk : kp = (1, q) := by simp at heq; exact heq.symm
      subst hk
      have := ih qs q rest bp (by rw [← hps, hcut]) hgo hre q hkp
      omega
    unfold loopStep at hs
    dsimp only at hs
    split at hs
    · rename_i upd p b0 hb
      exact ((bpass_nr (φ := liftHom k J) hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
        hch hscale hlc).2 upd p hb).elim
    · rename_i ps b0 hb
      split_ifs at hs with hfr
      cases hs
      have : ps = [] := by simpa [hsp] using hsp'
      subst this
      simp at hfr
    · rename_i upd p b0 hb
      split_ifs at hs with hfr
      cases hs
      intro qs' q rest' bp' hcut' hgo' hre' q' hq'
      set U : BRun KJ := { rn with charged := [] } with hUdef
      let U' : BRun KJ := ⟨rn.scale, rn.lc, rn.shift, mergeE rn.ediv upd, rn.splitAt, [], rn.passes + 1⟩
      have hb' : bpass.go cf U sub e₀.subterms (List.range sub.length) initB = .rescaleE upd p b := by
        rw [← hU _ rfl]; exact hb
      obtain ⟨qs, p0, rest, bp, hcut, hgo, hst⟩ := go_cut _ _ _ (fun _ h => by cases h) hb'
      obtain ⟨hqs, -⟩ := cut_range hcut
      obtain ⟨hqs', hqlt⟩ := cut_range hcut'
      obtain ⟨hreg, -, ⟨-, hJ, -, -, hsh, hg, -, -⟩, hF⟩ :=
        pass_facts rep hrep κ r hdef hsfin hnl (rn := U) hscale hlc hsp hshift rfl hed qs.length bp
          (by rw [← range_prefix hcut]; exact hgo)
      obtain ⟨-, -, hAI⟩ := hF bp.L (List.prefix_refl _)
      obtain ⟨rr, hupd, hpp, hkeys, hnoRE⟩ := bstep_restart_noRE (rn := U) (rn' := U')
        (rebaseCtx_cfFQ rep k J e₀) (liftHom k J) rfl hg rfl rfl rfl rfl rfl hreg hsh
        (qindep_of_listInd hAI) hJ.2 hJ.1 hst
      subst hpp
      have hgo'U : bpass.go cf U' sub e₀.subterms qs' initB = .go bp' := hgo'
      have hre'U : (bstep cf U' sub e₀.subterms bp' q).isRE = true := hre'
      have hPS := path_step rep hrep κ r hdef hsfin hnl (rn := U) (rn' := U') hscale hlc hsp hshift rfl
        hed rfl rfl rfl hshift rfl hcut hgo (inpassFd_keys_nodup rr) hkeys (by show mergeE rn.ediv upd = _; rw [hupd])
      have hpres : ∀ A, (∃ B, qs = A ++ B) → ∀ qs1 q1 qs3 bb bb1, A = qs1 ++ q1 :: qs3 →
          bpass.go cf U sub e₀.subterms qs1 initB = .go bb →
          bstep cf U sub e₀.subterms bb q1 = .go bb1 →
          bstep cf U' sub e₀.subterms (bb.mapRebase cf (inpassFd rr)) q1 =
            .go (bb1.mapRebase cf (inpassFd rr)) := by
        rintro A ⟨B, hAB⟩ qs1 q1 qs3 bb bb1 hA h1 h2
        exact hPS qs1 q1 (qs3 ++ B) bb bb1 (by rw [hAB, hA]; simp) h1 h2
      have hpq : p < q := by
        by_contra hle
        push_neg at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hsp2 := range_split hlt
          rw [hqs, hsp2] at hgo
          obtain ⟨bq, bq1, hbq, hbq1, -⟩ := go_split hgo
          have hmap := go_mapRebase_path (fd := inpassFd rr) (List.range q) initB
            (hpres (List.range q) ⟨q :: (List.range p).drop (q + 1), by rw [hqs]; exact hsp2⟩) hbq
          rw [hqs'] at hgo'U
          rw [show initB.mapRebase cf (inpassFd rr) = (initB : BSt (FQ k) KJ) from rfl, hgo'U] at hmap
          injection hmap with hmap
          have := hPS (List.range q) q ((List.range p).drop (q + 1)) bq bq1 (by rw [hqs]; exact hsp2) hbq hbq1
          rw [hmap, this] at hre'U
          cases hre'U
        · subst heq
          have hmap := go_mapRebase_path (fd := inpassFd rr) qs initB
            (hpres qs ⟨[], by simp⟩) hgo
          have hqq : qs' = qs := by rw [hqs', hqs]
          rw [hqq] at hgo'U
          rw [show initB.mapRebase cf (inpassFd rr) = (initB : BSt (FQ k) KJ) from rfl, hgo'U] at hmap
          injection hmap with hmap
          have h2 : (bstep cf U' sub e₀.subterms (bp.mapRebase cf (inpassFd rr)) q).isRE = false := hnoRE
          subst hmap
          rw [h2] at hre'U
          cases hre'U
      have hq'' : (1, q') ∈ rn.charged ∨ q' = p := by
        simpa using hq'
      rcases hq'' with hold | rfl
      · have := ih qs p rest bp hcut hgo (by rw [hst]; rfl) q' hold
        omega
      · exact hpq
    all_goals cases hs

/-- **Pass 1's final ledger is free** on the widened scope: on reached choices the finished pass is
its uncharged pass (the claim, `go_charged_eq`), whose states keep the ledger independent. -/
theorem reached_final (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) {rn : BRun KJ}
    (hr : Reached (cfFQ rep k J) (e₀.mapC (liftHom k J)).subterms e₀.subterms rn)
    {b1 : BSt (FQ k) KJ}
    (h : bpass (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms [] [] (some []) = .go b1) :
    PassI (e₀.mapC (liftHom k J)).subterms b1 ∧
      ∀ Lf, b1.L <+: Lf → PassF Lf (e₀.mapC (liftHom k J)).subterms b1 := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hnl' := noLogArg_of (J := J) hι hnl
  obtain ⟨hscale, hlc⟩ := reached_scale (φ := liftHom k J) hι κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef hsf hch hr
  have hsp : rn.splitAt = [] := reached_noS (φ := liftHom k J) hι κ (fun _ => rfl)
    (fun y hy => ANZ.of_Pc hy) hdef hsf hch hnl' hr
  have hshift := Risch.TB.Ex.reached_shift hr
  have hed := (reached_runOK hr).2.2
  have hclaim := reached_claim rep hrep κ r hdef hch hsfin hnl hr
  have hU : bpass.go (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms
      (List.range (e₀.mapC (liftHom k J)).subterms.length) initB =
      bpass.go (cfFQ rep k J) { rn with charged := [] } (e₀.mapC (liftHom k J)).subterms e₀.subterms
        (List.range (e₀.mapC (liftHom k J)).subterms.length) initB := by
    refine go_charged_eq _ initB fun qs q rest bp hcut hgo hre => ?_
    rw [List.contains_eq_any_beq, List.any_eq_false]
    intro kp hkp heq
    have hk : kp = (1, q) := by simp at heq; exact heq.symm
    subst hk
    have := hclaim qs q rest bp hcut hgo hre q hkp
    omega
  have h' : bpass.go (cfFQ rep k J) { rn with charged := [] } (e₀.mapC (liftHom k J)).subterms
      e₀.subterms (List.range (e₀.mapC (liftHom k J)).subterms.length) initB = .go b1 := by
    rw [← hU]; exact h
  obtain ⟨-, -, hI, hF⟩ := pass_facts rep hrep κ r hdef hsfin hnl (rn := { rn with charged := [] })
    hscale hlc hsp hshift rfl hed _ b1 h'
  exact ⟨hI, hF⟩

/-- **Any uncharged pass from a free ledger keeps it free** (the shift pass, option (S)): the
ledger invariants, from a starting ledger with them. -/
theorem pass_free (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {e₀ : ExprK (FQ k)} (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {rn : BRun KJ} (hscale : rn.scale = []) (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    (hc0 : rn.charged = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0)
    {L : List (LedgerE KJ)} {epos : List ℕ} {L0 : Option (List (LedgerE (FQ k)))}
    (hJ : LedJ J L) (hlf : PrefInd (logBs L) ∧ ∀ x ∈ logBs L, x ≠ 0)
    (hF : ∀ Lf, L <+: Lf → LedIF Lf L ∧ ListInd (L.map (·.a (symsFQ k J))))
    {b2 : BSt (FQ k) KJ}
    (h : bpass (cfFQ rep k J) rn (e₀.mapC (liftHom k J)).subterms e₀.subterms L epos L0 = .go b2) :
    LedJ J b2.L ∧ LogFr b2 ∧ ListInd (b2.L.map (·.a (symsFQ k J))) := by
  have hι : Function.Injective (liftHom k J) := (liftHom k J).injective
  have hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true := sfIn_sub hsfin
  have hsf' : ∀ y ∈ (e₀.mapC (liftHom k J)).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  have hnl' := noLogArg_of (J := J) hι hnl
  have hexpX := exp_args_noLX_mapC (J := J) hι (exp_args_noLX hsfin hnl)
  have hcst := fun c (hc : ExprK.cst c ∈ (e₀.mapC (liftHom k J)).subterms) => cst_mem_mapC hι hc
  have hok := logRelOK_FQ rep hrep k J
  set sub := (e₀.mapC (liftHom k J)).subterms with hsubdef
  let Q : BSt (FQ k) KJ → Prop := fun b =>
    (L0Inv sub b.s ∧ LedJ J b.L ∧ LogFr b ∧ W0.hasW b = false) ∧ ∀ Lf, b.L <+: Lf → PassF Lf sub b
  have hQ := bpass_inv hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf hscale hlc Q
    (fun a b b' hP hQ hs => by
      obtain ⟨-, hS, hB, hT, -, -, -⟩ := hP
      obtain ⟨⟨hL0, hJ, hlf, hw⟩, hF⟩ := hQ
      refine ⟨⟨bstep_go_L0 hlc rfl hsf' hnl' hcst hS hB hL0 hs, bstep_go_LedJ hsp hJ hs,
        bstep_go_logfr hok hsp hw hlf hs, bstep_go_noW hsp hw hs⟩, fun Lf hpre => ?_⟩
      have hpre0 : b.L <+: Lf := (bstep_go_epos hsp hs).1.trans hpre
      obtain ⟨hI, hD, hAI⟩ := hF Lf hpre0
      exact ⟨bstep_go_IInvF rep rfl hexpX hlc hsp hT hS hL0 hD hJ hpre hI hs,
        bstep_go_LedIF rep rfl hexpX hsp hT hL0 hD hI hs,
        bstep_go_LIndF rep rfl hexpX hc0 hsp hed hT hL0 hD hJ hw hpre hI hAI hs⟩)
    (⟨⟨⟨by simp [StC.init, ExpArgsL0], fun pv hpv => (by cases hpv)⟩, hJ, hlf, rfl⟩,
      fun Lf hpre => ⟨⟨by simp [StC.init, ExpArgsI], fun pv hpv => (by cases hpv), ⟨rfl, fun j => j.elim0⟩⟩,
        (hF Lf hpre).1, (hF Lf hpre).2⟩⟩) h
  exact ⟨hQ.1.2.1, hQ.1.2.2.1, (hQ.2 b2.L (List.prefix_refl _)).2.2⟩

end PassFQ

end Risch.S2b
