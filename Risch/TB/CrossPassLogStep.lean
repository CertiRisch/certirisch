import Risch.TB.CrossPassBase

/-!
# Known debt 27 (ADR 0051, the restart alternative): the cross-pass step at log positions

Without witness generators, a split's witness pushes all skip (`fold_pushF_noW`), on the original
state and on the re-based one (`pushF_mapRebase_skip`).
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- Whether a state's annotations have a witness generator (as the builder tests it). -/
abbrev anyW (b : BSt K₀ K) : Bool := b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false

theorem pushF_cases {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} (b0 : BSt K₀ K) (u : LW K) :
    pushF cf sub sub0 p rn (.go b0) u = .go b0 ∨
      (∃ bb, pushF cf sub sub0 p rn (.go b0) u = .go bb ∧ anyW bb = true) ∨
      ∃ w bb, pushF cf sub sub0 p rn (.go b0) u = .fail w bb := by
  unfold pushF
  dsimp only
  split_ifs with h0
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · right; left
    refine ⟨_, rfl, ?_⟩
    simp [anyW, List.any_append]
  · right; right; exact ⟨_, _, rfl⟩

theorem fold_fail {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (w : RefuseC) (bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.fail w bb) = .fail w bb
  | [], _, _ => rfl
  | u :: ws, w, bb => by rw [List.foldl_cons]; exact fold_fail ws w bb

theorem anyW_fold {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb → anyW b0 = true → anyW bb = true
  | [], b0, bb, h, hw => by cases h; exact hw
  | u :: ws, b0, bb, h, hw => by
    rw [List.foldl_cons] at h
    rcases pushF_cases (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (rn := rn) b0 u with
      he | ⟨b1, he, hw1⟩ | ⟨w, b1, he⟩
    · rw [he] at h; exact anyW_fold ws b0 bb h hw
    · rw [he] at h; exact anyW_fold ws b1 bb h hw1
    · rw [he, fold_fail] at h; cases h

/-- **Without witness generators, every push skips.** -/
theorem fold_pushF_noW {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K),
    ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb → anyW bb = false →
      bb = b0 ∧ ∀ u ∈ ws, pushF cf sub sub0 p rn (.go b0) u = .go b0
  | [], b0, bb, h, _ => by cases h; exact ⟨rfl, fun u hu => by cases hu⟩
  | u :: ws, b0, bb, h, hw => by
    rw [List.foldl_cons] at h
    rcases pushF_cases (cf := cf) (sub := sub) (sub0 := sub0) (p := p) (rn := rn) b0 u with
      he | ⟨b1, he, hw1⟩ | ⟨w, b1, he⟩
    · rw [he] at h
      obtain ⟨h1, h2⟩ := fold_pushF_noW ws b0 bb h hw
      refine ⟨h1, fun u' hu' => ?_⟩
      rcases List.mem_cons.mp hu' with rfl | hu'
      · exact he
      · exact h2 u' hu'
    · rw [he] at h
      have := anyW_fold ws b1 bb h hw1
      rw [hw] at this; cases this
    · rw [he, fold_fail] at h; cases h

theorem fold_pushF_skip {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} (b0 : BSt K₀ K) : ∀ (ws : List (LW K)),
    (∀ u ∈ ws, pushF cf sub sub0 p rn (.go b0) u = .go b0) →
      ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go b0
  | [], _ => rfl
  | u :: ws, h => by
    rw [List.foldl_cons, h u List.mem_cons_self]
    exact fold_pushF_skip b0 ws fun u' hu' => h u' (List.mem_cons_of_mem _ hu')

/-- **A skipped push stays skipped after the re-basing.** -/
theorem pushF_mapRebase_skip {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {p : ℕ} {rn rn' : BRun K} (hl : RebaseLawful cf) {fd : List (ℕ × ℕ)} (b0 : BSt K₀ K)
    (hreg : IsRegularTowerK b0.s.T) (u : LW K)
    (h : pushF cf sub sub0 p rn (.go b0) u = .go b0) :
    pushF cf sub sub0 p rn' (.go (b0.mapRebase cf fd)) (u.mapK (rebaseMap cf fd)) =
      .go (b0.mapRebase cf fd) := by
  have hψ := rebaseRH_coe cf hl fd
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, hψ⟩
  have he : LW.eval (b0.mapRebase cf fd).s.n (u.mapK (rebaseMap cf fd)) =
      LvlK.mapF (rebaseMap cf fd) b0.s.n (LW.eval b0.s.n u) := by
    rw [← hψ]; exact LW.eval_mapK _ b0.s.n u
  unfold pushF at h ⊢
  dsimp only at h ⊢
  by_cases hc' : LW.eval (b0.mapRebase cf fd).s.n (u.mapK (rebaseMap cf fd)) = 0
  · rw [if_pos hc']
  rw [if_neg hc']
  have h0 : ¬ LW.eval b0.s.n u = 0 := by
    intro h0; apply hc'
    rw [he, h0, ← hψ, ← LvlK.mapRH_coe, map_zero]; rfl
  rw [if_neg h0] at h
  have hsp := rec_spanQS_wlog (rebaseMap cf fd) hf b0.s.T hreg (LW.eval b0.s.n u)
  split
  · rfl
  rename_i hs'
  exfalso
  have hs : spanQS b0.s.T.w (b0.s.T.D (LW.eval b0.s.n u) / LW.eval b0.s.n u) = none := by
    rw [← hsp]; rw [← he]; exact hs'
  rw [hs] at h
  dsimp only at h
  cases hv : visitC cf.σ b0.L sub b0.s p (AnnC.genW u (lookD rn.shift p 0)) with
  | error m => rw [hv] at h; cases h
  | ok s' =>
    rw [hv] at h
    injection h with h'
    have := congrArg (fun x : BSt K₀ K => x.anns.length) h'
    simp at this

theorem pieceMap_eq (φ : K →+* K) (pc : Piece K) :
    BC.pieceMap φ pc = ⟨pc.1, PolyLv.mapF φ pc.1 pc.2⟩ := by
  rcases pc with ⟨_ | j, a⟩ <;> rfl

theorem rec_decompLv (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (n : ℕ) (v : LvlK K n) :
    decompLv n (LvlK.mapF f n v) =
      ((decompLv n v).1.map (fun pe => ((⟨pe.1.1, PolyLv.mapF f pe.1.1 pe.1.2⟩ : Piece K), pe.2)),
        f (decompLv n v).2) := by
  obtain ⟨φ, rfl⟩ := hf
  rw [BC.decompLv_mapF φ n v]
  simp only [pieceMap_eq]

/-- The fold of `bstep`'s split is `pushF`'s. -/
theorem logRw_anns {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b1 : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (h : bstep.logRw cf sub sub0 b p c = .go b1) :
    ∃ x, b1.anns = b.anns ++ [x] := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals exact ⟨_, (apply_fields' h).2.1⟩
where
  apply_fields' {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
      {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
      {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
      (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
      visitC cf.σ L sub b.s p a = .ok b'.s ∧ b'.anns = b.anns ++ [(p, a)] ∧ b'.L = L := by
    unfold BSt.apply at h
    cases hv : visitC cf.σ L sub b.s p a with
    | error m => rw [hv] at h; cases h
    | ok s' => rw [hv] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem anyW_append (b b1 : BSt K₀ K) (x : ℕ × AnnC K) (h : b1.anns = b.anns ++ [x])
    (hw : anyW b1 = false) : anyW b = false := by
  simp only [anyW, h, List.any_append, Bool.or_eq_false_iff] at hw ⊢
  exact hw.1

theorem rec_splitIn (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (ps : List (Piece K × ℤ))
    (Bs : List (Piece K × Bool)) :
    splitIn (Bs.map fun pc => ((⟨pc.1.1, PolyLv.mapF f pc.1.1 pc.1.2⟩ : Piece K), pc.2))
        (ps.map fun pe => ((⟨pe.1.1, PolyLv.mapF f pe.1.1 pe.1.2⟩ : Piece K), pe.2)) =
      ((splitIn Bs ps).1.map (fun pc => ((⟨pc.1.1, PolyLv.mapF f pc.1.1 pc.1.2⟩ : Piece K), pc.2)),
        (splitIn Bs ps).2.map (LW.mapK f)) := by
  obtain ⟨φ, rfl⟩ := hf
  exact splitIn_map φ ps Bs

attribute [local irreducible] BSt.apply in
/-- **The cross-pass step at a log position** (no witness generator in the result). -/
theorem bstep_log_mapRebase {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hR : RebaseCtx cf sub) (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    (hsp : rn'.splitAt = rn.splitAt) (hsh : rn.shift = []) (hsh' : rn'.shift = [])
    (hreg : IsRegularTowerK b.s.T)
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hlogN : isLogAt b1.L b.L.length = true → lookD fd b.L.length 1 = 1)
    (hokN : isLogAt b1.L b.L.length = true →
      ∀ y, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.logK b.L.length 1 y false]))
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hmirlen : ∀ m ∈ b.m0, m.2.2.length = b.L.length)
    (hsplit : ∀ κ, κ ≠ 0 → cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) (rebaseMap cf fd κ) =
      (cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) κ).map
        (fun r => (rebaseMap cf fd r.1, scaleEx fd (exOf cf.σ b.L) r.2)))
    (hrel : ∀ κ0, relC cf ((lgOf b.L).map fun p => (p.1, rebaseMap cf fd p.2)) (rebaseMap cf fd κ0) =
      relC cf (lgOf b.L) κ0)
    (hn : sub[p]? = some (.log c)) (hW1 : anyW b1 = false)
    (h : bstep cf rn sub sub0 b p = .go b1) :
    bstep cf rn' sub sub0 (b.mapRebase cf fd) p = .go (b1.mapRebase cf fd) := by
  -- the log argument is nonzero (the step passed `v = 0`'s refusal)
  have hv0 : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0 := by
    intro v hv hv0
    unfold bstep at h
    simp only [hn] at h
    try dsimp only at h
    rw [hv] at h
    simp only [hv0, ↓reduceIte] at h
    cases h
  obtain ⟨hl, hσJ, hsub⟩ := hR
  have hψ := rebaseRH_coe cf hl fd
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, hψ⟩
  have hfd' : ∀ jd ∈ fd, jd.1 < cf.σ.length := fun jd h' => (hfdk jd h').1
  -- the rewrite on any state with this state's walk data
  have hlr : ∀ (bb : BSt K₀ K), bb.s = b.s → bb.L = b.L → bb.m0 = b.m0 → bb.anns = b.anns →
      bstep.logRw cf sub sub0 bb p c = .go b1 →
      bstep.logRw cf sub sub0 (bb.mapRebase cf fd) p c = .go (b1.mapRebase cf fd) := by
    intro bb hs hL hm ha hr
    have hw := hW1
    obtain ⟨x, hx⟩ := logRw_anns hr
    have hnoW : anyW bb = false := anyW_append bb b1 x hx hw
    refine logRw_mapRebase ⟨hl, hσJ, hsub⟩ hfdk (hs ▸ hreg) hnoW (hL ▸ hok) (hL ▸ hlogN) (hL ▸ hokN)
      (hm ▸ hL ▸ hmir) (hm ▸ hL ▸ hmirlen) (hL ▸ hsplit) (hL ▸ hrel) (hs ▸ hv0) hr
  have hok0 : ∀ x ∈ (Option.map (fun x => ((AnnC.genL 0 : AnnC K₀), x)) (Option.map (fun x => x.2.2) b.m0)),
      RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨m, hm, rfl⟩ := Option.mem_map.mp hy
    exact rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2))
      (fun i hi => lookD_log_one hok (hmir m hm i hi))
  -- the generator case: `apply` with `genL 0`, re-based
  have hgen : ∀ (base : List (Piece K × Bool)) (bb1 : BSt K₀ K),
      b.apply cf sub sub0 p (.genL 0) b.L (Option.map (fun x => ((AnnC.genL 0 : AnnC K₀), x))
        (Option.map (fun x => x.2.2) b.m0)) (some false) b.ev b.epos base = .go bb1 →
      (b.mapRebase cf fd).apply cf sub sub0 p (.genL 0) (b.mapRebase cf fd).L
        (Option.map (fun x => ((AnnC.genL 0 : AnnC K₀), x)) (Option.map (fun x => x.2.2) (b.mapRebase cf fd).m0))
        (some false) (b.mapRebase cf fd).ev (b.mapRebase cf fd).epos
        (base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)) =
        .go (bb1.mapRebase cf fd) := by
    intro base bb1 hb
    have := apply_mapRebase ⟨hl, hσJ, hsub⟩ hok hok0 hfd' hb
    convert this using 2
    all_goals first | rfl | skip
    · simp only [AnnC.mapRebase, rec_zero _ hf]
    · cases hm : b.m0 <;> simp [BSt.mapRebase, hm, AnnC.mapRebase]
  obtain ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ := b
  rw [show BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
      ⟨⟨n, TowerK.mapF (rebaseMap cf fd) T,
        val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf fd) n pv.2)), sh.map (rebaseMap cf fd)⟩,
        anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) pa.2)),
        LedgerE.mapRebase (rebaseMap cf fd) fd L, epos, isExp, gpos, ev,
        m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
          LedgerE.mapRebase id fd m.2.2)),
        base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)⟩ from rfl]
    at hgen ⊢
  unfold bstep at h ⊢
  simp only [hn] at h ⊢
  try dsimp only at h ⊢
  rw [rec_get (rebaseMap cf fd) n T val sh]
  cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
  | none => simp only [hv] at h; cases h
  | some v =>
    simp only [hv] at h
    simp only [Option.map_some]
    by_cases hv0 : v = 0
    · rw [if_pos hv0] at h; cases h
    rw [if_neg hv0] at h
    have hv0' : ¬ LvlK.mapF (rebaseMap cf fd) n v = 0 := by
      intro hc; apply hv0
      apply LvlK.mapF_injective (rebaseRH cf hl fd) n
      rw [hψ, hc, ← hψ, ← LvlK.mapRH_coe, map_zero]
    rw [if_neg hv0']
    have hspan := rec_spanQS_wlog (rebaseMap cf fd) hf T hreg v
    split
    · rename_i hs'
      have hs : spanQS T.w (T.D v / v) = none := hspan.symm.trans hs'
      simp only [hs] at h
      rw [hsp]
      by_cases hcs : rn.splitAt.contains p = true
      · simp only [hcs, Bool.not_true, Bool.false_eq_true, if_false] at h ⊢
        rw [rec_decompLv (rebaseMap cf fd) hf n v, rec_splitIn (rebaseMap cf fd) hf]
        generalize (decompLv n v).1 = ds at h ⊢
        generalize hsp' : splitIn base ds = sp at h ⊢
        obtain ⟨B', ws⟩ := sp
        simp only at h ⊢
        split at h
        · -- a single new piece: the argument is the generator
          rename_i x z u
          simp only [List.map_cons, List.map_nil]
          simp only [hsh, hsh', lookD, List.find?_nil, Option.map_none, Option.getD_none] at h ⊢
          exact hgen B' b1 h
        · rename_i hnot
          split
          · rename_i x' u' heq1 heq2
            exfalso
            rcases ds with _ | ⟨⟨y1, y2⟩, _ | ⟨_, _⟩⟩
            · cases heq1
            · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at heq1
              obtain ⟨-, rfl⟩ := heq1
              rcases ws with _ | ⟨u, _ | ⟨_, _⟩⟩
              · cases heq2
              · exact hnot _ u rfl rfl
              · cases heq2
            · cases heq1
          · -- the witness pushes all skip (no witness generator), then the rewrite
            split at h
            · rename_i bb hfold
              have hfold' : List.foldl (pushF cf sub sub0 p rn)
                  (.go ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, B'⟩) ws = .go bb := hfold
              obtain ⟨x, hx⟩ := logRw_anns h
              have hWbb := anyW_append bb b1 x hx hW1
              obtain ⟨rfl, hskip⟩ := fold_pushF_noW ws _ bb hfold' hWbb
              have key : List.foldl (pushF cf sub sub0 p rn')
                  (.go (BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, B'⟩))
                  (ws.map (LW.mapK (rebaseMap cf fd))) =
                  .go (BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, B'⟩) :=
                fold_pushF_skip _ _ (fun u' hu' => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
                  exact pushF_mapRebase_skip (b0 := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, B'⟩)
                    hl hreg u (hskip u hu))
              split
              · rename_i bb' hfold2
                have h2 := key.symm.trans hfold2
                injection h2 with hbb
                subst hbb
                exact hlr _ rfl rfl rfl rfl h
              · exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ key).elim
            · exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
      · simp only [hcs, Bool.not_false, if_true, hsh, hsh', lookD, List.find?_nil, Option.map_none,
          Option.getD_none] at h ⊢
        exact hgen base b1 h
    · rename_i r hs'
      have hs : spanQS T.w (T.D v / v) = some r := hspan.symm.trans hs'
      simp only [hs] at h
      exact hlr _ rfl rfl rfl rfl h

/-- The `plain` annotation's `apply`, re-based. -/
theorem plain_apply_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    (hR : RebaseCtx cf sub) {fd : List (ℕ × ℕ)} (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    {b b1 : BSt K₀ K} {p : ℕ}
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (h : b.apply cf sub sub0 p .plain b.L (Option.map (fun x => ((AnnC.plain : AnnC K₀), x))
      (Option.map (fun x => x.2.2) b.m0)) none b.ev b.epos b.base = .go b1) :
    (b.mapRebase cf fd).apply cf sub sub0 p .plain (b.mapRebase cf fd).L
      (Option.map (fun x => ((AnnC.plain : AnnC K₀), x)) (Option.map (fun x => x.2.2) (b.mapRebase cf fd).m0))
      none (b.mapRebase cf fd).ev (b.mapRebase cf fd).epos (b.mapRebase cf fd).base =
      .go (b1.mapRebase cf fd) := by
  have hok0 : ∀ x ∈ (Option.map (fun x => ((AnnC.plain : AnnC K₀), x)) (Option.map (fun x => x.2.2) b.m0)),
      RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨m, hm, rfl⟩ := Option.mem_map.mp hy
    exact rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2))
      (fun i hi => lookD_log_one hok (hmir m hm i hi))
  have := apply_mapRebase hR hok hok0 (fun jd h' => (hfdk jd h').1) h
  convert this using 2
  all_goals first | rfl | skip
  cases hm : b.m0 <;> simp [BSt.mapRebase, hm, AnnC.mapRebase]

attribute [local irreducible] BSt.apply in
/-- **The cross-pass step at the other positions** (no exp, no log). -/
theorem bstep_plain_mapRebase {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {node : ExprK K}
    (hR : RebaseCtx cf sub) (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hn : sub[p]? = some node) (hne : ∀ c, node ≠ .exp c) (hnl : ∀ c, node ≠ .log c)
    (h : bstep cf rn sub sub0 b p = .go b1) :
    bstep cf rn' sub sub0 (b.mapRebase cf fd) p = .go (b1.mapRebase cf fd) := by
  obtain ⟨hl, hσJ, hsub⟩ := hR
  have hψ := rebaseRH_coe cf hl fd
  have hplain := plain_apply_mapRebase (sub0 := sub0) (b := b) (b1 := b1) (p := p) ⟨hl, hσJ, hsub⟩
    hfdk hok hmir
  have hzero : ∀ {m : ℕ} (x : LvlK K m), LvlK.mapF (rebaseMap cf fd) m x = 0 ↔ x = 0 := by
    intro m x
    constructor
    · intro hx; apply LvlK.mapF_injective (rebaseRH cf hl fd) m
      rw [hψ, hx, ← hψ, ← LvlK.mapRH_coe, map_zero]
    · intro hx; rw [hx, ← hψ, ← LvlK.mapRH_coe, map_zero]
  obtain ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ := b
  rw [show BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
      ⟨⟨n, TowerK.mapF (rebaseMap cf fd) T,
        val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf fd) n pv.2)), sh.map (rebaseMap cf fd)⟩,
        anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) pa.2)),
        LedgerE.mapRebase (rebaseMap cf fd) fd L, epos, isExp, gpos, ev,
        m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
          LedgerE.mapRebase id fd m.2.2)),
        base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)⟩ from rfl]
    at hplain ⊢
  unfold bstep at h ⊢
  simp only [hn] at h ⊢
  cases node with
  | exp c => exact absurd rfl (hne c)
  | log c => exact absurd rfl (hnl c)
  | inv c =>
    try dsimp only at h ⊢
    rw [rec_get (rebaseMap cf fd) n T val sh]
    cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
    | none => simp only [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      simp only [Option.map_some]
      by_cases hv0 : v = 0
      · rw [if_pos hv0] at h; cases h
      rw [if_neg hv0] at h
      rw [if_neg (show ¬ LvlK.mapF (rebaseMap cf fd) n v = 0 from fun hc => hv0 ((hzero v).mp hc))]
      exact hplain h
  | zpow c z =>
    try dsimp only at h ⊢
    rw [rec_get (rebaseMap cf fd) n T val sh]
    cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
    | none => simp only [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      simp only [Option.map_some]
      by_cases hv0 : z < 0 ∧ v = 0
      · rw [if_pos hv0] at h; cases h
      rw [if_neg hv0] at h
      rw [if_neg (show ¬ (z < 0 ∧ LvlK.mapF (rebaseMap cf fd) n v = 0) from
        fun hc => hv0 ⟨hc.1, (hzero v).mp hc.2⟩)]
      exact hplain h
  | _ => exact hplain h

/-- A re-basing request (a restart's outcome kind). -/
def BR.isRE : BR K₀ K → Bool
  | .rescaleE .. => true
  | _ => false

/-- (option (a′)) `bstep` reads `charged` only at its two guards, which turn a re-basing request
into another step: so the step is the uncharged one's, or that one re-bases. -/
theorem bstep_charged_or {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ} :
    bstep cf rn sub sub0 b p = bstep cf { rn with charged := [] } sub sub0 b p ∨
      (bstep cf { rn with charged := [] } sub sub0 b p).isRE = true := by
  unfold bstep
  cases hs : sub[p]? with
  | none => exact .inl rfl
  | some node =>
    cases node with
    | exp c =>
      dsimp only
      cases hv : b.s.get (posOf sub c) with
      | none => exact .inl rfl
      | some v =>
        dsimp only
        cases hr : spanQS b.s.T.w (b.s.T.D v) with
        | none =>
          dsimp only
          simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : rn.charged.contains (1, p) = true
          · simp only [hc, ↓reduceIte]
            generalize genERebase (K := K) cf.σ b.L b.epos _ = G
            cases G
            · exact .inl rfl
            · exact .inr rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            first | exact .inl trivial | exact .inl rfl
        | some r =>
          dsimp only
          repeat' (first | exact .inl rfl | exact .inr rfl | split)
          -- the uncharged guard is weaker: the charged one passing and it failing is impossible
          all_goals
            rename_i h2 h1 _
            simp only [Bool.and_eq_true, List.contains_nil, Bool.not_false, and_true] at h1 h2
            exact absurd h2.1 h1
    | _ => exact .inl rfl

theorem bstep_charged_irrel {cf : BCfg K₀ K} {rn : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b : BSt K₀ K} {p : ℕ}
    (h : (bstep cf { rn with charged := [] } sub sub0 b p).isRE = false) :
    bstep cf rn sub sub0 b p = bstep cf { rn with charged := [] } sub sub0 b p :=
  bstep_charged_or.resolve_right (by rw [h]; decide)

/-- **The cross-pass step** (known debt 27, the restart alternative): one builder step on the
re-based state, with the refined divisors, gives the re-based result of the original step, when the
original step continues the pass with no witness generator. Hypotheses: a lawful re-basing, `ι` a
ring hom, the re-based keys in range and distinct, the run's other choices unchanged (shifts empty),
the pass-1 invariants the step reads (a regular tower, zero shifts, unique ledger coordinates, the
ledger and its mirror re-based lawfully), the divisor at `p` refined by the new entry's, a new log
entry not re-based, and the oracles' equivariance (`splitSym`, the canonical relation). -/
theorem bstep_mapRebase {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ}
    (hR : RebaseCtx cf sub) (ιh : K₀ →+* K) (hιh : ⇑ιh = cf.ι)
    (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    (hsc : rn'.scale = rn.scale) (hlc : rn'.lc = rn.lc) (hsp : rn'.splitAt = rn.splitAt)
    (hshf : rn.shift = []) (hshf' : rn'.shift = [])
    (hc0 : rn.charged = []) (hc0' : rn'.charged = [])
    (hreg : IsRegularTowerK b.s.T) (hsh : ∀ y ∈ b.s.sh, y = 0)
    (hind : QIndep (fun j : Fin (b.L.map (·.a cf.σ)).length => LvlK.cst 0 ((b.L.map (·.a cf.σ)).get j)))
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hmirlen : ∀ m ∈ b.m0, m.2.2.length = b.L.length)
    (hed : (∃ a, b1.L = b.L ++ [LedgerE.expK b.L.length a]) →
      lookD rn'.ediv p 1 = lookD rn.ediv p 1 * lookD fd b.L.length 1)
    (hokE : ∀ a, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.expK b.L.length a]))
    (hlogN : isLogAt b1.L b.L.length = true → lookD fd b.L.length 1 = 1)
    (hokL : isLogAt b1.L b.L.length = true →
      ∀ y, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.logK b.L.length 1 y false]))
    (hsplit : ∀ κ, κ ≠ 0 → cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) (rebaseMap cf fd κ) =
      (cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) κ).map
        (fun r => (rebaseMap cf fd r.1, scaleEx fd (exOf cf.σ b.L) r.2)))
    (hrel : ∀ κ0, relC cf ((lgOf b.L).map fun p => (p.1, rebaseMap cf fd p.2)) (rebaseMap cf fd κ0) =
      relC cf (lgOf b.L) κ0)
    (hW1 : anyW b1 = false)
    (h : bstep cf rn sub sub0 b p = .go b1) :
    bstep cf rn' sub sub0 (b.mapRebase cf fd) p = .go (b1.mapRebase cf fd) := by
  cases hn : sub[p]? with
  | none =>
    unfold bstep at h; simp only [hn] at h; cases h
  | some node =>
    cases node with
    | exp c =>
      exact bstep_exp_mapRebase hR ιh hιh hfdk hnd hsc hlc hsp hc0 hc0' hreg hsh hind hok hmir hmirlen hed hokE hn h
    | log c =>
      exact bstep_log_mapRebase hR hfdk hsp hshf hshf' hreg hok hlogN hokL hmir hmirlen hsplit
        hrel hn hW1 h
    | _ =>
      exact bstep_plain_mapRebase hR hfdk hok hmir hn (fun _ h' => by cases h') (fun _ h' => by cases h') h


/-- (option (a′)) **The step lemma on charged runs:** when the uncharged step does not re-base (no
guard fires at `p`), and `p`'s charge is the same in both runs, the re-based state steps to the
re-based result. -/
theorem bstep_mapRebase_ch {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ}
    (hR : RebaseCtx cf sub) (ιh : K₀ →+* K) (hιh : ⇑ιh = cf.ι)
    (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    (hsc : rn'.scale = rn.scale) (hlc : rn'.lc = rn.lc) (hsp : rn'.splitAt = rn.splitAt)
    (hshf : rn.shift = []) (hshf' : rn'.shift = [])
    (hreg : IsRegularTowerK b.s.T) (hsh : ∀ y ∈ b.s.sh, y = 0)
    (hind : QIndep (fun j : Fin (b.L.map (·.a cf.σ)).length => LvlK.cst 0 ((b.L.map (·.a cf.σ)).get j)))
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hmirlen : ∀ m ∈ b.m0, m.2.2.length = b.L.length)
    (hed : (∃ a, b1.L = b.L ++ [LedgerE.expK b.L.length a]) →
      lookD rn'.ediv p 1 = lookD rn.ediv p 1 * lookD fd b.L.length 1)
    (hokE : ∀ a, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.expK b.L.length a]))
    (hlogN : isLogAt b1.L b.L.length = true → lookD fd b.L.length 1 = 1)
    (hokL : isLogAt b1.L b.L.length = true →
      ∀ y, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.logK b.L.length 1 y false]))
    (hsplit : ∀ κ, κ ≠ 0 → cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) (rebaseMap cf fd κ) =
      (cf.ops.splitSym ((exOf cf.σ b.L).map (·.2)) κ).map
        (fun r => (rebaseMap cf fd r.1, scaleEx fd (exOf cf.σ b.L) r.2)))
    (hrel : ∀ κ0, relC cf ((lgOf b.L).map fun p => (p.1, rebaseMap cf fd p.2)) (rebaseMap cf fd κ0) =
      relC cf (lgOf b.L) κ0)
    (hW1 : anyW b1 = false)
    (hgf : (bstep cf { rn with charged := [] } sub sub0 b p).isRE = false)
    (h : bstep cf rn sub sub0 b p = .go b1) :
    bstep cf rn' sub sub0 (b.mapRebase cf fd) p = .go (b1.mapRebase cf fd) := by
  rw [bstep_charged_irrel hgf] at h
  have h' := bstep_mapRebase (rn := { rn with charged := [] }) (rn' := { rn' with charged := [] })
    hR ιh hιh hfdk hnd hsc hlc hsp hshf hshf' rfl rfl hreg hsh hind hok hmir hmirlen hed hokE hlogN
    hokL hsplit hrel hW1 h
  rw [bstep_charged_irrel (by rw [h']; rfl), h']

end Risch.TB
