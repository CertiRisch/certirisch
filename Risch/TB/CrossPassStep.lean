import Risch.TB.CrossPass

/-!
# Known debt 27 (ADR 0051, the restart alternative): one builder step after a re-basing

`bstep` on the re-based state, with the refined divisors, gives the re-based result of the original
step, when the original step continues the pass.
-/

namespace Risch.TB

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- A lawful re-basing on any ledger whose entries are at their indices and whose re-based entries
are exp entries (keys beyond the ledger are allowed: entries the pass creates later). -/
theorem rebaseOK_gen {cf : BCfg K₀ K} (h : RebaseLawful cf) {fd : List (ℕ × ℕ)}
    (hnd : (fd.map (·.1)).Nodup) (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2)
    {L : List (LedgerE K)} (hidx : ∀ (i : ℕ) (e : LedgerE K), L[i]? = some e → e.idx = i)
    (hlog : ∀ jd ∈ fd, isLogAt L jd.1 = false) :
    RebaseOK (rebaseMap cf fd) cf.σ fd L := by
  intro i e he
  refine ⟨lookD_pos fd (fun jd h' => (hfdk jd h').2) i, ?_, fun i' c bb ab hab => ?_⟩
  · rw [hidx i e he]
    by_cases hi : i < cf.σ.length
    · exact rebaseMap_sym cf h fd hnd hfdk i hi
    · have h0 : cf.σ.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
      rw [h0, ← rebaseRH_coe cf h fd, map_zero,
        zero_pow (Nat.pos_iff_ne_zero.mp (lookD_pos fd (fun jd h' => (hfdk jd h').2) i))]
  · subst hab
    apply lookD_not_mem
    intro hm
    obtain ⟨jd, hjd, hji⟩ := List.mem_map.mp hm
    have := hlog jd hjd
    rw [hji] at this
    simp [isLogAt, he] at this


/-! ## The re-based record's readings (for any `f` that is a ring hom's coercion) -/

theorem rec_get (f : K → K) (n : ℕ) (T : TowerK K n) (val : List (ℕ × LvlK K n)) (sh sh' : List K)
    (q : ℕ) :
    StC.get ⟨n, TowerK.mapF f T, val.map (fun pv => (pv.1, LvlK.mapF f n pv.2)), sh'⟩ q =
      (StC.get ⟨n, T, val, sh⟩ q).map (LvlK.mapF f n) := by
  unfold StC.get
  simp only [List.find?_map, Option.map_map]
  rfl

theorem rec_spanQS_w (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) {n : ℕ} (T : TowerK K n)
    (hreg : IsRegularTowerK T) (v : LvlK K n) :
    spanQS (TowerK.mapF f T).w ((TowerK.mapF f T).D (LvlK.mapF f n v)) = spanQS T.w (T.D v) := by
  obtain ⟨φ, rfl⟩ := hf
  have hw : (TowerK.mapF φ T).w = fun j => LvlK.mapF φ n (T.w j) := funext (TowerK.mapF_w φ T)
  rw [hw, ← TowerK.mapF_D, spanQS_mapF φ (w_QIndep T hreg)]

theorem rec_spanQS_wlog (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) {n : ℕ} (T : TowerK K n)
    (hreg : IsRegularTowerK T) (v : LvlK K n) :
    spanQS (TowerK.mapF f T).w ((TowerK.mapF f T).D (LvlK.mapF f n v) / LvlK.mapF f n v) =
      spanQS T.w (T.D v / v) := by
  obtain ⟨φ, rfl⟩ := hf
  have hw : (TowerK.mapF φ T).w = fun j => LvlK.mapF φ n (T.w j) := funext (TowerK.mapF_w φ T)
  rw [hw, ← TowerK.mapF_D, ← LvlK.mapRH_coe, ← map_div₀, LvlK.mapRH_coe,
    spanQS_mapF φ (w_QIndep T hreg)]

theorem rec_shK (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (n : ℕ) (T T' : TowerK K n)
    (val val' : List (ℕ × LvlK K n)) (sh : List K) (k : List ℤ) :
    StC.shK ⟨n, T', val', sh.map f⟩ k = f (StC.shK ⟨n, T, val, sh⟩ k) := by
  obtain ⟨φ, rfl⟩ := hf
  exact (StC.shK_mapK φ ⟨n, T, val, sh⟩ k)

theorem rec_constOfK (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) {n : ℕ} (v w : LvlK K n)
    (hw : LvlK.mapF f n w = w) :
    constOfK (LvlK.mapF f n v - w) = (constOfK (v - w)).map f := by
  obtain ⟨φ, rfl⟩ := hf
  rw [← hw, ← LvlK.mapRH_coe, ← map_sub, LvlK.mapRH_coe, constOfK_mapF, hw]

theorem rec_get0 (f : K → K) (fd : List (ℕ × ℕ)) (n : ℕ) (T T' : TowerK K n)
    (val val' : List (ℕ × LvlK K n)) (sh sh' : List K) (anns anns' : List (ℕ × AnnC K))
    (L L' : List (LedgerE K)) (epos isExpG gposG : List ℕ) (isExp isExp' : List Bool)
    (ev : List (ℕ × List ℚ × ℕ × ℕ)) (m0 : Option (Mirror K₀)) (base base' : List (Piece K × Bool))
    (q : ℕ) :
    BSt.get0 (⟨⟨n, T', val', sh'⟩, anns', L', epos, isExp', gposG, ev,
      m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
        LedgerE.mapRebase id fd m.2.2)), base'⟩ : BSt K₀ K) q =
    BSt.get0 (⟨⟨n, T, val, sh⟩, anns, L, isExpG, isExp, gposG, ev, m0, base⟩ : BSt K₀ K) q := by
  unfold BSt.get0
  cases m0 <;> rfl

theorem rec_polyX (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (n : ℕ) :
    PolyLv.mapF f (n + 1) (CompPoly.CPolynomial.X : Poly (LvlK K n)) = CompPoly.CPolynomial.X := by
  obtain ⟨φ, rfl⟩ := hf
  exact PolyLv.mapF_X φ n

theorem genERebase_zero {σ : List K} {L : List (LedgerE K)} (epos : List ℕ)
    (hind : QIndep (fun j : Fin (L.map (·.a σ)).length => LvlK.cst 0 ((L.map (·.a σ)).get j))) :
    genERebase σ L epos 0 = none := by
  unfold genERebase
  dsimp only
  cases h : spanQS (k := 0) (fun j : Fin (L.map (·.a σ)).length => LvlK.cst 0 ((L.map (·.a σ)).get j))
      (LvlK.cst 0 0) with
  | none => rfl
  | some r =>
    have hr := (spanQS_spec _ _).1 r h
    have h0 : r = fun _ => 0 := by
      apply hind
      rw [hr]; unfold combQK; simp
    subst h0
    simp

theorem getD_map_zero (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (o : Option K) :
    (o.map f).getD 0 = f (o.getD 0) := by
  obtain ⟨φ, rfl⟩ := hf
  cases o <;> simp

theorem rec_sub (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (x y : K) : f x - f y = f (x - y) := by
  obtain ⟨φ, rfl⟩ := hf
  rw [map_sub]

theorem rec_zero (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) : f 0 = 0 := by
  obtain ⟨φ, rfl⟩ := hf
  rw [map_zero]

theorem rec_shK_fold (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (sh : List K) (k : List ℤ) :
    (k.zip (sh.map f)).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 =
      f ((k.zip sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0) := by
  obtain ⟨φ, rfl⟩ := hf
  rw [shK_fold, List.zip_map_right]

theorem fold_sh_zero (sh : List K) (hsh : ∀ y ∈ sh, y = 0) (k : List ℤ) :
    (k.zip sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 = 0 := by
  induction k generalizing sh with
  | nil => simp
  | cons z k ih =>
    cases sh with
    | nil => simp
    | cons y sh =>
      simp only [List.zip_cons_cons, List.foldr_cons]
      rw [hsh y List.mem_cons_self, ih sh (fun x hx => hsh x (List.mem_cons_of_mem _ hx))]
      simp

/-- The genE branch's last step: `apply` with the new level's piece `X`, re-based. -/
theorem genE_apply_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    (hR : RebaseCtx cf sub) {fd : List (ℕ × ℕ)} {b b' : BSt K₀ K} {p : ℕ} {a a' : AnnC K}
    (ha' : a' = AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) a)
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hok0 : ∀ x ∈ a0, RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2)
    (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length)
    (hb' : b.apply cf sub sub0 p a b.L a0 (some true) b.ev b.epos b.base = .go b') :
    (match (b.mapRebase cf fd).apply cf sub sub0 p a'
        (LedgerE.mapRebase (rebaseMap cf fd) fd b.L)
        (a0.map fun x => (AnnC.mapRebase id fd id x.1, LedgerE.mapRebase id fd x.2)) (some true)
        b.ev b.epos (b.base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)) with
      | .go b'' => BR.go ⟨b''.s, b''.anns, b''.L, b''.epos, b''.isExp, b''.gpos, b''.ev, b''.m0,
          b''.base ++ [(⟨b.s.n + 1, (CompPoly.CPolynomial.X : Poly (LvlK K b.s.n))⟩, true)]⟩
      | r => r) =
      BR.go (BSt.mapRebase cf fd ⟨b'.s, b'.anns, b'.L, b'.epos, b'.isExp, b'.gpos, b'.ev, b'.m0,
        b'.base ++ [(⟨b.s.n + 1, (CompPoly.CPolynomial.X : Poly (LvlK K b.s.n))⟩, true)]⟩) := by
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, rebaseRH_coe cf hR.1 fd⟩
  subst ha'
  rw [apply_mapRebase hR hok hok0 hfd hb']
  simp only [BSt.mapRebase, List.map_append, List.map_cons, List.map_nil, rec_polyX _ hf]

theorem rec_constOfK_combZ (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) {n : ℕ} (T : TowerK K n)
    (v : LvlK K n) (k : Fin n → ℤ) :
    constOfK (LvlK.mapF f n v - combZ k (TowerK.mapF f T).theta) =
      (constOfK (v - combZ k T.theta)).map f := by
  obtain ⟨φ, rfl⟩ := hf
  have hth : (TowerK.mapF φ T).theta = fun j => LvlK.mapF φ n (T.theta j) :=
    funext fun j => theta_mapK φ T j
  rw [hth, ← combZ_mapK, ← LvlK.mapRH_coe, ← map_sub, LvlK.mapRH_coe, constOfK_mapF]

theorem rec_add (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (x y : K) : f x + f y = f (x + y) := by
  obtain ⟨φ, rfl⟩ := hf
  rw [map_add]

theorem rec_div_nat (f : K → K) (hf : ∃ φ : K →+* K, ⇑φ = f) (x : K) (d : ℕ) :
    f (x / (d : K)) = f x / (d : K) := by
  obtain ⟨φ, rfl⟩ := hf
  rw [map_div₀, map_natCast]

/-- **The new exp entry after the re-basing**: created divided by the refined divisor `e'`. -/
theorem newE_mapRebase {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    (hR : RebaseCtx cf sub) {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {k : List ℤ} {Q : K}
    {e e' : ℕ} (he' : e' = e * lookD fd b.L.length 1)
    {a0 a0' : Option (AnnC K₀ × List (LedgerE K₀))}
    (ha0' : a0' = a0.map fun x => (AnnC.mapRebase id fd id x.1, LedgerE.mapRebase id fd x.2))
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.expK b.L.length (Q / (e : K))]))
    (hok0 : ∀ x ∈ a0, RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2)
    (hfd : ∀ jd ∈ fd, jd.1 < cf.σ.length)
    (h : b.apply cf sub sub0 p (.rwE k (unitV (b.L ++ [LedgerE.expK b.L.length (Q / (e : K))]).length b.L.length e))
      (b.L ++ [LedgerE.expK b.L.length (Q / (e : K))]) a0 none b.ev (b.epos ++ [p]) b.base = .go b1) :
    (b.mapRebase cf fd).apply cf sub sub0 p
      (.rwE k (unitV ((b.mapRebase cf fd).L ++ [LedgerE.expK (b.mapRebase cf fd).L.length
        (rebaseMap cf fd Q / (e' : K))]).length (b.mapRebase cf fd).L.length e'))
      ((b.mapRebase cf fd).L ++ [LedgerE.expK (b.mapRebase cf fd).L.length (rebaseMap cf fd Q / (e' : K))]) a0' none
      (b.mapRebase cf fd).ev ((b.mapRebase cf fd).epos ++ [p]) (b.mapRebase cf fd).base =
      .go (b1.mapRebase cf fd) := by
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, rebaseRH_coe cf hR.1 fd⟩
  have hap := apply_mapRebase hR hok hok0 hfd h
  have hD : 0 < lookD fd b.L.length 1 :=
    (hok b.L.length (LedgerE.expK b.L.length (Q / (e : K))) (by simp)).1
  subst ha0'
  convert hap using 2
  all_goals first | rfl | skip
  · simp only [AnnC.mapRebase, scaleV_unitV, mapRebase_L_length, List.length_append,
      List.length_singleton, he']
    push_cast; rfl
  · rw [mapRebase_append_single, mapRebase_L, mapRebase_length]
    simp only [LedgerE.reb, he']
    rw [rec_div_nat _ hf]
    push_cast
    rw [div_div]

theorem isLogAt_append_lt' {X : Type} {L : List (LedgerE X)} {R : List (LedgerE X)} {i : ℕ}
    (hi : i < L.length) : isLogAt (L ++ R) i = isLogAt L i := by
  unfold isLogAt; rw [List.getElem?_append_left hi]

theorem apply_fields_cs {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)}
    {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') :
    visitC cf.σ L sub b.s p a = .ok b'.s ∧ b'.anns = b.anns ++ [(p, a)] ∧ b'.L = L := by
  unfold BSt.apply at h
  cases hv : visitC cf.σ L sub b.s p a with
  | error m => rw [hv] at h; cases h
  | ok s' => rw [hv] at h; cases h; exact ⟨rfl, rfl, rfl⟩

theorem StC.mapK_T (f : K → K) (s : StC K) : (s.mapK f).T = TowerK.mapF f s.T := rfl
theorem StC.mapK_n (f : K → K) (s : StC K) : (s.mapK f).n = s.n := rfl

attribute [local irreducible] BSt.apply in
/-- **The cross-pass step at an exp position**: the re-based state with the refined divisors steps to
the re-based result. Hypotheses: a lawful re-basing (`RebaseCtx`, `ι` a ring hom), the pass-1
invariants the step reads (a regular tower, zero shifts, unique ledger coordinates, the ledger and
its mirror re-based lawfully), and the refined divisor at `p`. -/
theorem bstep_exp_mapRebase {cf : BCfg K₀ K} {rn rn' : BRun K} {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {fd : List (ℕ × ℕ)} {b b1 : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hR : RebaseCtx cf sub) (ιh : K₀ →+* K) (hιh : ⇑ιh = cf.ι)
    (hfdk : ∀ jd ∈ fd, jd.1 < cf.σ.length ∧ 0 < jd.2) (hnd : (fd.map (·.1)).Nodup)
    (hsc : rn'.scale = rn.scale) (hlc : rn'.lc = rn.lc)
    (hsp : rn'.splitAt = rn.splitAt)
    (hc0 : rn.charged = []) (hc0' : rn'.charged = []) (hreg : IsRegularTowerK b.s.T) (hsh : ∀ y ∈ b.s.sh, y = 0)
    (hind : QIndep (fun j : Fin (b.L.map (·.a cf.σ)).length => LvlK.cst 0 ((b.L.map (·.a cf.σ)).get j)))
    (hok : RebaseOK (rebaseMap cf fd) cf.σ fd b.L)
    (hmir : ∀ m ∈ b.m0, ∀ i, isLogAt m.2.2 i = true → isLogAt b.L i = true)
    (hmirlen : ∀ m ∈ b.m0, m.2.2.length = b.L.length)
    (hed : (∃ a, b1.L = b.L ++ [LedgerE.expK b.L.length a]) →
      lookD rn'.ediv p 1 = lookD rn.ediv p 1 * lookD fd b.L.length 1)
    (hokN : ∀ a, RebaseOK (rebaseMap cf fd) cf.σ fd (b.L ++ [LedgerE.expK b.L.length a]))
    (hn : sub[p]? = some (.exp c)) (h : bstep cf rn sub sub0 b p = .go b1) :
    bstep cf rn' sub sub0 (b.mapRebase cf fd) p = .go (b1.mapRebase cf fd) := by
  obtain ⟨hl, hσJ, hsub⟩ := hR
  have hψ := rebaseRH_coe cf hl fd
  have hf : ∃ φ : K →+* K, ⇑φ = rebaseMap cf fd := ⟨_, hψ⟩
  have hfd' : ∀ jd ∈ fd, jd.1 < cf.σ.length := fun jd h' => (hfdk jd h').1
  obtain ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ := b
  rw [show BSt.mapRebase cf fd ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩ =
      ⟨⟨n, TowerK.mapF (rebaseMap cf fd) T,
        val.map (fun pv => (pv.1, LvlK.mapF (rebaseMap cf fd) n pv.2)), sh.map (rebaseMap cf fd)⟩,
        anns.map (fun pa => (pa.1, AnnC.mapRebase (rebaseMap cf fd) fd (LW.mapK (rebaseMap cf fd)) pa.2)),
        LedgerE.mapRebase (rebaseMap cf fd) fd L, epos, isExp, gpos, ev,
        m0.map (fun m => (m.1, m.2.1.map (fun pa => (pa.1, AnnC.mapRebase id fd id pa.2)),
          LedgerE.mapRebase id fd m.2.2)),
        base.map fun pc => (⟨pc.1.1, PolyLv.mapF (rebaseMap cf fd) pc.1.1 pc.1.2⟩, pc.2)⟩ from rfl]
  unfold bstep at h ⊢
  simp only [hn] at h ⊢
  -- (option (a′)) on uncharged runs both guards are open
  simp only [hc0, hc0', List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h ⊢
  try dsimp only at h ⊢
  rw [rec_get (rebaseMap cf fd) n T val sh]
  cases hv : StC.get ⟨n, T, val, sh⟩ (posOf sub c) with
  | none => simp only [hv] at h; cases h
  | some v =>
    simp only [hv] at h
    simp only [Option.map_some]
    have hspan := rec_spanQS_w (rebaseMap cf fd) hf T hreg v
    split
    · rename_i hs'
      have hs : spanQS T.w (T.D v) = none := hspan.symm.trans hs'
      simp only [hs] at h
      have hc : ∀ v0, constOfK (LvlK.mapF (rebaseMap cf fd) n v - LvlK.mapF cf.ι n v0) =
          (constOfK (v - LvlK.mapF cf.ι n v0)).map (rebaseMap cf fd) := fun v0 =>
        rec_constOfK (rebaseMap cf fd) hf v _ (psi_iota_lvl hl hfd' ιh hιh n v0)
      -- the dropped constant, re-based
      have hq : ∀ G : Option (LvlK K₀ n),
          (G.bind fun a => constOfK (LvlK.mapF (rebaseMap cf fd) n v - LvlK.mapF cf.ι n a)).getD 0 =
            rebaseMap cf fd ((G.bind fun a => constOfK (v - LvlK.mapF cf.ι n a)).getD 0) := by
        intro G; cases G with
        | none => exact (rec_zero _ hf).symm
        | some a => simp only [Option.bind_some]; rw [hc]; exact getD_map_zero _ hf _
      dsimp only [BSt.get0, StC.shK] at h ⊢
      simp only [Option.bind_map, Function.comp_def, hlc, hsc] at ⊢
      split at h
      · cases h
      rename_i hg
      split
      · rename_i upd hg'
        exfalso
        rw [hq, rec_shK_fold (rebaseMap cf fd) hf, rec_sub (rebaseMap cf fd) hf,
          genERebase_mapRebase hl hok hind epos hg] at hg'
        cases hg'
      rename_i hg'
      have hsh0 := fold_sh_zero sh hsh
      have hsh0' := fold_sh_zero (sh.map (rebaseMap cf fd)) (by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; rw [hsh x hx]; exact rec_zero _ hf)
      simp only [hsh0, hsh0', sub_zero] at h ⊢
      rw [hq, rec_shK_fold (rebaseMap cf fd) hf, rec_sub (rebaseMap cf fd) hf] at hg'
      have hz0 : solveZ cf.σ (LedgerE.mapRebase (rebaseMap cf fd) fd L) 0 =
          (solveZ cf.σ L 0).map (scaleV fd) := by
        have := solveZ_mapRebase (L := L) (Q := 0) hl hok hind epos (genERebase_zero epos hind)
        rwa [rec_zero _ hf] at this
      simp only [hsh0, sub_zero] at hg
      have hz1 := solveZ_mapRebase (L := L) hl hok hind epos hg
      have hq0 : rebaseMap cf fd 0 = 0 := rec_zero _ hf
      simp only [hq, hz0, hz1, hq0]
      generalize ((m0.bind fun m => if h : m.1.n = n then Option.map (fun x => h ▸ x)
        (m.1.get (posOf sub c)) else none).bind fun a => constOfK (v - LvlK.mapF cf.ι n a)).getD 0 = Q1
        at h ⊢
      have hok0 : ∀ x ∈ (Option.map (fun x => x.2.2) m0), RebaseOK (RingHom.id K₀)
          (List.replicate cf.J 0) fd x := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Option.mem_map.mp hx
        exact rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2))
          (fun i hi => lookD_log_one hok (hmir m hm i hi))
      cases ho1 : solveZ cf.σ L Q1 with
      | some m =>
        simp only [ho1, Option.map_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h ⊢
        split at h
        · rename_i b' hb'
          cases h
          cases m0 <;>
          exact genE_apply_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, _, base⟩)
            ⟨hl, hσJ, hsub⟩ rfl hok (by simpa using hok0) hfd' hb'
        · rename_i r hr; exact (hr _ h).elim
      | none =>
        cases ho2 : solveZ cf.σ L 0 with
        | none =>
          simp only [ho1, ho2, Option.map_none, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
          cases h
        | some m =>
          simp only [ho1, ho2, Option.map_some, Option.map_none, HOrElse.hOrElse, OrElse.orElse,
            Option.orElse] at h ⊢
          split at h
          · rename_i b' hb'
            cases h
            cases m0 <;>
            exact genE_apply_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, _, base⟩)
              ⟨hl, hσJ, hsub⟩ (by simp only [AnnC.mapRebase, hq0]) hok (by simpa using hok0) hfd' hb'
          · rename_i r hr; exact (hr _ h).elim
    · rename_i r' hs'
      have hs : spanQS T.w (T.D v) = some r' := hspan.symm.trans hs'
      simp only [hs] at h
      simp only [hsp] at ⊢
      split at h
      · cases h
      rename_i c1
      split at h
      · split at h <;> cases h
      rename_i c2
      split at h
      · cases h
      rename_i c3
      rw [if_neg c1, if_neg c2, if_neg c3]
      simp only [rec_constOfK_combZ (rebaseMap cf fd) hf T v]
      cases hcq : constOfK (v - combZ (vecOf (List.map (fun j => (r' j).num) (List.finRange n)) n) T.theta) with
      | none => simp only [hcq] at h; cases h
      | some q =>
        simp only [hcq] at h
        simp only [Option.map_some]
        have hsh0 := fold_sh_zero sh hsh
        have hsh0' := fold_sh_zero (sh.map (rebaseMap cf fd)) (by
          intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; rw [hsh x hx]; exact rec_zero _ hf)
        simp only [StC.shK, hsh0, hsh0', add_zero] at h ⊢
        rcases ledger_coords_mapRebase (L := L) hl hok hind q with ⟨h1, h2⟩ | ⟨r0, r0', h1, h2, hrr⟩
        · simp only [h1] at h
          simp only [h2]
          by_cases hJ : L.length < cf.J
          · rw [if_pos hJ] at h
            have hed' := hed ⟨_, (apply_fields_cs h).2.2⟩
            rw [if_pos (show (LedgerE.mapRebase (rebaseMap cf fd) fd L).length < cf.J by
              rw [mapRebase_length]; exact hJ)]
            refine newE_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩)
              ⟨hl, hσJ, hsub⟩ hed' ?_ (hokN _) ?_ hfd' h
            · cases m0 with
              | none => rfl
              | some m =>
                have hlen := hmirlen m rfl
                simp only [Option.map_some, BSt.get0, Option.bind_some, Option.map_map]
                split
                · rename_i hn'
                  simp only [bind, Option.bind, Option.map, pure]
                  split
                  · rename_i hx; simp only [hx]
                  · rename_i v0 hx
                    simp only [hx]
                    simp only [AnnC.mapRebase, scaleV_unitV, mapRebase_length, List.length_append,
                      List.length_singleton, hed']
                    cases hX : constOfK (v0 - combZ (vecOf (List.map (fun j => (r' j).num)
                        (List.finRange n)) n) (hn' ▸ m.1.T.theta)) with
                    | none => simp only [hX, dif_pos hn']
                    | some q0 =>
                      simp only [hX, dif_pos hn', mapRebase_append_single, LedgerE.reb, hlen, id]
                      push_cast
                      rw [div_div, scaleV_unitV]

                · rfl
            · intro x hx
              cases m0 with
              | none => simp at hx
              | some m =>
                have hlen := hmirlen m rfl
                have hlogm := hmir m rfl
                rw [Option.mem_def] at hx
                simp only [Option.map_some, bind, Option.bind, pure] at hx
                split at hx
                · cases hx
                · split at hx
                  · beta_reduce at hx
                    split at hx
                    · cases hx
                    · rename_i q0 _
                      simp only [Option.mem_def, Option.some.injEq] at hx
                      subst hx
                      refine rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2)) ?_
                      intro i hi
                      by_cases hil : i < m.2.2.length
                      · rw [isLogAt_append_lt' hil] at hi
                        exact lookD_log_one hok (hlogm i hi)
                      · exfalso
                        simp only [isLogAt] at hi
                        rw [List.getElem?_append_right (by omega)] at hi
                        cases hi' : ([LedgerE.expK L.length _] : List (LedgerE K₀))[i - m.2.2.length]? with
                        | none => rw [hi'] at hi; cases hi
                        | some e =>
                          rw [hi'] at hi
                          have := List.mem_of_getElem? hi'
                          simp at this; subst this; cases hi
                  · cases hx
          · rw [if_neg hJ] at h; cases h
        · simp only [h1] at h
          simp only [h2]
          have hlen' : ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length =
              (L.map (·.a cf.σ)).length := by simp [mapRebase_length]
          have hrr' : ∀ j' : Fin ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length,
              r0' j' = r0 (Fin.cast hlen' j') * ((lookD fd j' 1 : ℕ) : ℚ) := by
            intro j'; have := hrr (Fin.cast hlen' j'); simpa using this
          by_cases hall : ∀ j, (r0 j).den = 1
          · have hfr : (List.finRange (L.map (·.a cf.σ)).length).filter (fun j => (r0 j).den ≠ 1) = [] := by
              rw [List.filter_eq_nil_iff]; intro j _; simpa using hall j
            have hfr' : (List.finRange ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length).filter
                (fun j => (r0' j).den ≠ 1) = [] := by
              rw [List.filter_eq_nil_iff]; intro j _
              simp only [decide_eq_true_eq, not_not]; rw [hrr']; exact den_mul_nat _ _ (hall _)
            rw [if_pos hfr] at h
            rw [if_pos hfr']
            have hm' : (List.finRange ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map (·.a cf.σ)).length).map
                (fun j => (r0' j).num) =
                scaleV fd ((List.finRange (L.map (·.a cf.σ)).length).map fun j => (r0 j).num) := by
              apply List.ext_getElem (by simp [scaleV_length, hlen'])
              intro i h1' h2'
              simp only [List.getElem_map, List.getElem_finRange, scaleV, List.getElem_zipIdx, zero_add]
              rw [hrr', num_mul_nat _ _ (hall _)]
              rfl
            have hok0 : ∀ x ∈ (Option.map (fun x => ((AnnC.rwE (List.map (fun j => (r' j).num) (List.finRange n))
                ((List.finRange (L.map (·.a cf.σ)).length).map fun j => (r0 j).num) : AnnC K₀), x))
                (Option.map (fun x => x.2.2) m0)), RebaseOK (RingHom.id K₀) (List.replicate cf.J 0) fd x.2 := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hx
              obtain ⟨m, hm, rfl⟩ := Option.mem_map.mp hy
              exact rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2))
                (fun i hi => lookD_log_one hok (hmir m hm i hi))
            convert apply_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩)
              ⟨hl, hσJ, hsub⟩ hok hok0 hfd' h using 2
            all_goals first | rfl | skip
            · simp only [AnnC.mapRebase, hm']
            · cases m0 with
              | none => rfl
              | some m => simp only [Option.map_some, AnnC.mapRebase, hm']
          · push Not at hall
            obtain ⟨j0, hj0⟩ := hall
            have hfr : (List.finRange (L.map (·.a cf.σ)).length).filter (fun j => (r0 j).den ≠ 1) ≠ [] :=
              List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j0, by simpa using hj0⟩)
            rw [if_neg hfr] at h
            split at h
            · cases h
            rename_i hlg
            -- a fractional coordinate on a log entry: it stays fractional after the re-basing
            have hlg2 : ∃ j, (r0 j).den ≠ 1 ∧ isLogAt L j = true := by
              by_contra hno; push Not at hno; apply hlg
              simp only [Bool.not_eq_true', List.any_eq_false]
              intro i hi; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
              simpa using hno i hi
            obtain ⟨j, hj, hjl⟩ := hlg2
            have hD := lookD_log_one hok hjl
            have hmem : Fin.cast hlen'.symm j ∈ (List.finRange ((LedgerE.mapRebase (rebaseMap cf fd) fd L).map
                (·.a cf.σ)).length).filter (fun j => (r0' j).den ≠ 1) := by
              simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
              rw [hrr']; simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast, hD, Nat.cast_one, mul_one]
              exact hj
            rw [if_neg (List.ne_nil_of_mem hmem)]
            rw [if_neg (by
              simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true]
              exact ⟨_, hmem, by simp only [Fin.val_cast]; rw [isLogAt_mapRebase]; exact hjl⟩)]
            by_cases hJ : L.length < cf.J
            · rw [if_pos hJ] at h
              have hed' := hed ⟨_, (apply_fields_cs h).2.2⟩
              rw [if_pos (show (LedgerE.mapRebase (rebaseMap cf fd) fd L).length < cf.J by
                rw [mapRebase_length]; exact hJ)]
              refine newE_mapRebase (b := ⟨⟨n, T, val, sh⟩, anns, L, epos, isExp, gpos, ev, m0, base⟩)
                ⟨hl, hσJ, hsub⟩ hed' ?_ (hokN _) ?_ hfd' h
              · cases m0 with
                | none => rfl
                | some m =>
                  have hlen := hmirlen m rfl
                  simp only [Option.map_some, BSt.get0, Option.bind_some, Option.map_map]
                  split
                  · rename_i hn'
                    simp only [bind, Option.bind, Option.map, pure]
                    split
                    · rename_i hx; simp only [hx]
                    · rename_i v0 hx
                      simp only [hx]
                      simp only [AnnC.mapRebase, scaleV_unitV, mapRebase_length, List.length_append,
                        List.length_singleton, hed']
                      cases hX : constOfK (v0 - combZ (vecOf (List.map (fun j => (r' j).num)
                          (List.finRange n)) n) (hn' ▸ m.1.T.theta)) with
                      | none => simp only [hX, dif_pos hn']
                      | some q0 =>
                        simp only [hX, dif_pos hn', mapRebase_append_single, LedgerE.reb, hlen, id]
                        push_cast
                        rw [div_div, scaleV_unitV]

                  · rfl
              · intro x hx
                cases m0 with
                | none => simp at hx
                | some m =>
                  have hlen := hmirlen m rfl
                  have hlogm := hmir m rfl
                  rw [Option.mem_def] at hx
                  simp only [Option.map_some, bind, Option.bind, pure] at hx
                  split at hx
                  · cases hx
                  · split at hx
                    · beta_reduce at hx
                      split at hx
                      · cases hx
                      · rename_i q0 _
                        simp only [Option.mem_def, Option.some.injEq] at hx
                        subst hx
                        refine rebaseOK_mirror cf.J fd _ (lookD_pos fd (fun jd h' => (hfdk jd h').2)) ?_
                        intro i hi
                        by_cases hil : i < m.2.2.length
                        · rw [isLogAt_append_lt' hil] at hi
                          exact lookD_log_one hok (hlogm i hi)
                        · exfalso
                          simp only [isLogAt] at hi
                          rw [List.getElem?_append_right (by omega)] at hi
                          cases hi' : ([LedgerE.expK L.length _] : List (LedgerE K₀))[i - m.2.2.length]? with
                          | none => rw [hi'] at hi; cases hi
                          | some e =>
                            rw [hi'] at hi
                            have := List.mem_of_getElem? hi'
                            simp at this; subst this; cases hi
                    · cases hx
            · rw [if_neg hJ] at h; cases h


end Risch.TB
