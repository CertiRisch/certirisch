import Risch.S2b.NoWitTop

/-!
# ADR 0051 S2b-P2: the free-ledger lemma

On the headline's scope the builder's ledger is free (`LedgerFree`). This file: the log half's
step, from amendment S′: when the builder's `logRel` finds no relation for a new log constant, the
constant is outside the multiplicative span of the earlier log entries (`logRel_none_sound`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0 Risch.TB.FQOps

/-- **(Amendment S′) `logRel` finding nothing certifies independence of the new entry** (for a
lawful representative and nonzero entries). -/
theorem logRel_none_sound (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J)) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0)
    (h : (opsFQ rep k J).logRel bs κ = none) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 := by
  have hchk : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome :=
    fun b hb => ⟨h0 b hb, by simp [rep?, hrep]⟩
  have hrel : (searchPt rep bs κ).bind (fun pt => relAt rep pt bs κ) = none := by
    simp only [opsFQ, Option.orElse] at h
    split at h
    · cases h
    · exact h
  unfold searchPt at hrel
  cases hfs : (List.range searchFuel).findSome? (fun n =>
      if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)
      else none) with
  | some pt =>
    rw [hfs] at hrel
    simp only [Option.orElse_some, Option.bind_some] at hrel
    obtain ⟨-, n, -, -, hn, -⟩ := List.findSome?_eq_some_iff.1 hfs
    split_ifs at hn with hc
    cases hn
    have hind : indepAt rep (ptEnum n) bs κ = true := by
      rw [hrel] at hc; simpa using hc
    have hli : (opsFQ rep k J).logIndep bs κ = true := by
      simp only [opsFQ]
      rw [Bool.or_eq_true]
      right
      unfold searchPt
      rw [hfs]
      simpa using hind
    intro m hm
    rw [logIndepFQ_sound rep k J bs κ hli m hm]; rfl
  | none =>
    rw [hfs] at hrel
    simp only [Option.orElse_none, dite_cond_eq_true (eq_true hchk), Option.bind_some] at hrel
    have hdec := decPt_spec rep bs κ hchk
    rcases Bool.or_eq_true_iff.1 hdec with h1 | h1
    · exact outSpanAt_sound rep k J _ bs κ h1
    · exfalso
      have h3 : relAt rep (decPt rep bs κ hchk) bs κ = none := hrel
      have h2 : (relAt rep (decPt rep bs κ hchk) bs κ).isSome = true := h1
      rw [h3] at h2
      cases h2


/-- What a successful `relAt` gives, with the exponents' length. -/
theorem relAt_spec' {rep : FQRep} {k : ℕ} {pt : ℕ → ℚ} {bs : List (FQ k)} {κ : FQ k} {N : ℕ}
    {m : List ℤ} (h : relAt rep pt bs κ = some (N, m)) :
    0 < N ∧ m.length = bs.length ∧
      npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := relAt_spec h
  refine ⟨h1, ?_, h2⟩
  unfold relAt at h
  cases h1' : (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => simp [h1'] at h
  | some qs =>
    simp only [h1', bind, Option.bind_some] at h
    obtain ⟨hl, -⟩ := mapM_some _ _ _ h1'
    split_ifs at h <;> try (simp at h; done)
    cases h3 : expVecs qs with
    | none => simp [h3] at h
    | some vs =>
      obtain ⟨ps, -, -, E, -, hvE⟩ := expVecs_spec h3
      simp only [h3, Option.bind_some] at h
      cases h4 : spanQS (k := 0) (fun j : Fin (vs.take bs.length).length => (vs.take bs.length).get j)
        (vs.getD bs.length 0) with
      | none => simp at h4; simp [h4] at h
      | some r =>
        rw [h4, Option.bind_some] at h
        split_ifs at h <;> try (simp at h; done)
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [List.length_map, List.length_finRange, List.length_take, hvE] at *
        simp at hl
        omega

/-- What the builder's `logRel` over `FQ` gives when it finds a relation: the builder's own check. -/
theorem logRel_some_spec {rep : FQRep} {k J : ℕ} {bs : List (FQ (k + J))} {κ : FQ (k + J)}
    {N : ℕ} {m : List ℤ} (h : (opsFQ rep k J).logRel bs κ = some (N, m)) :
    0 < N ∧ m.length = bs.length ∧
      npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 := by
  rw [logRel_eq_pointsFor] at h
  obtain ⟨-, pt, -, -, hpt, -⟩ := List.findSome?_eq_some_iff.1 h
  exact relAt_spec' hpt


section LogHalf

variable {K : Type} [Field K]

/-- Prefix independence: each entry is outside the multiplicative span of the ones before it. -/
def PrefInd (bs : List K) : Prop :=
  ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
    (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0

/-- The entry at `i` is outside the span of the others (an index-safe form, closed under `=`). -/
def IndepAt (l : List K) (i : ℕ) : Prop :=
  ∀ m : Fin l.length → ℤ, (∏ j, l.get j ^ m j) ^ 2 = 1 → ∀ hi : i < l.length, m ⟨i, hi⟩ = 0

theorem IndepAt.congr {l l' : List K} {i : ℕ} (e : l = l') (h : IndepAt l i) : IndepAt l' i := by
  subst e; exact h

theorem PrefInd.snoc {bs : List K} {κ : K} (h : PrefInd bs)
    (hκ : ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0) : PrefInd (bs ++ [κ]) := by
  intro i hi m hm
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · have e : bs.take i ++ [bs.getD i 0] = (bs ++ [κ]).take i ++ [(bs ++ [κ]).getD i 0] := by
      rw [List.take_append_of_le_length hi.le, List.getD_append _ _ _ _ hi]
    exact IndepAt.congr e (fun m hm _ => h i hi m hm) m hm _
  · have e : bs ++ [κ] = (bs ++ [κ]).take bs.length ++ [(bs ++ [κ]).getD bs.length 0] := by simp
    exact IndepAt.congr e (fun m hm _ => hκ m hm) m hm _

theorem PrefInd.indep {bs : List K} (h : PrefInd bs) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 :=
  indep_of_prefixes bs h

end LogHalf

theorem logBs_zipIdx {K : Type} : ∀ (L : List (LedgerE K)) (n : ℕ),
    ((L.zipIdx n).filterMap fun ei => match ei.1 with
      | .logK _ _ bb _ => some (ei.2, bb) | _ => none).map (·.2) = logBs L
  | [], _ => rfl
  | e :: L, n => by
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases e <;> simp [logBs, logBs_zipIdx L (n + 1)]


section Step

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **The builder's `logRel`, as the free-ledger lemma uses it:** a relation it finds passes the
builder's check, and finding none certifies the new entry outside the earlier ones' span (`FQ`:
`logRel_some_spec`, `logRel_none_sound`). -/
def LogRelOK (cf : BCfg K₀ K) : Prop :=
  (∀ (bs : List K) (κ : K) (N : ℕ) (m : List ℤ), cf.ops.logRel bs κ = some (N, m) →
    0 < N ∧ m.length = bs.length ∧
      npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2) ∧
  (∀ (bs : List K) (κ : K), cf.ops.logRel bs κ = none → (∀ x ∈ bs ++ [κ], x ≠ 0) →
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0)

theorem zip_foldr_map {lg : List (ℕ × K)} {m : List ℤ} :
    (lg.zip m).foldr (fun bm acc => zpowB bm.1.2 bm.2 * acc) 1 =
      ((lg.map (·.2)).zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1 := by
  induction lg generalizing m with
  | nil => simp
  | cons x lg ih => cases m with
    | nil => simp
    | cons y m => simp [ih]

theorem logBs_snoc_log (L : List (LedgerE K)) (i : ℕ) (c κ0 : K) (ab : Bool) :
    logBs (L ++ [LedgerE.logK i c κ0 ab]) = logBs L ++ [κ0] := by
  simp [logBs, List.filterMap_append]

theorem logBs_snoc_exp (L : List (LedgerE K)) (i : ℕ) (a : K) :
    logBs (L ++ [LedgerE.expK i a]) = logBs L := by
  simp [logBs, List.filterMap_append]

theorem new_pref {cf : BCfg K₀ K} (hok : LogRelOK cf) {L : List (LedgerE K)} {κ0 : K} (hκ0 : κ0 ≠ 0)
    (hnz : ∀ x ∈ logBs L, x ≠ 0) (hP : PrefInd (logBs L)) (hrel : cf.ops.logRel (logBs L) κ0 = none) :
    PrefInd (logBs (L ++ [LedgerE.logK L.length 1 κ0 false])) ∧
      ∀ x ∈ logBs (L ++ [LedgerE.logK L.length 1 κ0 false]), x ≠ 0 := by
  rw [logBs_snoc_log]
  have hnz' : ∀ x ∈ logBs L ++ [κ0], x ≠ 0 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hnz x hx
    · rw [List.mem_singleton.1 hx]; exact hκ0
  exact ⟨hP.snoc (hok.2 _ _ hrel hnz'), hnz'⟩

/-- **The log half's step:** a log constant's annotation keeps the log entries prefix-independent
and nonzero (no witness generator yet). -/
theorem logConstAnn_pref {cf : BCfg K₀ K} (hok : LogRelOK cf) {b : BSt K₀ K} {N : ℕ} {k : List ℤ}
    {κ : K} (hw : W0.hasW b = false) (hκ : κ ≠ 0) (hnz : ∀ x ∈ logBs b.L, x ≠ 0)
    (hP : PrefInd (logBs b.L)) {a : AnnC K} {L' : List (LedgerE K)} {isNew : Bool}
    (h : logConstAnn cf b N k κ = .ok (a, L', isNew)) :
    PrefInd (logBs L') ∧ ∀ x ∈ logBs L', x ≠ 0 := by
  have hlg := logBs_zipIdx b.L 0
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hP, hnz⟩)
    | (cases h; done)
    | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
  all_goals first
    | (rename_i hT _; exact absurd (hw.symm.trans (show W0.hasW b = true from hT)) (by decide))
    | skip
  all_goals
    rename_i hrel _
    refine new_pref hok ?_ hnz hP ?_
    · first
        | exact hκ
        | (intro h0
           have hh := (‹_ ∧ _ * _ = κ›).2
           rw [h0, zero_mul] at hh
           exact hκ hh.symm)
    · rw [← hlg]
      split at hrel
      · rename_i N2 m hs
        split_ifs at hrel with hc
        -- (the restart alternative) a checked relation always gives `some` (its normal form or itself)
        all_goals first | (cases hrel; done) | skip
        obtain ⟨h1, h2, h3⟩ := hok.1 _ _ _ _ hs
        exact absurd (decide_eq_true ⟨h1, by simpa using h2, by rw [zip_foldr_map]; exact h3⟩) hc
      · assumption


/-- **The log half's pass invariant:** the log entries are prefix-independent and nonzero. -/
def LogFr (b : BSt K₀ K) : Prop := PrefInd (logBs b.L) ∧ ∀ x ∈ logBs b.L, x ≠ 0

theorem logRw_logfr {cf : BCfg K₀ K} (hok : LogRelOK cf) {sub : List (ExprK K)}
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} (hw : W0.hasW b = false)
    (hl : LogFr b) (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : LogFr b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨-, -, hL⟩ := apply_fields h
    have hκ := kappa_ne_zero (hv _ ‹b.s.get (posOf sub c) = some _›) ‹constOfK _ = some _›
    have hh := logConstAnn_pref hok hw hκ hl.2 hl.1 ‹logConstAnn _ _ _ _ _ = Except.ok _›
    unfold LogFr
    rw [hL]
    exact ⟨hh.1, hh.2⟩

/-- **The log half along a step** (no split position, no witness generator). -/
theorem bstep_go_logfr {cf : BCfg K₀ K} (hok : LogRelOK cf) {rn : BRun K} (hsp : rn.splitAt = [])
    {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    (hw : W0.hasW b = false) (hl : LogFr b) (h : bstep cf rn sub sub0 b p = .go b') : LogFr b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (unfold LogFr; rw [(apply_fields h).2.2]; exact hl)
    | (unfold LogFr; rw [(apply_fields h).2.2, logBs_snoc_exp]; exact hl)
    | (refine logRw_logfr hok hw hl ?_ h
       intro v hv'
       revert hv'
       rw [‹b.s.get (posOf sub _) = some _›]
       intro hv'
       rw [← Option.some.inj hv']
       assumption)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       unfold LogFr
       dsimp only
       rw [(apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2]
       exact hl)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)

end Step

end Risch.S2b
