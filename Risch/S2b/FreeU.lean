import Risch.S2b.LedgerInd

/-!
# S2b: the ledger stays free along an uncharged pass (known debt 27, the restart alternative)

ADR 0051, the restart alternative (2026-12-09, option (a′)): on S2b's scope, a pass of the
uncharged run (`rn.charged = []`) keeps the ledger's exponents `ℚ`-independent. A new exp entry is
created only when its constant is outside the span: the exp rewrite's re-basing site makes a request
(no step), and fallback (a) is excluded by F1 (`frac_not_log`). A new log entry is a fresh symbol
(`sigma_notin_span`). This replaces F2's canonical forms: on a charged run the pass is the uncharged
one when no guard fires (`go_charged_eq`), which the strictly increasing claim gives.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

section Step

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

theorem div_notin_span {as : List KJ} {Q : KJ} {d : ℕ} (hd : d ≠ 0)
    (hQ : Q ∉ Submodule.span ℚ {x | x ∈ as}) : Q / (d : KJ) ∉ Submodule.span ℚ {x | x ∈ as} := by
  intro hm
  apply hQ
  have hd' : (d : KJ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have : Q = (d : ℚ) • (Q / (d : KJ)) := by
    rw [Rat.smul_def]; push_cast; field_simp
  rw [this]
  exact Submodule.smul_mem _ _ hm

/-- The log rewrite keeps the ledger independent (a new entry is a fresh symbol). -/
theorem logRw_LInd (rep : FQRep) {sub : List (ExprK KJ)} {sub0 : List (ExprK (FQ k))} {a : ℕ}
    {b b' : BSt (FQ k) KJ} {c : ExprK KJ}
    (hw : W0.hasW b = false) (hD : LedI (liftHom k J) b.L) (hJ : LedJ J b.L)
    (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (h : bstep.logRw (cfFQ rep k J) sub sub0 b a c = .go b') :
    ListInd (b'.L.map (·.a (symsFQ k J))) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    have hL := (apply_fields h).2.2
    rcases logConstAnn_new hw ‹logConstAnn _ _ _ _ _ = Except.ok _› with ⟨hnew, hs⟩ | ⟨hnew, hlt, κ0, hs⟩
    · first
        | (rw [hL, hs]; exact hAI)
        | (exfalso; simp only [hnew] at *; contradiction)
    · first
        | (rw [hL, hs, List.map_append]
           refine hAI.snoc ?_
           simp only [List.map_cons, List.map_nil, LedgerE.a, one_mul]
           rw [symsFQ_getD k J _ hlt]
           exact sigma_notin_span hD hJ.2 hlt)
        | (exfalso; simp only [hnew] at *; contradiction)


/-- **Every step of an uncharged pass on S2b's scope keeps the ledger independent.** -/
theorem bstep_go_LInd (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {rn : BRun KJ} (hc0 : rn.charged = [])
    (hsp : rn.splitAt = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0) {a : ℕ} {b b' : BSt (FQ k) KJ}
    (hreg : IsRegularTowerK b.s.T) (hF : FrInv (liftHom k J) sub J b)
    (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (h : bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b') :
    ListInd (b'.L.map (·.a (symsFQ k J))) := by
  obtain ⟨hL0, hI, hD, hJ, -, hw⟩ := hF
  unfold bstep at h
  simp only [hc0, List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h
  try dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (simp [hsp] at *; done)
    | exact (‹∀ (b' : BSt (FQ k) KJ), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : KJ) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact logRw_LInd rep hw hD hJ hAI h
    | (rw [(apply_fields h).2.2]; exact hAI)
    | (cases h
       have hL := (apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2
       dsimp only
       rw [hL]
       exact hAI)
    | (have hL := (apply_fields h).2.2
       rw [hL, List.map_append]
       refine hAI.snoc ?_
       simp only [List.map_cons, List.map_nil, LedgerE.a]
       exact div_notin_span (hed _) (spanQS_cst_none ‹spanQS _ (LvlK.cst 0 _) = none›))
    | (exfalso
       obtain ⟨hv, hv0⟩ := exp_child_inv hsub hexp hI hL0 ‹sub[a]? = some (ExprK.exp _)›
         ‹b.s.get (posOf sub _) = some _›
       have hQι := expConst_mem hI hreg hL0.1 hv hv0 ‹spanQS b.s.T.w (b.s.T.D _) = some _›
         ‹constOfK _ = some _›
       have hlog := ‹¬(!(List.any _ _)) = true›
       simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true] at hlog
       obtain ⟨j, hj, hjl⟩ := hlog
       have hden := (List.mem_filter.1 hj).2
       have hnl := frac_not_log hD hJ.2 hJ.1 hQι ‹spanQS _ (LvlK.cst 0 _) = some _› j (by simpa using hden)
       unfold isLogAt at hjl
       split at hjl
       · rename_i e i c bb ab he
         exact hnl i c bb ab (by rw [List.getD_eq_getElem?_getD, he]; rfl)
       · cases hjl)

end Step

end Risch.S2b
