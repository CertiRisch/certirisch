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


end Step

end Risch.S2b
