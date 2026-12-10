/-!
# ADR 0051 known debt 27, steps 3–4: the free-ledger lemma's signed text (widened)

Signed off by the lead, 2026-12-09 ("(2) buildFQ_ledgerFree without hn1/hn2"). It replaces
`SignedP2.lean`'s text of `buildFQ_ledgerFree`; `scripts/gen_s2b_statements.py` pins it. Proof elided.
-/

/-- **The free-ledger lemma** (S2b-P2; widened at known debt 27's steps 3–4). On the headline's
scope (`sfIn`, no log in an exp's argument), for a lawful representative and real parameters in
class, every certificate the builder returns has a free ledger, with nonzero log entries. -/
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 := by
  sorry
