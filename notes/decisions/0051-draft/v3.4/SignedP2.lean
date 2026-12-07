/-!
# ADR 0051, S2b-P2: the signed statements (not compiled)

From branch `s2b-p2` (2026-12-07): the witness-certificate lemma `buildFQ_noW` and the free-ledger
lemma `buildFQ_ledgerFree`, for the lead's sign-off. `scripts/gen_s2b_statements.py` pins each.
Proofs elided.
-/

/-- **The witness-certificate lemma.** On an input in class with `sfIn` and no log in an exp's
argument, the builder's certificate has no witness generator. -/
theorem buildFQ_noW (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) : c.hasW = false := by
  sorry

/-- **The free-ledger lemma** (S2b-P2). On the headline's scope (`sfIn`, no log in an exp's argument,
both narrowings), for a lawful representative and real parameters in class, every certificate the
builder returns has a free ledger, with nonzero log entries. -/
theorem buildFQ_ledgerFree (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (k : ℕ)
    (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsfin : sfIn e₀ = true) (hnl : expArgHasLog e₀ = false) (hn1 : expArgHasXFreeExp e₀ = false)
    (hn2 : xFreeExpArgHasExp e₀ = false)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger ∧ ∀ x ∈ logBs c.ledger, x ≠ 0 := by
  sorry
