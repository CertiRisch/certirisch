import Risch.S2b.CanonRun
import Risch.TB.NL.TowerSF

/-!
# ADR 0063 step 3: C-S2 on step 2's class (draft statement texts, for sign-off; no proofs)

Step 2's class is `sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀`. Its second disjunct reads
the run, and the run's configuration takes the representative `rep`. So the widened scope is a
family indexed by `rep` (`S2bInW rep`), not an input-only predicate like `S2bInR` (C-D14 v4, kept
unchanged). C-S2 already quantifies over `rep` first, so `ExpCompleteOn (S2bInW rep) (runE … rep)`
is well-formed with no change to C-D8 `ExpCompleteOn` or C-D7 `RefuseE.Meaning`.
-/

namespace Risch.S2b.Step3Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Roots
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- **S3-D1 (C-D14′, new). The headline's scope on step 2's class, for a representative `rep`:**
`S2bInR` (C-D14 v4: `sfIn`, no log in an exp's argument), or ADR 0055's transcendental class with a
run whose pass 1 keeps an empty ledger and pushes no witness generator (`NoLedgerRun`, ADR 0063
S2-D2c v3). The second disjunct has no `expArgHasLog` condition: it is needed on `sfIn` only for
`buildFQ_noW` and `buildFQ_ledgerFree`, which `NoLedgerRun` replaces (S3-S1). -/
def S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)

/-- **S3-S1 (new). On a `NoLedgerRun` input, a built certificate has no witness generator and an
empty ledger**: it is pass 1's (pass 2 runs only if pass 1 recorded a log constant, `b1.ev ≠ []`,
which adds a ledger entry), its visit is pass 1's annotations, its ledger pass 1's (empty). -/
theorem buildFQ_noLedger_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ c.ledger = [] := by
  sorry

/-- **S3-S2 (new). Conservativity: the widened scope contains the signed one**, for every
representative. -/
theorem S2bInW_of_S2bInR (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInR e₀) : S2bInW rep e₀ :=
  .inl h

open Risch.Analytic in
/-- **S3-S3 (C-S2, amended in place: `S2bInR` → `S2bInW rep`).** S2b is `CompleteOn` the widened
scope over ADR 0055's builder, for every lawful representative. -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (S2bInW rep) (runE (towerBuilderFQ k) rep) := by
  sorry

/-- **S3-S4 (A2-S8, amended in place).** C-S2 for the executed run with `repCanon`. -/
theorem integrateE_completeOn_repCanon {k : ℕ} :
    ExpCompleteOn (S2bInW repCanon) (runE (towerBuilderFQ k) repCanon) := by
  sorry

end Risch.S2b.Step3Draft
