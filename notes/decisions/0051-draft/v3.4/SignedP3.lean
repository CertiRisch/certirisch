/-!
# ADR 0051, S2b-P3: the signed statement (not compiled)

From the v3.4 draft before S2b-P3 moved it (branch `s2b-p3`, 2026-12-07): C-S2
`integrateE_completeOn` (v3; v3.3: R-3; v3.4 with amendment S′), unchanged at S2b-P3 (the lead,
2026-12-07). `scripts/gen_s2b_statements.py` pins it. Proof elided.
-/

/-- **C-S2 (goal; v3; v3.3: R-3). The headline: S2b is `CompleteOn` the re-derived scope** `S2bInR`,
over **ADR 0055's builder** `towerBuilderFQ k` (TB-S9), for every **lawful** representative (v3.3,
re-review R-3: a representative that does not check certifies no log entry, so every in-scope
input with a log is refused; a lawful one exists, `Quot.out`). v2 quantified over every
builder meeting the interface; v3's proof obligation is a property of the instance, not of the
interface (a builder that never re-bases gives non-free ledgers in scope), so the headline names
it. Its proof obligation (v3.3): on `S2bInR` every certificate the instance gives has a descent or
a certified-free ledger (`freeE`, v3.1), and no witness generator. **(v3.4) Offered for sign-off
over the builder with ADR 0055 amendments F (merged: `expVecs`' fuel from the size) and S′ (form
(a), on `adr55-amendSp`: amendment S's fuel-64 search, then `Nat.find` over the per-entry C-S9c), with
C-S9c (`exists_decPt`, stated in ADR 0055's `Risch/TB/PointExists.lean`; S2b-P's proof) its named
dependency.** Against S′ the fuel-64 gap's inputs `gE` and `gF` are answered without a proposer. Soundness
is C-S7, for every builder. The `notFree` half (`ranRel` complete on `S2bIn`) is its own ADR, built last (the
lead's split). -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn S2bInR (runE (towerBuilderFQ k) rep) := by
  sorry
