# Known debt

The index of known debt: duplicated proofs, deliberate inefficiencies, deferred generalizations,
lemmas copied rather than refactored (CLAUDE.md rule 19). Each item has one entry. Every location
it cites (a `path:line`, or an ADR section by its heading) must exist on `main`; when a fix or a
refactor moves the code, update the entry, and delete the entry once the debt is paid.

## Entries

An entry gives:
- **What** the debt is;
- **Where** it is;
- **Why** it is debt;
- **Fix**: the suggested fix;
- **Found by**: the ADR or review that found it.

(None yet beyond the pointers below.)

## Debt recorded in ADRs (pointers)

An ADR that records debt in its own text gets a one-line pointer here; the ADR holds the details.

- **ADR 0054, route (b) duplication (about 450 proof lines).** `notes/decisions/0054-m1-complete-g5.md`,
  "Amendment E …", "Item 7 (the lead's decision, 2026-11-23): the order bound as a named lemma; known
  debt", bullet "Known debt (route (b) duplication)". The copies restate `exists_checkK5_of`
  (`Risch/G5/CompCertK.lean:44`) and `witnessExt_holds_of` (`Risch/G5/WAssembly.lean:179`).
- **ADR 0056, two `BEq` instances on `NF P` (resolve at K0).** `notes/decisions/0056-f2-norm-factor.md`,
  "Build (2026-11-22)", paragraph "Known debt (resolve at K0)". The instance is at
  `Risch/NumField/FieldDefs.lean:37`.
