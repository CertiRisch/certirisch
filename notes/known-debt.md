# Known debt

The repository-wide list of known debt (the lead, 2026-11-23; CLAUDE.md rule 19): code that is
correct but duplicated, slower than it needs to be, or otherwise worth revisiting, recorded so it
is not lost. One entry per item, each giving:

- **What:** what the debt is;
- **Where:** where it is;
- **Why it is debt:**
- **Suggested fix:**
- **Found by:** which ADR or review found it.

An ADR may record debt in its own text; its entry here is then a pointer, whose **Where** cites
the ADR section and may stand in for **Why it is debt** and **Suggested fix** ("Where and fix").

Entries are scheduled only by the lead. When one is resolved, say so in the entry and keep the
entry.

**Citations are by name, never by line number** (names are stable, line numbers go stale):

- code: the file, then the declarations in it, as `` `Risch/Dir/File.lean` (`declName`, …) ``; a
  declaration without a name (an anonymous `instance`) is cited by its header text, as
  `` (`instance : BEq (NF P)`) ``;
- an ADR section: the file, then the heading or the bold paragraph label, as
  `` `notes/decisions/NNNN-….md` § "Heading" ``; a label quoted up to "…" stands for its prefix.

## 1. `noPosIntRootX` scans every integer up to Cauchy's bound

- **What:** the executable "no positive integer root" check evaluates `r(n)` for every
  `1 ≤ n ≤ cauchyBoundX r`, building `List.range (cauchyBoundX r)` strictly.
- **Where:** `Risch/Exp/PolyStages.lean` (`noPosIntRootX`, `cauchyBoundX`, `noPosIntRootX_iff`);
  the spec `noPosIntRootX_iff` relates it to `NoPosIntRootQ`.
- **Why it is debt:** the bound is `⌈Σ|cᵢ/lc|⌉ + 1`, so it grows with `r`'s coefficients. Large
  coefficients make the check slow and memory-heavy, although the answer depends only on the
  rational roots.
- **Suggested fix:** decide it with the verified `factorQ` (`Risch/Fac/Defs.lean` (`factorQ`);
  `Risch/Fac/FactorQ.lean` (`factorQ_eq`, `factorQ_spec`, `factorQ_certified`)). That finds the
  rational roots exactly, at a cost set by the degree. Connect it by a `@[csimp]`-style equivalence
  or a checked fast path, and add a guard on a polynomial with large coefficients. Low priority
  (efficiency after completeness).
- **Found by:** the lead's review notes, 2026-11-23.

## 2. Route (b)'s duplicated proofs (about 450 lines)

- **What:** `exists_checkK5Rest` and `witnessExt_holds_F` restate `exists_checkK5_of` (217 lines)
  and `witnessExt_holds_of` (231 lines) instead of wrapping them. The originals:
  `Risch/G5/CompCertK.lean` (`exists_checkK5_of`), `Risch/G5/WAssembly.lean` (`witnessExt_holds_of`).
- **Where and fix:** `notes/decisions/0054-m1-complete-g5.md` § "Item 7 (the lead's decision,
  2026-11-23)…" § "Known debt (route (b) duplication)…".
- **Found by:** the lead's decision on ADR 0054 item 7, 2026-11-23.

## 3. `unram_rows_of_coeff` repeats `unram_coeff`'s column identity (about 25 lines)

- **What:** the completeness side (`unram_rows_of_coeff` in `Risch/AlgC/M1/OrdRedConv.lean`, over
  an extension field) repeats the soundness side's column identity (`unram_coeff` in
  `Risch/AlgC/M1/OrdRedRows.lean`, over `ZMod p`).
- **Where and fix:** ADR 0054, "Known debt (ordRed's column identity; lead, 2026-11-23)".
- **Pending:** on branch `m1f` as of 2026-11-23, not yet on `main`; its citations become checkable
  when that branch lands, and its merge turns this into a cited entry.
- **Found by:** the lead, 2026-11-23.

## 4. Brute-force root finding mod `p` (`O(p)` per call)

- **What:** roots modulo a prime are found by evaluating at every residue: `candidatesModP` by
  `(List.range p).filter`, `noRootMod` by `(List.range q).all`.
- **Where:** `Risch/Rational/FastRoots.lean` (`candidatesModP`) and `Risch/Rational/NoRootMod.lean`
  (`noRootMod`).
- **Why it is debt:** the cost is linear in `p`, where root finding mod `p` (gcd with
  `x^p − x`, then splitting) is polynomial in `log p` and the degree.
- **Suggested fix:** a proper root-finding algorithm mod `p` later, checked by evaluating at the
  roots it returns. For `noRootMod`, the check `gcd(F, x^q − x) = 1` decides "no root" directly.
- **Found by:** the lead, 2026-11-23.

## 5. Two `BEq` instances on `NF P` (resolve at K0)

- **What:** ADR 0033's `BEq (NF P)` (coefficient vectors, through `Ext P`), in
  `Risch/NumField/FieldDefs.lean` (`instance : BEq (NF P)`), and the `instBEqOfDecidableEq` that
  `Risch.Poly`'s generic code derives from `DecidableEq` are not definitionally equal.
- **Where and fix:** `notes/decisions/0056-f2-norm-factor.md` § "Build (2026-11-22)" § "Known debt
  (resolve at K0)…".
- **Found by:** the lead's sign-off of ADR 0056's build, 2026-11-22.
