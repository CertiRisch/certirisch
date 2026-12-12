# Lemma map: status, rules and notes

The map itself is `notes/lemma-map.md`: its tables only (section headings, table lines, blank lines; `scripts/check_lemma_map.py` rejects anything else), so that git's `union` merge (`.gitattributes`) can keep two sessions' new rows without a conflict and never keeps two versions of prose (lead, 2026-11-16). This file holds everything else and merges normally.

**Status:** maintained; reconciled 2026-11-03 for the v0.5 review (P10c done: every statement
of ADR 0005 Appendix I v2 and the headlines `risch_correct_logTower`,
`risch_ne_unknown_of_logTower` are proved, rows RISCH-62–RISCH-74). Rows replaced by later work
are marked `superseded` with what replaced them (rule 4: never deleted). Created 2026-10-29.
**Purpose:** every mathematical ingredient in `PLAN.md` gets one row. The map
is the contract between the informal literature and the Lean development: if a
lemma is not here, it is either infrastructure or it is missing.

**Status vocabulary**

| Code | Meaning |
|---|---|
| `todo` | identified, not started |
| `wip` | Lean statement exists, proof incomplete |
| `proved` | compiles with no `sorry`, axiom-audited |
| `mathlib` | already available in Mathlib (record the exact name) |
| `blocked` | needs a design decision or upstream change |
| `partial` | part of the statement is proved (the row says which part) |
| `superseded` | replaced by later work; the row names what replaced it (`→ ID` of a `proved` row, or an audited declaration) |
| `drop` | decided not to formalize (record why) |

**Rules**

1. The *Lean name* column is authoritative once a declaration exists. Before
   that it is the planned name and may change.
2. Do not fill in a Mathlib name from memory. Check it with `#check` or
   `loogle` and paste the real signature.
3. A source locator is a section or theorem label, not a page number, unless
   the numbering has been confirmed against the PDF.
4. New rows are added when a proof needs a lemma that is not already listed;
   rows are never silently deleted.
5. `scripts/check_lemma_map.py` checks every `proved` and `superseded` row, requires a `proved`
   row for each headline theorem (`risch_sound`, `risch_correct_logTower`,
   `risch_ne_unknown_of_logTower`, `risch_correct`, every `theorem` in `Risch/Examples/`),
   requires a `proved` row for the lemma behind every statement of a signed-off statements file
   (`Test/*Statements.lean`; exemptions with reasons in the script), rejects an ID used by more
   than one row, rejects non-table content in the map and a malformed or out-of-scheme ID, and
   warns when a `todo` row's planned name already exists.
6. **IDs (lead, 2026-11-16).** A new row's ID is `RISCH-<ADR>-<k>`: `<ADR>` the four-digit number
   of the ADR it serves (an existing `notes/decisions/<ADR>-*.md`, or a number reserved in
   `notes/decisions/RESERVED.md`), `<k>` = 1, 2, … within that
   ADR, chosen by the ADR's own session (e.g. `RISCH-0030-7`). Different ADRs cannot collide, and
   a repeated ID is an error. When several sessions add rows for one ADR, each reserves its `<k>`
   range first in `~/scratch/lemma-map-ids.md`, checked against `origin/main`'s map (CLAUDE.md
   rule 1; lead, 2026-12-12). Existing IDs (`RISCH-1` … `RISCH-184`, the `LEGACY_MAX` in `scripts/check_lemma_map.py`; `INF-`, `DA-`, `MON-`,
   `TOW-`, `LIO-`, `RAT-`, `CERT-`, `EX-`) are unchanged and stay valid; a new plain `RISCH-n` is
   refused. `→ ID` references accept both forms.
7. **The map is tables only**, merged with git's `union` driver (`.gitattributes`): two branches
   adding rows at the same place both keep their rows without a conflict. If both edit one row,
   both versions are kept, and the repeated ID fails the check, so the merge is fixed by hand.
   Prose belongs here, in this file, which merges normally.

---

## Notes moved from the map's sections

### From 0. Infrastructure and Mathlib prerequisites

Citation key: **Bronstein SI-I** = Bronstein, *Symbolic Integration I*, 2nd ed. (Springer, 2005); page numbers are the book's printed pages (local copy, see `sources/SOURCES.md`).


### From 3. Liouville's theorem (`Risch/DifferentialAlgebra/Liouville.lean`)

**Notes.** LIO-3 is the load-bearing theorem of the whole project. Rosenlicht's
proof is the model: reduce to a simple tower, use the fact that a derivation on
a purely transcendental extension is determined by its value on the generator,
and compare principal parts. The algebraic-closedness hypothesis on `C` is not
cosmetic; see `notes/formal-spec.md` §3.3.


### From 5. Transcendental Risch (`Risch/Risch/`)

**Dependency order.** RISCH-5 is the recursion point: solving the RDE in `K`
may itself require integration in `K`, so the termination proof must be
structured by tower height, not by a naive recursive call. This is the main
proof-engineering risk in Phase 3.


### From 8. Open mapping questions

These are not lemmas yet; they are places where the literature and the Lean
development may not line up.

1. **Risch 1969 numbering.** The theorem numbers in the 1969 paper are being
   used from memory in this template. Confirm each locator against the PDF
   before marking a row `proved`. *Status 2026-11-03:* the rows that cite Risch 1969 (MON-3, MON-4,
   TOW-2, TOW-3, LIO-6, LIO-7, RISCH-1–RISCH-3, RISCH-5) give section and page locators, and no `proved`
   row rests on Risch 1969 alone (each also cites Bronstein or Rosenlicht). Whether every
   locator was checked against the PDF is not recorded; open until re-checked.
2. **Rosenlicht's regularity.** Rosenlicht works with a slightly different
   notion of elementary extension than Bronstein. The two must be proved
   equivalent, or the project must pick one and state the other as a theorem.
   *Addressed (Phase 2):* the project fixes one definition (`IsElementaryOver`,
   `HasElementaryIntegral`; formal-spec §3.1–§3.2; TOW-1) and proves Liouville's theorem
   (LIO-3b, LIO-3c, following Rosenlicht's argument) and its converse (LIO-4) for it, plus the
   any-constants variant (LIO-9). No equivalence with Rosenlicht's own notion is stated; not
   needed so far.
3. **Algebraic-closed constants.** LIO-3 assumes `C` algebraically closed.
   The executable algorithm over `ℚ` does not. The bridge is a separate
   lemma: residues algebraic over `ℚ` can be adjoined in a finite extension.
   *Resolved (ADR 0005):* the algorithm runs over `ℚ` and its answers are stated in
   the models `MO C n` and in every realization over an algebraically closed `C` of
   characteristic 0 (TOW-5, RISCH-25, RISCH-58, RISCH-74); algebraic residues appear only as
   root sums over `ℚ`-polynomials (S14′, RISCH-57), so no extension is adjoined.
4. **Tower representation.** `IntermediateField` towers are mathematically
   clean but awkward to recurse on. If TOW-4 and RISCH-8 fight the
   representation, switch to a bundled structure and record the change here.
   *Resolved (ADR 0005 S10–S11):* the algorithm uses the inductive `Tower n` with
   `Lvl (n + 1) = Frac (Lvl n)` (TOW-5); `IntermediateField` towers stay in the Liouville
   development (TOW-1), connected by realizations (S12).
5. **The "unknown" case.** RISCH-11 is a theorem about the advertised class,
   not about all inputs. The exact class must be written down before the
   theorem can be stated. *Resolved for log towers (ADR 0005 D7, Q1, Q3; P0):* regular log
   towers, `risch_ne_unknown_of_logTower` (RISCH-74). *Open for exp towers:* `unknown` only when
   the §7.3 parametric logarithmic derivative heuristic fails (`risch_unknown_spec`, P11).
