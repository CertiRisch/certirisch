# The T8 binder scan before the gate, and its scope (proposal, 2026-12-02; trust base, for sign-off)

The lead (2026-12-02), after the B4+B5 gate failed at the T8 binder scan: "add the T8 binder scan to the
pre-gate checks for branches adding theorems in scanned namespaces (proposal for sign-off, trust base)."

## What happened

- **The first B4+B5 gate (merge `7e2b663e`) failed after 38 minutes.** The reason was three theorems
  missing from D-4's list in `Test/Adr57K03Binders.lean`. Running the scan on the branch takes 27 s. Nothing
  before the gate runs it: preflight (tier 0) needs no build, and the scan needs one.
- **A second gap: the scan's scope is its import list.** The binder scan checks theorems in modules under
  `Risch.G5.K` and `Risch.AlgC.M2`, but only those `Test/Adr57K03Binders.lean` imports, directly or
  transitively.
  - B4 and B5 added 41 modules under `Risch/AlgC/M2/RB/`. None of them is imported, so the scan never saw
    their theorems.
  - Imported, they add 152 unclassified theorems with a map binder.
  - So a passing scan said nothing about B4/B5. It failed only because three theorems sit in modules that
    were already imported (`B3.lean`, `RB/BoundNF.lean`).

## Proposal

**P1. A scope check in preflight (tier 0: text only, under a second).** `preflight.sh` gets a new check,
`check_t8_scope.py`. It fails if a `.lean` file under `Risch/G5/K/` or `Risch/AlgC/M2/` is not imported by
`Test/Adr57K03Binders.lean`. The check reads the `import` lines and the file tree, and needs no build.
- **Why:** it makes the scan's scope exact by construction. A new module in a scanned namespace must be added
  to the scan's imports before the gate runs, and once imported, the gate's scan (which needs a build) sees
  its theorems.
- **Where it runs:** preflight runs on the branch (authors) and on the merge result (`gate_merge.sh`).
- **Self-tests in `scripts/test_preflight.sh`:**
  - a planted unimported module under each prefix: FAIL;
  - a module outside the prefixes: ok;
  - the real tree: ok.

**P2. The scan itself before the gate, on the built branch.** A new script,
`scripts/ci_local/pregate_t8.sh`:
- it reads `git diff --name-only origin/main...HEAD`;
- if a `.lean` file under `Risch/G5/K/` or `Risch/AlgC/M2/` changed, it runs
  `lake env lean Test/Adr57K03Binders.lean` (about 30 s);
- otherwise it prints `skipped (no change under the scanned prefixes)`.

CLAUDE.md rule 12's "Run `preflight.sh` yourself before calling the wrapper" would become "Run `preflight.sh`
and `pregate_t8.sh` yourself …".
- **Why outside preflight:** the scan needs the branch's `.olean`s. `gate_merge.sh` runs preflight on a fresh,
  unbuilt merge worktree.
- **Self-test:** a scratch branch with a planted unlisted binder theorem under `Risch/AlgC/M2/` fails, and the
  same branch without it passes.

**P3. The 41 imports and their 148 rows** (branch `t8-scope-b45`; the remaining 4 of the 152 were
auto-generated names, which the scan resolves through their root). Classes, by the conventions the lead
signed off for part A S3 and part B B1–B3:
- **G (115):** a realization's `[Algebra Ck L]` only; coefficient maps `K →+* K'`; `Algebra` instances.
- **X (25):** `FF C →+* FF C'` with its agreement on x, y and the constants stated, by `RelMapK` (a section
  hypothesis or a premise) or by `bcMap` or `ffHom_extK`'s `hx`, `hy`, `hc`. These are the `K`-side twins of
  part A's X rows: `dk_*` of `ds_*`, `divBCK_spec` of `divBC_spec`, `un_*K` of `un_*`, `exists_place_overK` of
  `exists_place_over`, and so on.
- **σ (8):** `K →+* ℚ_p`, the realized embedding (`rk_emb`, `rk_incl`, `rk_place`, `rk_redDivσ`,
  `redEq_baseChangeK`, `exists_checkedK'_divBCK`, `degOneOfσ_realizes`, `tdsHyps_compositum`).

**A proof-only change comes with P3.** In `resFree_ratTail` (`RB/RatTail.lean`), `field_simp` and two
`omega` calls ran under the realization's binders. Lean abstracted two auxiliary lemmas (`_proof_1_2`,
`_proof_1_3`) whose types bind `[Algebra Ck L]`, and the scan reported them.
- **The change:** `m ≠ 0` and `N ≠ 0` are now derived before `intro Ck L …`, and the arithmetic moved into a
  helper over a plain field, `tail_arith`, which has no map binder. No statement changed.
- **Result:** with P3, the scan sees 857 theorems with a map binder, all classified.
