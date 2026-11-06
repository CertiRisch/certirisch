# Review: the tower-descent sketch for Thm 9.3.1 (2026-11-05)

- **Reviewer:** a fresh-context sub-agent.
- **Brief:** check the sketch in `notes/research/structure-theorems-scope.md` §3 against
  Bronstein Ch. 9 and Rosenlicht.
- **Report:** `~/scratch/review-structure-descent/REPORT.md`. The harness refused the agent's
  file write, so the main session wrote the report there from its final message, unchanged.
- **Copied verbatim below** (rule 10), followed by the resolutions.
- **Page check:** the main session confirmed L-4's page claim. Cor. 4.4.2 is on printed p.122
  (PDF p.132).

---

I couldn't write REPORT.md to `~/scratch/review-structure-descent/` because the harness blocked the Write call ("subagents should return findings as text"), so this message is the report. No repo files were changed.

# Review: "Thm 9.3.1 by tower descent" (structure-theorems-scope.md §3, first bullet)

## 1. Verdict

**The strategy is correct, but the sketch needs repairs.** No step fails mathematically for the case the project needs: regular towers of log/exp monomials over (ℚ(x), d/dx) with constants ℚ, radical form. The sketch is Rosenlicht's 1972 Liouville descent (pp.969–970) applied with `a = 0` while keeping track of `v`.

What needs repair:
- The induction statement is never written down.
- The argument that removes `u`'s normal factors is missing. Both steps need it.
- The exp step's "descend with `u = w·tᵉ`" is wrong as written: `tᵉ ∉ k`, so the induction hypothesis cannot be applied to it. The term `e·Db` has to move to the `v` side.
- In the log step, `c ∈ ℚ` needs regularity of the level below. The cited lemma gives only `c′ = 0`.
- The base case is not "`Dv = 0`" by assumption. It has to be proved.

All of these are easy to fix. The existing T7/T8 proofs (`exists_liouville_form_log`, `exists_liouville_form_exp`) already carry out every model-level step. They only throw away how the new `v₀` relates to the old `v`.

The descent proves Thm 9.3.1 **only when the constants are ℚ**. Bronstein's statement allows any constant field `C` (p.283). For `C ⊋ ℚ`, the log step leaves a term `c·Da/a` with `c ∈ C`, which does not fit the radical form; that case would need a parametric induction hypothesis plus a ℚ-basis argument. The project does not need it.

## 2. Step-by-step check

Notation: the top step is `K = k(t)`. The hypothesis is `N·Dv = Du/u` with `N ≠ 0`, `v ∈ K`, `u ∈ K*`. The term each step contributes to the conclusion is `θ = t` for `log a` and `θ = b` for `exp b`. This matches Bronstein (9.6)/(9.7) on p.282 and `Tower.D` in `Risch/Tower/Level.lean`.

### 2.1 No normal poles

**Claim:** `ν_p(N·Dv) ≤ −2` but `ν_p(Du/u) ≥ −1`.

**This holds.**
- At a normal `p`, a pole of order `m` in `v` becomes a pole of order `m+1` in `Dv` (Bronstein Thm 4.4.2(i), p.120).
- At every `p`, `ν_p(Du/u) ≥ −1` (Cor. 4.4.2(i), p.122).
- It uses characteristic 0 and `N ≠ 0`.
- Lean coverage:
  - `valuation_deriv_of_pole` (hypotheses `CharZero` and `¬p ∣ D p`).
  - `valuation_logDeriv_sub_le_one` together with `valuation_logDeriv_self`.
  - In packaged form, `valuation_le_one_of_eq` (`Risch/Monomial/Liouville.lean:106`) with `A = 0` gives exactly this step.

**Missing from the sketch: the `u` side.** Once `v` has no normal poles, `ν_p(Dv) ≥ 0`, so `ν_p(Du/u) ≥ 0`. But if `p` is normal and `ν_p(u) ≠ 0`, then `ν_p(Du/u) = −1` (Cor. 4.4.2(ii), p.122). So `u` has no normal factors:
- log step: `u ∈ k*`;
- exp step: `u = w·tᵉ`.

The sketch asserts both without this argument.
- **Parametric Lean form:** `exists_sum_logDeriv_eq` and `eq_zero_of_valuation_sum_le_one`, as T7/T8 already use them.
- **Single-`u` form:** one lemma is missing: "order 0 at every normal `p` ⇒ `u ∈ k*` (or `u = w·tᵉ`)". It follows from `eq_algebraMap_num_of_valuation_le_one` / `exists_eq_div_X_pow_of_valuation_le_one` applied to `u` and `u⁻¹`.

### 2.2 Log step

**Normality and `v ∈ k[t]`.** Every irreducible is normal by `not_dvd_implicitDeriv_of_primitive` (needs `ModelNoNewConstants (C a)`; Thm 5.1.1, p.130). So `v ∈ k[t]`, `u ∈ k*` and `N·Dv ∈ k`.

**The cited lemma.** `eq_C_mul_X_add_C_of_implicitDeriv_eq_C` (`Normal.lean:112`) gives `v = c·t + v₀` with only `c′ = 0`. Getting `c ∈ ℚ` needs `IsRegularTower T` for the level below, via `IsRegularTower.of_snoc` (`Risch/Tower/Regular.lean:49`).

**The descent:**
- Write `c = p/q`, with `a` the step's logand.
- Then `(qN)·Dv₀ = Du′/u′` with `u′ = w^q·a^{−Np} ∈ k*`.
- Apply the induction hypothesis to `v₀`. This gives `r_n = −c`.

**Example:** ℚ(x)(t = log x), `v = t/2`, `N = 2`, `u = x`. Then `c = 1/2`, `u′ = 1` and `v₀ = 0`, as expected.

### 2.3 Exp step

**Normality and `v = q/tᵏ`.** Every irreducible `p ≠ t` is normal by `not_dvd_implicitDeriv_of_hyperexp` (needs `ModelNoNewConstants (C b′ * X)` and `¬p ∣ X`; Thm 5.1.2, p.130). So `v = q/tᵏ`. Also `u = w·tᵉ`, by the `u`-side argument the sketch omits.

**`v ∈ k`.** `N·Dv = Dw/w + e·Db ∈ k`, so `mem_range_of_deriv_mem_range_of_hyperexp` (`Normal.lean:222`) gives `v ∈ k`. This covers poles of `v` at `t = 0`: for example `v = 1/t` gives `D(1/t) = −Db/t ∉ k`, so it is correctly excluded.

**Wrong as worded: "descend with `u = w·tᵉ`".** The correct descent is `N·D(v − (e/N)·b) = Dw/w`, so take `v′ = v − (e/N)·b` and `u′ = w`. This gives `r_n = −e/N` on `θ_n = b`. Rosenlicht does the same on p.970 (`c₁b + v`), and so does T8, which returns `v₀ + dX * b`.

**Examples:**
- ℚ(x)(eˣ), `v = x/2`, `N = 2`, `u = t`: `r = −1/2`.
- ℚ(x)(e^{x²}), `u = t`, `v = x²`: `r = −1`.

**Irregular towers are excluded by the hypothesis.** ℚ(x)(log x)(exp(t₁/2)) has `t₂² = x`. It fails `snoc_exp_iff`, so the regularity hypothesis excludes it, and the descent never has to deal with it.

### 2.4 Base case

"`Dv = 0`" is a conclusion, not a premise. ℚ(x) is the primitive model over (ℚ, 0) with `η = C 1`; `hnc_base` is in `Risch/Exp/Spec/BaseLevelSpec.lean:822`.
- Every irreducible is normal, so `v ∈ ℚ[x]` and `u ∈ ℚ*`, hence `Du/u = 0`.
- Then `v = c·x + d` and `N·c = 0`, so `v ∈ ℚ`.
- T7 does **not** apply here: it requires `a = logDeriv b`, and `1` is not a log-derivative in (ℚ, 0). Use the generic primitive lemmas instead.

### 2.5 Induction statement (absent from the sketch)

A sufficient statement:

```
Tower.theta : Tower n → Fin n → Lvl n   -- lifted t_i (log) or b_i (exp); new definition, needs sign-off
theorem structure_radical (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (hu : u ≠ 0) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + ∑ i, (r i : Lvl n) * T.theta i = q
```

- The induction hypothesis must quantify over `N`, `v` and `u`: the log step changes `N` to `qN`, and the exp step changes `v`. Alternatively, absorb `N` into `v`, as Bronstein does for Cor. 9.3.1(ii) on p.284.
- **A stronger, parametric statement is not needed when the constants are ℚ.** The log step's `c·Da/a` is absorbed into a radical, and the exp step's `e·Db` is absorbed into `v`.
- The parametric-over-ℚ form `Σ cᵢ·Duᵢ/uᵢ + Dv = 0` is equivalent. It is the form T7/T8 already handle, so using it would reuse their `u`-side machinery.

### 2.6 Constants

Only `Const = ℚ` at every level is used, in three places:
- `ModelNoNewConstants` for each step, from `hnc_of_regular` (`Risch/Exp/Spec/OracleNo.lean:158`);
- `c ∈ ℚ` in the log step;
- the base case.

No algebraically closed constants are needed: the argument uses integer orders, not residues. Bronstein's `C` is an arbitrary field, while Risch 1979 assumes an algebraically closed `K` (p.745).

The conclusion `v + Σ rᵢθᵢ ∈ ℚ` is the right statement. It is Bronstein's (p.283, checked against the page image) with `C = ℚ`. It gives Cor. 9.3.1(i) with `N = 1` and (ii) with general `N`, which are exactly the conditions in `snoc_log_iff` and `snoc_exp_iff`.

## 3. Repaired outline and Lean coverage

**Step 0: transfer `Lvl (n+1)` to the model `RatFunc (Lvl n)`.**
- Lemmas: `Frac.toRF`, `toRF_surjective`, `toRF_injective`, `Frac.toRF_derivation`, plus `hnc_of_regular` and `of_snoc`.
- Precedents: `IsRegularTower.snoc_exp` and `hnc_of_regular`.
- This is the main new cost.

**Step 1: no normal poles of `v`.** `valuation_le_one_of_eq` with `not_dvd_implicitDeriv_of_*`, then:
- log: `eq_algebraMap_num_of_valuation_le_one`;
- exp: `exists_eq_div_X_pow_of_valuation_le_one`.

**Step 2: no normal factors of `u`.** Either the T7/T8 machinery, or `valuation_logDeriv_sub_le_one` / `valuation_logDeriv_self` plus the missing lemma from §2.1.

**Step 3a: log.**
- `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`;
- `c ∈ ℚ` from `IsRegularTower T`;
- clear denominators, apply the induction hypothesis, `r_n = −c`.

**Step 3b: exp.**
- `mem_range_of_deriv_mem_range_of_hyperexp`;
- `v′ = v − (e/N)·b`, `u′ = w`, apply the induction hypothesis, `r_n = −e/N`.

**Step 4: base.** The primitive argument with `η = 1`, using `hnc_base`, giving `c = 0`.

**Recommended route.** Refactor T7/T8 (`Risch/Monomial/Liouville.lean:122,187`) into "tracked" lemmas that also return the relation between `v` and `v₀`:
- log: `v = c₁·t + v₀` with `c₁′ = 0`;
- exp: `v = v₀` together with the `t`-exponent `dX`.

The proofs already compute these values (`q.coeff 1`, `q.coeff 0`, `v₀`, `dX`). Liouville then becomes a corollary, and Thm 9.3.1 is a short induction on top. The base case needs T7 without its `hab` hypothesis, i.e. a generic primitive version.

**Definitions needing sign-off:** `Tower.theta`, the vector of `w = Dθ`, and the tower forms of Thm/Cor 9.3.1.

## 4. Comparison with the sources

- **Bronstein (pp.277–284; page images checked for pp.282–283):** proves Thm 9.3.1 via Cor. 9.2.2 (Rosenlicht's Thm 9.2.1: differentials, transcendence degree, trace) together with Lemma 9.3.1. Lemma 9.3.1 is used only to show `e ≠ 0`. Ch. 9 has no descent proof.
- **Risch 1979 (pp.746–748):** uses differential forms on affine models over an algebraically closed `K`, with pole/residue arguments on curves in the fibres. This is not a descent. The p.745 remark is verified: "originally obtained as a corollary of our still unpublished general integration algorithm". The note's "fits a descent proof" is a guess; no source shows such a proof.
- **Rosenlicht 1972:** the §4 Lemma (pp.966–967) and the Liouville induction (pp.969–970) are exactly the per-step descent. He states no structure theorem.
- **Singer's commentary §3.2 (pp.23–25):** says the structure theorems "follow from results of Rosenlicht [Ros76]". No descent proof.
- **What the descent route misses:** algebraic steps and general `C` (neither needed); Lemma 9.3.1 (not needed for the theorem or for deciding regularity); Thm 9.4.1 (out of scope). Cor. 9.3.1(i)/(ii) follow from the theorem as on p.284.

## 5. Findings

- **M-1 (Medium). Exp step's "descend with `u = w·tᵉ`" is wrong as written.** `tᵉ ∉ k`, so the induction hypothesis does not apply. Fix: `v′ = v − (e/N)·b`, `u′ = w`, which gives `r_n = −e/N`. Scenario: ℚ(x)(eˣ), `v = x/2`, `N = 2`, `u = t`. The induction hypothesis must be applied to `(0, 1)`.
- **M-2 (Medium). The `u`-side argument (Cor. 4.4.2(ii), p.122) is missing in both steps.** Scenario: `u = log x` in ℚ(x)(log x) is excluded only by the order −1 of `Du/u` at `t`.
- **L-1 (Low). The log-step lemma gives `c′ = 0`, not `c ∈ ℚ`.** It needs `of_snoc`. This is the only place where constants ℚ make the radical form work.
- **L-2 (Low). The base case has to be proved, and T7 does not apply there.**
- **L-3 (Low). No induction statement or `θ` definition is given.**
- **L-4 (Low). Wrong page in a Lean docstring.**
  - `Risch/Monomial/Valuation.lean` cites Cor. 4.4.2 on p.120; it is on p.122. Thm 4.4.2 is correctly cited on p.120.
  - In Bronstein Ch. 4–5 the PDF page is the printed page + 10, not + 8.
  - Not fixed, since this was a read-only review.
- **I-1 (Info). Component 3 is probably over-estimated.** The descent is Rosenlicht pp.969–970 with `a = 0`, and T7/T8 already do every model step. The 800–2,000-line estimate is likely high; most of the cost is the `Lvl`-to-model transfer.
- **I-2 (Info). The descent covers constants ℚ only.** For general `C` it needs a parametric induction hypothesis plus a ℚ-basis split (cf. Cor. 9.2.1, p.281). The note should state this restriction.
- **I-3 (Info). Lemma 9.3.1 (component 2) is not needed on this route** and can be deferred.
- **I-4 (Info). No source contains a descent proof of Thm 9.3.1.** Mark the Risch "fits a descent" remark as a guess.

## 6. Not checked / unverified

- **Sources not available locally:** Rosenlicht 1976, Epstein–Caviness 1979, Rothstein–Caviness 1979. Whether any of them contains a descent proof is unverified.
- **Not read:** Bronstein 2007 Lemma 2; Bronstein §5.12.
- **Read only at page-image level:** Lemma 9.3.1's proof.
- **Lean:** no `lake env lean` or `#check` was run. I read the statements directly from the sources: `Normal.lean`, `Valuation.lean`, `Liouville.lean`, `Level.lean`, `Regular.lean`, `RegularIff.lean`, `Down.lean`, `OracleNo.lean`, `Monomial.lean`. The model-to-`Lvl` transfer was not prototyped.
- **Verified against the PDFs (printed pages):**
  - Bronstein page images: pp.282–283.
  - Bronstein OCR: pp.120, 122, 130–131 and 278–284.
  - Risch 1979: pp.744–750.
  - Rosenlicht 1972: pp.966–967 and 969–970.
  - Singer's commentary: pp.23–25.

## Commands run

- `sed`/`grep` on the note and on `Risch/**/*.lean`.
- `pdftotext -layout` on Bronstein (PDF pp.126–140 and 286–294), Risch 1979, Rosenlicht 1972, and Raab–Singer (PDF pp.31–34), output in `~/scratch/review-structure-descent/`.
- `pdftoppm -f 290 -l 291 -r 110 -png` for Bronstein pp.282–283; I viewed the images.
- `pdfinfo` for page counts.

---

## Resolutions

| Finding | Resolution |
|---|---|
| Verdict (correct with repairs) | Recorded in the scoping note, §3 (repaired sketch) and §6 (review result). The descent route stays the recommended one, for constants ℚ |
| M-1 | Accepted. The exp step now reads `v′ = v − (e/N)·b`, `u′ = w`, `r_n = −e/N` (scoping note §3) |
| M-2 | Accepted. The `u`-side step (Cor. 4.4.2(ii), p.122) is in the sketch. The missing single-`u` lemma is listed as new work |
| L-1 | Accepted. `c ∈ ℚ` comes from `IsRegularTower.of_snoc` (in the sketch) |
| L-2 | Accepted. The base case is a proved step, using the generic primitive lemmas with `hnc_base`, not T7 |
| L-3 | Accepted. The reviewer's `structure_radical` / `Tower.theta` is recorded as the starting point for the milestone's sign-off draft (component 1). It is not signed off: it is a new definition and statement |
| L-4 | Accepted. It needs a Lean docstring change in `Risch/Monomial/Valuation.lean` (p.120 → p.122 for Cor. 4.4.2), so it goes into the next Lean commit, not this docs-only branch. Recorded as open in the scoping note |
| I-1 | Accepted. Component 3's estimate is lowered to 400–1,200 lines; the `Lvl`-to-model transfer dominates (scoping note §4) |
| I-2 | Accepted. The restriction to constants ℚ is stated in the scoping note |
| I-3 | Accepted. Lemma 9.3.1 (component 2) is marked optional on this route |
| I-4 | Accepted. The Risch 1979 p.745 "fits a descent proof" remark is now marked as a guess; no source has a descent proof |

**Erratum (2026-11-06; ADR 0006 v3 review, L-3).** L-4 says (line 167 above) that "in Bronstein
Ch. 4–5 the PDF page is the printed page + 10". That holds for Ch. 4 (PDF 130 = p.120) but **not
for Ch. 5, where it is + 9** (PDF 139 = p.130). The review's page citations themselves are right.
**L-4 is now closed:** `Valuation.lean`'s two docstrings cite Cor. 4.4.2 at p.122 (`main`,
`5fb3ac3`).

**Resolution of §6's "not available locally" (2026-11-06; Rosenlicht 1976 read, R-1, R-4).**
Rosenlicht 1976 is now local (`sources/rosenlicht-1976.pdf`) and has been read
(`notes/research/rosenlicht-1976-read.md`, unreviewed). It contains **no descent proof of
Thm 9.3.1**, so I-4 stays true, refined: the descent's per-step *statements* are Rosenlicht 1976
Thm 2 (p.490) with `n = 1`, and Thm 3's proof (pp.490–492) is a per-step induction with the same
bookkeeping, for Liouville's theorem (some `v`), not for the given `v`. Its per-step proofs use
Kähler differentials, not valuations. Epstein–Caviness 1979 and Rothstein–Caviness 1979 remain
not local.

## Provenance check (2026-11-06)

The reviewer's file write was refused, so the copy above was taken from its final message (rule
10). Checked against the agent's transcript with the extraction script:

- **Mismatch found, then fixed.** The first check found the copy identical except that the
  message's first two lines (the agent's note about the refused write, and a blank line) had
  been dropped, here and in `~/scratch/review-structure-descent/REPORT.md`. **The preamble was restored on
  2026-11-06 after the provenance check** (lead's decision), in both places.
- **After the restore:**

  ```text
  $ python3 scripts/extract_subagent_report.py ~/.claude/projects/-home-claude-risch/dd3185ad-…/subagents/agent-a68ca1e0253358f66.jsonl --compare <this note>
  <this note> lines 14-192 (179 lines): identical to the agent's final message
  ```

  `~/scratch/review-structure-descent/REPORT.md` is the same text (checked with `cmp`).
- **Full report, not a summary.** The transcript has exactly one `SubagentHandback`, delivered,
  right after the refused `Write` of `REPORT.md`; the copy is that message, line for line.
