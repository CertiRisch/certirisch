# Raw research-agent report: structure-theorem scoping (Bronstein Ch. 9), 2026-11-05

> **Unreviewed research-agent output.** This is the final message of a sub-agent asked to scope
> the structure-theorem milestone (read-only; agent `agent-ad74f266ff17e1a74`, session
> `dd3185ad-…`). It has not been independently reviewed, and its claims (page citations, Lean
> and Mathlib names, estimates) are the agent's, not checked by the main session unless
> `structure-theorems-scope.md` says so. The edited note built from it is
> [`structure-theorems-scope.md`](structure-theorems-scope.md).
>
> - **Why it is here:** the harness refused the agent's write of `~/scratch/ch9/REPORT.md`, so
>   until 2026-11-06 this text existed only in the session transcript. Committed on the lead's
>   decision after the provenance check (rule 10).
> - **Provenance:** extracted with `scripts/extract_subagent_report.py` (also saved as
>   `~/scratch/ch9/REPORT.md`). `--compare` on this file gives "identical to the agent's final
>   message" for the text below the rule.

---

# Scoping: the post-exit "structure theorems" milestone (Bronstein Ch. 9)

**I could not write `~/scratch/ch9/REPORT.md`.** The harness refused it ("Subagents should return findings as text, not write report files"), and I did not work around that. This message is the report, complete. Please save it to that path if you want it on disk.

I changed no files under `/home/claude/risch`. My scratch files are in `~/scratch/ch9/`: page images `pp*.png`, `risch1979.txt`, `Check.lean` and `Check2.lean`, and their outputs `check.out` and `check2.out`.

Page numbers are Bronstein's printed pages; the PDF index is the printed page + 8. I read Ch. 9 (pp.269–296) in the OCR text and checked every formula quoted below against the page images for pp.278, 280–285 and 293–294. I read §5.12 (pp.175–178) and §7.3 (pp.250–256) in OCR only. Anything I did not check against a source is marked *unverified*.

## 0. Summary

1. **Regularity check (P7 route R, the irregular-tower caveat).**
   - Corollary 9.3.1 (p.284), combined with the existing `IsRegularTower.snoc_log_iff` and `snoc_exp_iff` (Thms 5.1.1–5.1.2), turns "is `T.snoc s` regular?" into one ℚ-linear system. That is enough for `checkTower` and `checkTower_eq_none_iff`.
   - On a regular project tower the constants are ℚ. So the "ℚ-basis of C" problem (footnote 1, p.285) and Schanuel-type issues do not arise.
2. **The exp-tower `unknown` gap (the parametric logarithmic derivative problem).** Ch. 9 does **not** decide an arbitrary cited question `α = m·Db + Dz/z`.
   - It decides the question only when `α` is known to be a derivative `Dg` (up to computed log-derivative terms), with `g` in a known regular tower.
   - Bronstein asserts this always holds for questions that come from integration (p.255) but does not prove it. This is ADR 0005's G1.
   - Closing the gap therefore needs two more pieces besides Ch. 9: (a) a provenance lemma for `α`, which is new and research-level; (b) a radical-to-element-form step (root extraction).
3. **Main finding: the Kähler-differential proof is probably avoidable.**
   - For the project's towers (transcendental log/exp steps over ℚ(x), constants ℚ), Thm 9.3.1 has a short proof by induction along the tower (§3.1).
   - Each step reuses lemmas the project already has: the valuation descent inside its Liouville proof (`exists_liouville_form_log/_exp`), `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, and `mem_range_of_deriv_mem_range_of_hyperexp`.
   - This proof is my own sketch, not Bronstein's (he goes through Rosenlicht §9.2). It needs review. Risch himself says the theorem was "originally obtained as a corollary of our still unpublished general integration algorithm" (Risch 1979, p.745), which fits a tower-descent proof.
   - Under this route, Rosenlicht 9.2.1 and Kähler differentials are needed only for generality the project does not use now: algebraic steps, or arbitrary elementary extensions.
4. **Theorem 9.4.1 (Rothstein–Caviness)** matters only if `Step` gains nonsimple-primitive steps (for example `erf` or `li` as generators). The current towers have none, so it is not needed now. The same descent would cover it.

## 1. Statements and what each gives the project

**Notation (p.282).** `K = k(t₁,…,tₙ)` is an elementary extension of `k`. The two index sets are:
- (9.6) `E_{K/k}`: the `i` with `tᵢ` transcendental over the previous field and `Dtᵢ/tᵢ = Daᵢ` for some `aᵢ` in that field;
- (9.7) `L_{K/k}`: the `i` with `tᵢ` transcendental over the previous field and `Dtᵢ = Daᵢ/aᵢ` for some nonzero `aᵢ` in that field.

If `Const(K) = Const(k)`, then `E ∩ L = ∅` (p.282).

**Lemma 9.3.1 (p.282).** Let `K` be elementary over `k` with `Const(K) = Const(k) = C`. If `∏_{i∈E} tᵢ^{eᵢ} · ∏_{i∈L} aᵢ^{eᵢ} ∈ C` with integers `eᵢ`, then every `eᵢ = 0`.
- Consequence: the elements `wᵢ = Dtᵢ/tᵢ` (i ∈ E) and `wᵢ = Dtᵢ = Daᵢ/aᵢ` (i ∈ L) are ℚ-linearly independent. So the rational solutions of (9.8) and (9.9) below are unique.

**Theorem 9.3.1 (Risch [77], p.283).** Let `x` be transcendental over a field `C`, and let `K` be elementary over `(C(x), d/dx)` with `Const(K) = C`. If `v ∈ K`, `u ∈ K*` and `Dv = Du/u`, then there are `rᵢ ∈ ℚ` with
`v + Σ_{i∈L} rᵢ tᵢ + Σ_{i∈E} rᵢ aᵢ ∈ C` (where `tᵢ = exp(aᵢ)` for `i ∈ E`).

**Corollary 9.3.1 (p.284).** In the same setting, for `a ∈ K*` and `b ∈ K`:
- (i) `Da/a` is a derivative in `K` iff there are `rᵢ ∈ ℚ` with `Σ_L rᵢ Dtᵢ + Σ_E rᵢ Dtᵢ/tᵢ = Da/a` (9.8);
- (ii) `Db` is the logarithmic derivative of a `K`-radical iff there are `rᵢ ∈ ℚ` with `Σ_L rᵢ Dtᵢ + Σ_E rᵢ Dtᵢ/tᵢ = Db` (9.9).
- Both converses are constructive (p.284):
  - for (i), `Da/a = D(Σ_L rᵢtᵢ + Σ_E rᵢaᵢ)`;
  - for (ii), with `e` a common denominator, `e·Db = Du/u` where `u = ∏_L aᵢ^{eᵢ} ∏_E tᵢ^{eᵢ}`.
- The algorithm is on p.285: solve (9.8)/(9.9) via Lemma 7.1.2, then project onto a ℚ-basis of `C` containing 1. Footnote 1 warns this "may cause undecidability problems in general".

**Theorem 9.4.1 (Rothstein & Caviness [84], p.293).**
- Definitions:
  - Def. 9.4.1: `t` is a *nonsimple primitive* over `k` if `Dt ∈ k` and `Dt` has no integral in any elementary extension of `k`.
  - Def. 9.4.2: `K` is *log-explicit Liouvillian* over `k` if each `tᵢ` is elementary or a nonsimple primitive over the previous field.
- Statement: if `K` is log-explicit Liouvillian over `(C(x), d/dx)` with `Const(K) = C`, the conclusion of Thm 9.3.1 holds verbatim. The sums run over the E and L of the elementary steps only.
- Corollary 9.4.1 (p.296) is Cor. 9.3.1 with (9.21)/(9.22) in place of (9.8)/(9.9).

**The PLD route (p.255).** If `f = Dg` with `g` in an elementary extension `F` of `K(θ)`, then a solution of `nf = Dv/v + m·Dθ/θ` makes `f` the logarithmic derivative of an `F`-radical. So (7.44), `Σ_L rᵢ Dtᵢ + Σ_E rᵢ Dtᵢ/tᵢ = f`, decides the question. Bronstein says `f = Dg` "turns out always to be the case" for problems from integration, without proof.

### What these give the project

**Regularity (`checkTower`, S13; `Test/IrregularTower.lean`).**
- On a regular `T` (constants ℚ), the two existing reductions apply:
  - `snoc_log_iff`: "`T.snoc (log u)` is regular" becomes "`u′/u` is not a derivative in `Lvl n`", which is Cor. 9.3.1(i) with `a = u`;
  - `snoc_exp_iff`: "`T.snoc (exp b)` is regular" becomes "`b′` is not the log-derivative of a radical", which is Cor. 9.3.1(ii).
- Both become one linear system `Σ rᵢwᵢ = RHS` with unknowns `rᵢ ∈ ℚ`:
  - `wᵢ = T.D uᵢ/uᵢ` for a log step and `wᵢ = T.D bᵢ` for an exp step, lifted to level `n`;
  - the right-hand side is `u′/u` (log step) or `b′` (exp step).
- A solution `r` is a witness. The converse construction above turns it directly into the `v` or `(m, v)` that `not_isRegularTower_snoc_log/_exp` need to produce a `TowerRelation`.
- In the project's model every step is transcendental by construction (`Lvl (n+1) = Frac …`). So E and L are simply the exp and log steps, and algebraic dependence shows up only as a new constant.
- This route also supersedes route I (integration one level down, after P13) for log steps.

**PLD (`PLDQ`, `IsExpLogDerivElt`, S31).** Suppose the cited `α` satisfies `α = Dg + Dq/q` with `g` and `q` computed in `Lvl j`. Then:
- By Lemma 9.3.1 on the regular `Lvl (j+1)`, `Db` and the `wᵢ` (i ≤ j) are ℚ-independent.
- Thm 9.3.1 at `Lvl j` then gives: `α = m·Db + Dz/z` is solvable iff `Dg ∈ ℚ·Db + span_ℚ{wᵢ}`, with:
  - the unique coefficient `m*` on `Db` an integer, and
  - the remaining part `Σ sᵢwᵢ` the log-derivative of an element of `Lvl j`, not only of a radical.
- The radical form needs only the linear system.
- Without the premise `α = Dg + LD`, Ch. 9 gives nothing: adjoining `∫α` as a new log makes Thm 9.3.1 trivially true.

## 2. Dependencies

### (a) Already in the project

All names below were verified by `#check` unless marked "grep".

| Need | Project name | Notes |
|---|---|---|
| Towers and their derivation | `Risch.Tower`, `Risch.Step`, `Risch.Lvl`, `Risch.Tower.D` | log/exp steps over ℚ(x); `Lvl.t_ne_up` (grep) gives transcendence |
| Regularity, new constant | `Risch.IsRegularTower`, `Risch.TowerRelation` | constants are ℚ |
| Thms 5.1.1–5.1.2 on towers (p.130) | `Risch.IsRegularTower.snoc_log_iff`, `.snoc_exp_iff`, `Risch.not_isRegularTower_snoc_log`, `Risch.not_isRegularTower_snoc_exp` | reduce regularity to Cor. 9.3.1's two questions; the converses build the witness |
| Radical and element forms | `Risch.IsLogDerivRadical`, `Risch.IsExpLogDerivElt`, `Risch.PLDQ`, `Risch.PLDQ.Holds` | |
| Per-step descent | `Risch.not_dvd_implicitDeriv_of_primitive`, `Risch.not_dvd_implicitDeriv_of_hyperexp`, `Risch.eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, `Risch.mem_range_of_deriv_mem_range_of_hyperexp` | model level (`RatFunc K`, `ModelNoNewConstants`) |
| Valuations (content of Thm 4.4.2 / Cor. 4.4.2) | `Risch.valuation_deriv_of_pole`, `Risch.valuation_logDeriv_self`; grep: `valuation_logDeriv_sub_le_one`, `eq_algebraMap_num_of_valuation_le_one`, `exists_eq_div_X_pow_of_valuation_le_one` | |
| The same descent, packaged for Liouville | `Risch.exists_liouville_form_log`, `Risch.exists_liouville_form_exp` | the steps "`v` is a polynomial" and "`v = q/tᵏ`" are inside these proofs |
| Liouville's theorem | `Risch.liouville`, `Risch.HasElementaryIntegral` | needed for Thm 9.4.1's "nonsimple" |
| Lemma 7.1.2 and linear algebra (P6) | grep: `Risch.Linear.constantSystem`, `constantSystem_spec`, `Risch.Linear.solve`, `solve_spec`, `kernel_spec` | |
| Constants to ℚ | grep: `Risch.Exp.OracleSpec.lvlToRat_lawful` | my `#check` used `Risch.Exp.…` and failed; grep shows the name lives in `Risch.Exp.OracleSpec` |
| Log-derivative recognition, element form | `Risch.Exp.logDerivX_correct` | complete on regular log towers only |
| Current PLD oracle | `Risch.Exp.expLogDerivX_correct`, `Risch.Exp.OracleSpec.expLogDerivCore_no` | Lemma 7.3.1 heuristic; its `undecided` is what route R would replace |
| `unknown` guarantees | `Risch.Exp.risch_unknown_iff`, `Risch.Exp.risch_unknown_local_iff` | would be strengthened |
| Squarefree factorization | grep: `squarefreeFactor_spec` (`Risch/Rational/Squarefree.lean`) | for root extraction |

Two notes on this table:
- The model-to-`Lvl` transfer lives in `Risch/Tower/Model*.lean` and `Risch/Exp/Spec/Oracle*.lean`. I read these only by declaration names.
- ADR 0005 already has the stub `checkTower_eq_none_iff : checkTower T = none ↔ IsRegularTower T` (lines 577 and 7919) and calls it signed off (line 6941).

### (b) In Mathlib v4.35.0 (all verified by `#check`)

These matter only for the general (Kähler) route.
- **Kähler differentials:**
  - basics: `KaehlerDifferential`, `KaehlerDifferential.D`, `KaehlerDifferential.span_range_derivation`;
  - Lemma 9.1.1: `Derivation.liftKaehlerDifferential`, `Derivation.liftKaehlerDifferential_comp_D`, `Derivation.liftKaehlerDifferential_unique`;
  - functoriality (Lemma 9.1.2): `KaehlerDifferential.map`, `KaehlerDifferential.mapBaseChange`, `KaehlerDifferential.exact_mapBaseChange_map`;
  - polynomial rings: `KaehlerDifferential.mvPolynomialBasis`, `KaehlerDifferential.polynomialEquiv`;
  - localization: `KaehlerDifferential.isLocalizedModule`, `KaehlerDifferential.isLocalizedModule_of_isLocalizedModule`, `KaehlerDifferential.span_range_map_derivation_of_isLocalization`;
  - étale/separable: `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`, `Algebra.FormallyEtale.of_isSeparable`, `Algebra.FormallyUnramified.of_isSeparable`, `Algebra.FormallyUnramified.subsingleton_kaehlerDifferential`.
- **Transcendence:** `AlgebraicIndependent`, `IsTranscendenceBasis`, `exists_isTranscendenceBasis`, `Algebra.trdeg`, `Algebra.IsSeparablyGenerated`, `Algebra.IsTranscendentalSeparable`, `exists_isTranscendenceBasis_and_isSeparable_of_perfectField`.
- **Trace and norm:** `Algebra.trace`, `Algebra.norm`, `Algebra.trace_algebraMap`.
- **Differential algebra:**
  - `Differential`, `DifferentialAlgebra`, `Differential.logDeriv` with `_mul`, `_pow`, `_prod`;
  - `Differential.ContainConstants`, `Differential.implicitDeriv`, `Differential.mapCoeffs`;
  - `Differential.differentialAlgebraFiniteDimensional` (Thm 3.2.3, algebraic case);
  - `IsLiouville`, `IsLiouville.trans`, `isLiouville_of_finiteDimensional`.
- **Other:** `Derivation.compAEval`, `Derivation.mk'`, `MvPolynomial.pderiv`, `Polynomial.derivative`, `Module.rank`, `Module.finrank`, `LinearIndependent`, `LinearIndependent.map'`, `linearIndependent_iff'`.

### (c) Missing

**Needed on the recommended (tower-descent) route:**
1. **New definitions needing sign-off (CLAUDE.md):**
   - the vector `w : Fin n → Lvl n`: `Dtᵢ` for a log step, `Dtᵢ/tᵢ = Dbᵢ` for an exp step, lifted to level `n`;
   - the "integral" vector `θ`: `tᵢ` for a log step, `bᵢ` lifted for an exp step;
   - the `Tower` statements of Lemma 9.3.1, Thm 9.3.1 and Cor. 9.3.1.
   - Bronstein's E and L need no new definition: the step kind records them.
2. **Lemma 9.3.1 on regular towers.**
3. **Thm 9.3.1 on regular towers, in radical form:** `N·Dv = Du/u` with `N ≠ 0` implies there is `r : Fin n → ℚ` with `v + Σ rᵢθᵢ ∈ ℚ`. The radical form is needed because the log step introduces a rational coefficient.
4. **Cor. 9.3.1 (i) and (ii) on towers.**
5. **Executable `checkTower`**: build `w` and the right-hand side, run `constantSystem`, read the result over ℚ, `solve`, check the witness. Plus its spec, `checkTower_eq_none_iff`, and `risch` answering `invalidTower`.
   - Negative controls: `exp 0`, `log 1`, `log x, log x²`, `exp x, exp(x/2)`, `exp(log x)`, `log(exp x)`, and a forged wrong `r`.
   - Honest controls: `log x, log(x+1)` and `exp x, exp(x²)`.

**Needed in addition to close the PLD gap:**

6. **Element form: root extraction.** Decide whether `c·h` is an `e`-th power in `Lvl j` for some `c ∈ ℚ*`, where `h = ∏ aᵢ^{e·sᵢ} ∏ tᵢ^{e·sᵢ}` comes from the unique solution `s`. Done by recursive squarefree decomposition through the nested `Frac`s.
   - The exp-step exponents must be integers; descent shows this, since `z = w·t^q` at an exp step.
   - It is needed even on log towers. Example: the step `log(x²)` with `s = 1/2` gives `z = x`.
7. **Provenance of `α` (not in any source).** Every cited `α` must be of the form `Dg + Dq/q`, with `g` and `q` computed by the run from `f` (rule 9c). My plausibility argument (*unverified*):
   - at the top, `b/a = k·Dη`;
   - the substitutions `y = z/q` and rescalings change `b/a` only by log-derivatives;
   - for hyperexponential `t`, `(t)` and `(1/t)` are differential ideals, because `D(t·g) = t·(Db₀·g + Dg)`. So "value at t = 0" and the Laurent `t⁰`-coefficient / value at ∞ commute with `D`, and the special-denominator and degree-bound `α`s stay of the form `D(·) + LD + ℤ·Db₀`;
   - the cancellation site's `b` is `D(g + mη)`.
   - All of this has to be threaded through `Risch/Exp/*` and their specs.
8. **Mixed towers.** P11a's oracle covers `IsLogBelowExp` only. The descent works in any step order, so P11b's recognitions could use it too (*unverified*: I did not read P11b's needs).

**Needed only on the general (Kähler/Rosenlicht) route.** None of these is in Mathlib as far as I found by grep: no Kähler file mentions transcendence bases, and no file combines `Derivation` with `Algebra.trace`.
- Thm 9.1.1 (S-derivations; routine).
- Thm 9.1.2 and Cor. 9.1.1: `{db}` is a basis of `Ω_{K/k}` for a separating transcendence basis; in characteristic 0, algebraic independence is equivalent to linear independence of the differentials. Buildable from `mvPolynomialBasis`, localization and `tensorKaehlerEquivOfFormallyEtale`.
- Cor. 9.1.2 and the embedding `Ω_{K/k} ↪ Ω_{L/k}` (p.276).
- Lemma 9.1.3: the skew-derivation `D*` induced on `Ω`.
- Lemma 9.2.1: the trace `Tr*` on differentials.
- Thm 3.2.4: `D∘Tr = Tr∘D`. Mathlib's own Liouville proof uses a private Galois-sum argument instead.
- Lemma 9.2.2: residues in `E(u₁)` with respect to `∂/∂u₁`, via Cor. 4.4.2 and Thm 4.4.1.
- Lemmas 9.2.3–9.2.5, Thm 9.2.1, Cors. 9.2.1–9.2.2.

**External results cited in Ch. 9's proofs.** None is used as a black box: Bronstein proves §§9.1–9.4 himself from Chs. 3–5 and standard field theory.
- **Rosenlicht [81]**, *Pacific J. Math.* 65 (1976) 485–492: credited for Thm 9.2.1 (p.280). Not in `sources/`, and I did not read it.
- **Ax [4]**, *Ann. Math.* 93 (1971): motivation only (p.276).
- **Risch [77]**, *Amer. J. Math.* 101 (1979) 743–759: credited for Thm 9.3.1.
  - It is local (`sources/Risch-AlgebraicPropertiesElementary-1979.pdf`).
  - Its proof differs from Bronstein's: differential forms on affine models plus residues on curves (Lemma, pp.746–748).
  - It also has a Königsberger theorem (p.749), a Liouvillian analogue, "proved by mimicking".
- **Rothstein–Caviness [84]**, *SIAM J. Comput.* 8 (1979) 357–367: credited for Thm 9.4.1. Not local, and I did not read it.
- The Raab–Singer volume's Rosenlicht facsimile is the 1972 *Monthly* paper (= `rosenlicht1972.pdf`), not the 1976 paper.
- Internal results the chapter uses: Thms 3.1.1, 3.2.2, 3.2.3, 3.2.4 (p.294); Lemma 3.3.2; Cor. 4.4.2 and Thm 4.4.1 (p.278); Thms 5.1.1–5.1.2; Lemma 7.1.2 (p.285).
- ConstantSystem is on p.225 according to ADR 0005; I did not recheck that page.

## 3. Hardest parts and assumptions

### 3.1 Theorem 9.3.1 by tower descent (recommended; my sketch, needs review)

Claim: on a regular tower, `N·Dv = Du/u` implies `v + Σ rᵢθᵢ ∈ ℚ`. Proof by induction on the top step `t`:
- **Normal poles.** If `v` had a pole at a normal `p`, then `ν_p(N·Dv) ≤ −2`. But `ν_p(Du/u) ≥ −1`, with equality iff `p | u`. So `v` has no normal poles and `u` has no normal factors.
- **Log step** (every irreducible is normal):
  - so `v ∈ k[t]` and `u ∈ k*`;
  - `eq_C_mul_X_add_C_of_implicitDeriv_eq_C` gives `v = c·t + v₀` with `c` a constant, hence `c ∈ ℚ`;
  - then `N·Dv₀ = Du/u − N·c·Da/a`; clearing the denominator of `c` gives the radical form over `k`.
- **Exp step:**
  - `v = q/tᵏ` and `u = w·t^e`;
  - `mem_range_of_deriv_mem_range_of_hyperexp` gives `v ∈ k`;
  - then `N·D(v − (e/N)·b) = Dw/w` over `k`.
- **Base ℚ(x):** `v ∈ ℚ[x]` and `u ∈ ℚ*`, so `Dv = 0`.
- **Nonsimple-primitive step (Thm 9.4.1):** as in the log step, but `c ≠ 0` would give `Dt` an elementary integral, so `c = 0`.

This avoids transcendence degrees, Kähler differentials and traces. It does not cover algebraic steps. Most of the effort is the model-to-`Lvl` transfer, which the oracle proofs already exercise.

**Bronstein's route** goes through Cor. 9.2.2, i.e. Rosenlicht's Thm 9.2.1. Its hard parts:
- the dimension count `dim Ω_{K/k} = trdeg` (Thm 9.1.2);
- the skew-derivation `D*` and Lemma 9.2.5;
- above all Lemma 9.2.2: ℚ-independence of the coefficients `cᵢ` forces algebraicity. It needs the trace on differentials over a finite algebraic extension of `E(u₁)` (through embeddings into an algebraic closure) and a residue argument in `E(u₁)`, viewed as a monomial extension for `∂/∂u₁`.

Mathlib has the base-change and étale pieces, but the assembly is new. I know of no formalization of Rosenlicht's theorem (*unverified*; ADR 0005 says the same).

### 3.2 Other hard parts and the assumptions they need

- **Linear independence of the log-derivatives modulo constants (Lemma 9.3.1).** Easy on towers, from transcendence of `tⱼ` and regularity (compare the private `t_zpow_ne_up` in `RegularIff.lean`).
- **Decidability of ℚ-relations among constants.** Not an issue here:
  - on a regular tower `Const(Lvl n) = ℚ`, and `lvlToRat` is lawful; footnote 1 (p.285) only bites for larger constant fields;
  - the headline realizations over an algebraically closed `C` are unaffected, because regularity and `PLDQ.Holds` are statements about `Lvl`;
  - Schanuel's conjecture plays no role; it would enter only for constant fields of elementary numbers, which matches the R1 note.
- **The PLD premise (item 7).** This is the real research risk on the `unknown` side.
  - Without it, Ch. 9 decides only regularity and in-field questions about derivatives of known elements.
  - If the premise fails at some site, that site stays heuristic or needs Raab's factorization-based procedure (R1 option (a)).
- **Element versus radical form (item 6).** Ch. 9 answers in radical form; S31 is in element form. The root extraction is elementary but is new code with a spec. It mirrors the R1 caveat about Raab's `Λ`.
- **Thm 9.4.1's "nonsimple" hypothesis** is semantic: no elementary integral in any elementary extension. On a tower it would have to come from a proved `notElementary`, which is complete only on log towers (`risch_correct_logTower`).

## 4. Estimates and suggested order

These are rough. The project's record says to widen them: P10 grew from about 1,200 lines to 7,200–12,250. ADR 0005's task table (line 695) budgets P7 at about 2,000 lines and 8–14 weeks, assuming the Rosenlicht route.

| # | Component | Lines | Weeks | Uncertainty |
|---|---|---|---|---|
| 1 | Sign-off draft: `w`, `θ`, the `Tower` statements, pre-sign-off checklist, tests | 200–400 | 1–2 | low |
| 2 | Lemma 9.3.1 on towers | 150–300 | 0.5–1 | low |
| 3 | Thm 9.3.1 by descent: per-step model lemmas tracking `v`, base case, transfer to `Lvl`, induction | 800–2,000 | 3–7 | medium; the transfer is the unknown |
| 4 | Cor. 9.3.1 (i) and (ii), both directions | 200–500 | 1–2 | low |
| 5 | `checkTower` executable, agreement lemmas, `checkTower_eq_none_iff`, `invalidTower`, controls (flip `Test/IrregularTower.lean`) | 800–1,800 | 3–6 | medium (cost of the constant system at depth) |
| | **Subtotal: regularity milestone** | **2,150–5,000** | **8.5–18** | |
| 6 | Element-form root extraction with spec | 500–1,200 | 2–4 | medium |
| 7 | `α` provenance through the exp stages (special denominator, degree bound, cancellation, recursive RDEs) with specs | 1,500–4,000 | 6–14 | **high**: unproved in the literature; may fail at some site |
| 8 | Route-R PLD oracle replacing `undecided`; reprove `expLogDerivX_correct`; totality headline on regular P11a towers; revise the `unknown` iff | 1,000–3,000 | 4–10 | medium–high |
| | **Subtotal: closing the exp `unknown` gap** | **3,000–8,200** | **12–28** | |
| 9 | Optional: general route (Rosenlicht 9.2.1 via Kähler differentials, then Bronstein's Thm 9.3.1) | 5,000–10,000 | 20–40 | high; Mathlib-contribution scale |
| 10 | Optional: Thm 9.4.1 by descent, once `Step` has a primitive step | +300–800 | 1–3 | depends on that step existing |

**Suggested order:**
1. Component 1, the sign-off. Include a review of the §3.1 descent sketch, since it is mine and replaces Bronstein's proof.
2. Components 2 → 3 → 4 → 5, then tag the regularity milestone. It is independent of the PLD work.
3. Before committing to the PLD half, run a spike on component 7: state and prove provenance for one site (the special denominator at the top exp step). If that fails, switch the PLD half to Raab (R1 option (a)) or keep `unknown`.
4. Components 6 → 8.
5. Components 9–10 only if algebraic steps (Phase 5) or primitive steps enter the tower language.

## Commands run

- `pdftotext` and `pdftoppm` on `sources/bronstein-symbolic-integration-i.pdf` (PDF index = printed page + 8). Images: `~/scratch/ch9/pp278-286.png` and `pp280-288.png` through `pp294-302.png`.
- `pdftotext -layout` on `sources/Risch-AlgebraicPropertiesElementary-1979.pdf`, output `~/scratch/ch9/risch1979.txt`.
- `cd /home/claude/risch && timeout 590 lake env lean ~/scratch/ch9/Check.lean`: exit 1.
  - The only errors were `Unknown identifier Risch.risch_unknown_iff` and `Risch.risch_unknown_local_iff`. Both live in the `Risch.Exp` namespace (`Risch/Run/UnknownIff.lean:22, :323`) and were rechecked in `Check2.lean`.
  - Every other name listed in §2(a) and §2(b) printed a type.
- `… lake env lean ~/scratch/ch9/Check2.lean`: exit 1.
  - The only error was `Unknown identifier Risch.Exp.lvlToRat_lawful`. The declaration is in `Risch.Exp.OracleSpec` (`Risch/Exp/Spec/OracleAB.lean:14, 20`), found by grep, not `#check`.
  - All other names printed a type, including `Risch.Exp.risch_unknown_iff`, `Risch.Exp.risch_unknown_local_iff` and the étale/localization Kähler names.
- I kept to one Lean process at a time. A `lean Test/ManyLogsCertificates.lean` process (PID 923371, from another session) was already running; I left it alone.
