# Scoping the post-exit milestone: the structure theorems (Bronstein Ch. 9)

Status: research note, no code (overnight queue item 3, 2026-11-05). The research was done by an
agent: Bronstein Ch. 9, pp.269–296, read in OCR, with every quoted formula of pp.278, 280–285 and
293–294 checked against the page images, and §5.12 and §7.3 read in OCR only. Mathlib and project
names were checked with `#check`. A few names were found by grep only, and the table marks them.
Page numbers are Bronstein's printed pages. The PDF page is the printed page + 9 in Chs. 5–7
and + 8 in Ch. 9 (checked: PDF 184 = p.175, PDF 264 = p.255, PDF 291 = p.283). Anything not
checked against a source is marked *unverified*.

The agent's raw report, unreviewed and unedited, is
[`structure-theorems-scope-raw.md`](structure-theorems-scope-raw.md).

The milestone serves two routes (PLAN: pre-exit decision (b), P7's route R):
- deciding regularity of a tower, i.e. new constants or algebraic dependence when a log or exp is
  adjoined. This closes the irregular-tower caveat, `Test/IrregularTower.lean`;
- deciding the exp-tower `unknown` questions (the parametric logarithmic derivative problem).

## 1. The statements

**Notation (p.282).** `K = k(t₁,…,tₙ)` is elementary over `k`. The two index sets are:
- `E_{K/k}` (9.6): the `i` with `tᵢ` transcendental over the previous field and `Dtᵢ/tᵢ = Daᵢ`;
- `L_{K/k}` (9.7): the `i` with `tᵢ` transcendental over the previous field and `Dtᵢ = Daᵢ/aᵢ`.

When `Const(K) = Const(k)`, `E ∩ L = ∅`.

- **Lemma 9.3.1 (p.282).** If `Const(K) = Const(k) = C` and `∏_E tᵢ^{eᵢ} ∏_L aᵢ^{eᵢ} ∈ C` with
  `eᵢ ∈ ℤ`, then every `eᵢ = 0`. So the `wᵢ` (`Dtᵢ/tᵢ` for `i ∈ E`, `Dtᵢ` for `i ∈ L`) are
  ℚ-linearly independent.
- **Theorem 9.3.1 (Risch 1979, p.283).** Let `K` be elementary over `(C(x), d/dx)` with
  `Const(K) = C`. If `Dv = Du/u` with `v ∈ K` and `u ∈ K*`, then there are `rᵢ ∈ ℚ` with
  `v + Σ_L rᵢ tᵢ + Σ_E rᵢ aᵢ ∈ C`.
- **Corollary 9.3.1 (p.284).**
  - (i) `Da/a` is a derivative in `K` iff `Σ_L rᵢ Dtᵢ + Σ_E rᵢ Dtᵢ/tᵢ = Da/a` for some `rᵢ ∈ ℚ` (9.8).
  - (ii) `Db` is the log-derivative of a `K`-radical iff `Σ_L rᵢ Dtᵢ + Σ_E rᵢ Dtᵢ/tᵢ = Db` (9.9).
  - Both converses are constructive (p.284). The algorithm (p.285) solves a ℚ-linear system
    (Lemma 7.1.2), then projects onto a ℚ-basis of `C`. Footnote 1 warns this "may cause
    undecidability problems in general".
- **Theorem 9.4.1 (Rothstein–Caviness 1979, p.293).** The same conclusion holds for log-explicit
  Liouvillian `K`, i.e. towers that also contain nonsimple primitives (Def. 9.4.1–9.4.2). It
  matters only if `Step` gains primitive steps such as `erf` or `li`.

**What these give the project:**
- **Regularity.** The existing `IsRegularTower.snoc_log_iff` and `snoc_exp_iff` (Thms 5.1.1–5.1.2)
  reduce "is `T.snoc s` regular?" to Cor. 9.3.1 (i) or (ii). Each is one ℚ-linear system in the
  `wᵢ` of the tower's steps, and a solution is a checkable witness for `TowerRelation`.
  - This gives an executable `checkTower`, with `checkTower_eq_none_iff` (stubbed in ADR 0005).
  - On a regular tower the constants are ℚ, so footnote 1 and Schanuel-type issues do not arise.
  - It supersedes route I for log steps.
- **The `unknown` questions.** Ch. 9 does **not** decide an arbitrary `α = m·Db + Dz/z`.
  - It decides the question only when `α` is known to be `Dg` plus log-derivative terms, with `g`
    in the tower.
  - Bronstein asserts this for questions arising from integration (p.255) but does not prove it
    (ADR 0005's G1).
  - Ch. 9 also answers in **radical** form; the project's questions are in **element** form.

## 2. Dependencies

**(a) In the project.** Names were checked with `#check` unless marked "grep".

| Need | Name |
|---|---|
| towers, regularity, new constants | `Risch.Tower`, `Risch.Step`, `Risch.Lvl`, `Risch.IsRegularTower`, `Risch.TowerRelation` |
| Thms 5.1.1–5.1.2 on towers | `Risch.IsRegularTower.snoc_log_iff`, `.snoc_exp_iff`, `Risch.not_isRegularTower_snoc_log`, `_exp` |
| the radical and element forms | `Risch.IsLogDerivRadical`, `Risch.IsExpLogDerivElt`, `Risch.PLDQ` |
| per-step descent | `Risch.eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, `Risch.mem_range_of_deriv_mem_range_of_hyperexp`, `Risch.not_dvd_implicitDeriv_of_primitive`, `_hyperexp` |
| valuations | `Risch.valuation_deriv_of_pole`, `Risch.valuation_logDeriv_self` (grep: `valuation_logDeriv_sub_le_one`) |
| Liouville | `Risch.liouville`, `Risch.exists_liouville_form_log`, `_exp` |
| linear algebra (Lemma 7.1.2) | grep: `Risch.Linear.constantSystem`, `constantSystem_spec`, `Risch.Linear.solve` |
| constants read as ℚ | grep: `Risch.Exp.OracleSpec.lvlToRat_lawful` |

**(b) In Mathlib v4.35.0** (`#check`ed). These are needed only on the general route (§3):
- Kähler differentials: `KaehlerDifferential`, `.D`, `Derivation.liftKaehlerDifferential`,
  `KaehlerDifferential.map`, `.mvPolynomialBasis`, `.isLocalizedModule`,
  `.tensorKaehlerEquivOfFormallyEtale`;
- transcendence bases: `AlgebraicIndependent`, `IsTranscendenceBasis`, `Algebra.trdeg`;
- trace: `Algebra.trace`;
- differential fields: `Differential.logDeriv`, `IsLiouville`, `IsLiouville.trans`.

Grep found no Mathlib file combining Kähler differentials with transcendence bases, and none
combining `Derivation` with `Algebra.trace`.

**(c) Missing** (the recommended route):
1. New definitions, which need sign-off: the vector `w` of the steps' `Dtᵢ`/`Dbᵢ`, the vector `θ`
   of the steps' `tᵢ`/`bᵢ`, and the tower forms of Lemma 9.3.1, Thm 9.3.1 and Cor. 9.3.1.
2. Lemma 9.3.1 on regular towers.
3. Thm 9.3.1 on regular towers, in radical form: from `N·Dv = Du/u`, conclude
   `v + Σ rᵢθᵢ ∈ ℚ`.
4. Cor. 9.3.1 (i)/(ii) on towers.
5. An executable `checkTower`, its spec, and `risch` answering `invalidTower`.
   - Negative controls: `exp 0`, `log 1`, `log x` with `log x²`, `exp x` with `exp(x/2)`, `exp(log x)`.
   - Honest controls: `log x` with `log(x+1)`, `exp x` with `exp(x²)`.

To close the `unknown` gap, two more pieces:

6. **Element-form root extraction**: is `c·h` an `e`-th power in `Lvl j`? Recursive squarefree
   decomposition. This is needed even on log towers, e.g. for `log(x²)`.
7. **Provenance of `α`**: every cited `α` is `Dg + Dq/q` with `g` and `q` computed by the run. This
   is in no source, and is the research risk. The agent's plausibility argument (*unverified*):
   - the substitutions change `b/a` only by log-derivatives;
   - `(t)` and `(1/t)` are differential ideals for hyperexponential `t`, so the site values
     commute with `D`.

## 3. The hardest parts

- **Thm 9.3.1 by tower descent** (recommended, **for constants ℚ only**). The sketch is the
  agent's own, not Bronstein's. It was **reviewed and repaired** on 2026-11-05 (§6;
  `notes/reviews/2026-11-05-structure-descent.md`).
  - Statement, by induction on the top step: for a regular tower `T`, `N ≠ 0`, `u ≠ 0` and
    `N·Dv = Du/u`, there are `r ∈ ℚⁿ` and `q ∈ ℚ` with `v + Σ rᵢθᵢ = q`.
    - `θᵢ = tᵢ` for a log step and `bᵢ` for an exp step.
    - The induction hypothesis quantifies over `N`, `v` and `u`.
    - The reviewer's `structure_radical` / `Tower.theta` is the starting point for the sign-off
      draft; neither is signed off.
  - **No normal poles of `v`:** `ν_p(N·Dv) ≤ −2`, but `ν_p(Du/u) ≥ −1` (Thm 4.4.2(i), p.120;
    Cor. 4.4.2(i), p.122). This is `valuation_le_one_of_eq` with `A = 0`.
  - **No normal factors of `u`** (added on review, M-2). Now `ν_p(Du/u) ≥ 0`, while a normal
    factor would give `−1` (Cor. 4.4.2(ii), p.122). So `u ∈ k*` at a log step and `u = w·tᵉ`
    at an exp step. The single-`u` lemma is new work; the T7/T8 machinery is an alternative.
  - **Log step:** `v ∈ k[t]`, and by `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, `v = c·t + v₀`
    with `c′ = 0`.
    - `c ∈ ℚ` needs regularity below (`IsRegularTower.of_snoc`; L-1).
    - With `c = p/q`: `(qN)·Dv₀ = Du′/u′`, where `u′ = u^q·a^{−Np} ∈ k*`.
    - Apply the induction hypothesis; `r_n = −c`.
  - **Exp step** (corrected, M-1): `v = q/tᵏ`, and `v ∈ k` by
    `mem_range_of_deriv_mem_range_of_hyperexp`.
    - Descend with `v′ = v − (e/N)·b` and `u′ = w` (not `u = w·tᵉ`, since `tᵉ ∉ k`).
    - Then `r_n = −e/N`. This matches Rosenlicht 1972 p.970 and T8.
  - **Base `ℚ(x)`:** a proved step (L-2). The generic primitive lemmas with `η = 1` and
    `hnc_base` give `v = c·x + d` and `N·c = 0`. T7 does not apply here.
  - **Route:** refactor T7/T8 (`exists_liouville_form_log`, `_exp`) into "tracked" lemmas that
    also return `v` in terms of `v₀`. Their proofs already compute those values. Thm 9.3.1 is
    then a short induction on top.
  - **Scope.** This avoids Kähler differentials, transcendence degrees and traces. It does not
    cover algebraic steps or constants larger than ℚ: those would need a parametric induction
    hypothesis and a ℚ-basis split (I-2). Lemma 9.3.1 is not needed on this route (I-3).
  - No source contains a descent proof (I-4). Risch 1979 p.745 says the theorem was "originally
    obtained as a corollary of our still unpublished general integration algorithm". That this
    was a descent proof is **a guess**.
  - The cost is mainly the model-to-`Lvl` transfer, which the oracle proofs already exercise.
- **Bronstein's route** goes through Rosenlicht's Thm 9.2.1 (credited on p.280; Rosenlicht 1976,
  *Pacific J. Math.* 65, not in `sources/`). It needs:
  - `dim Ω_{K/k} = trdeg` (Thm 9.1.2);
  - the skew-derivation on `Ω`;
  - the trace on differentials (Lemma 9.2.1);
  - a residue argument (Lemma 9.2.2).

  Mathlib has pieces but not the assembly. This is Mathlib-contribution scale.
- **Provenance (item 7).** If it fails at some site, that site stays heuristic, or needs Raab's
  procedure. Raab's procedure is radical form only; see `r1-parametric-logderiv.md`, follow-ups.
- **Decidability of ℚ-relations among constants:** not an issue on regular towers (constants ℚ;
  `lvlToRat` is lawful).

## 4. Estimate and order

These are rough; the project's history says to widen them.

| # | Component | Lines | Weeks |
|---|---|---|---|
| 1 | sign-off draft (definitions, statements, checklist) | 200–400 | 1–2 |
| 2 | Lemma 9.3.1 (optional on the descent route, I-3) | 150–300 | 0.5–1 |
| 3 | Thm 9.3.1 by descent (revised after review, I-1; mostly the transfer) | 400–1,200 | 2–5 |
| 4 | Cor. 9.3.1 | 200–500 | 1–2 |
| 5 | `checkTower`, spec, `invalidTower`, controls | 800–1,800 | 3–6 |
| | **Regularity milestone** (with component 2) | **1,750–4,200** | **7.5–16** |
| 6 | element-form root extraction | 500–1,200 | 2–4 |
| 7 | provenance of `α` through the exp stages | 1,500–4,000 | 6–14 (high risk) |
| 8 | route-R oracle replacing `undecided`; headlines | 1,000–3,000 | 4–10 |
| | **Closing the `unknown` gap** | **3,000–8,200** | **12–28** |
| 9 | optional: the general route (Rosenlicht via Kähler differentials) | 5,000–10,000 | 20–40 |
| 10 | optional: Thm 9.4.1 by descent, if primitive steps are added | 300–800 | 1–3 |

**Suggested order:**
1. Component 1. The descent sketch has been reviewed (§6). The sign-off draft states the
   repaired induction statement.
2. Components 2–5, then tag the regularity milestone. It is independent of the `unknown` work.
3. A spike on component 7: provenance at one site, the top exp step's special denominator. If it
   fails, use Raab (radical form, plus root extraction) or keep `unknown`.
4. Components 6 and 8.
5. Components 9–10 only if algebraic or primitive steps enter the tower language.

**External sources cited by Ch. 9:**
- Rosenlicht 1976 (not local);
- Ax 1971 (motivation only);
- Risch 1979 (local: `sources/Risch-AlgebraicPropertiesElementary-1979.pdf`; its proof uses
  differential forms on affine models);
- Rothstein–Caviness 1979 (not local).

The Rosenlicht facsimile in Raab–Singer is the 1972 *Monthly* paper (`rosenlicht1972.pdf`), not
the 1976 paper.

## 5. Bronstein (2007), "Structure theorems for parallel integration" (added 2026-11-05)

Source: `sources/bronstein-2007-parallel.pdf` (*J. Symbolic Comput.* 42 (2007) 757–769;
received 4 June 2004). Read in full from the typeset text layer. The page numbers below are the
journal's printed pages. No formula needed the page image.

**What the paper's "structure theorems" are.** They are not the Risch (1979) /
Rothstein–Caviness structure theorems of Bronstein Ch. 9. They are refinements of the strong
Liouville theorem that predict the *denominator of `v`* and the *logands* `uᵢ` in
`f = Dv + Σ cᵢ Duᵢ/uᵢ`, for the Risch–Norman (parallel) method (abstract and p.758).

- **Setting** (p.758): `K = F(X₁,…,Xₙ)` with an arbitrary derivation `D`, `D F ⊆ F`,
  `Const_D(K) ⊆ F`, characteristic 0. The `Xᵢ` need not be monomials: Lambert W is the
  motivating example.
- **Thm 1** (p.761): the denominator of `v` is `s·∏ d_j^{j−1}`, where `d_j` are the squarefree
  factors of the non-Darboux part of the integrand's denominator and `s` is a Darboux
  polynomial. The logands are Darboux irreducibles, irreducible factors of that part, or constants
  of `C̄F`.
  - Darboux polynomial: `p | 𝒟p` for `𝒟 = den_D(K)·D` (Def. 1, p.758; Def. 2 and Prop. 3, p.760).
  - The proof uses Lemma 2 (p.761): at an irreducible `p` with `p ∤ 𝒟p`, a pole of order `m`
    becomes a pole of order `m+1` under `D`.
- **Thm 2** (p.764): in a tower of nested monomial extensions, the irreducible Darboux
  polynomials are exactly the special irreducibles of each level, cleared of denominators
  (`S^irr_{K:F}`), together with the irreducible factors of `den_D(K)`.
- **Thm 3** (p.767): for nested primitive extensions with `den_D(K)` squarefree, `K` is
  "simple" (Def. 4, p.766), and `Df/f` has a squarefree denominator for every `f ∈ K*`.
- **Cor. 1** (p.768): nested logarithmic extensions over one primitive are simple.
- **Thm 4** (p.768): in simple fields the factor `s` is pinned down too. This generalizes
  Davenport–Trager (1985).
- **Status, by the paper's own account:** parallel integration "is currently heuristic". There
  is "no proven degree bound for the numerator of `v`", and that "remains an open problem"
  (p.758). The paper does not change this.

**What it contributes to this milestone.** Little. It does not state or prove Lemma 9.3.1,
Thm 9.3.1, Cor. 9.3.1 or Thm 9.4.1, nor any statement about new constants or algebraic
dependence of a tower step, nor any regularity test.
- **Thm 2 with Lemma 2** is a multivariate form of two facts the descent sketch (§3) already
  uses in their one-variable form:
  - normal irreducibles raise pole order under `D`;
  - in log and exp towers the special polynomials are only the `tᵢ` of exp steps (the paper
    cites "Bronstein (1997), Chap. 5" on p.764 and "Theorem 5.1.1" on pp.766–767; 1st edition).

  It **supports** the "no normal poles" step of the sketch. It does not add to it, because our
  towers are monomial and the one-variable facts are already in `Risch/`.
- **Example 1** (pp.762–764) shows a ℚ-linear relation among `Dt`, `Dt/t` and `Dx/x` in
  `ℚ(x, W(x²))`: `Dt + Dt/t = 2·Dx/x`, which is `W + log W = log x²`. This is a
  structure-theorem-type relation in a **non-monomial** field.
  - The paper uses it only to remove a redundant logarithm (p.764).
  - It neither supports nor contradicts the sketch, which is restricted to log/exp monomial
    steps. It does confirm that the restriction matters: the sketch's per-step descent needs
    each step to be a monomial.
- **Kähler differentials.** The paper works in polynomial rings with gcds and valuations, and
  never uses differentials. It is no evidence for or against avoiding Kähler differentials in
  Thm 9.3.1. The sketch remains the agent's own and still needs review (§3).
- **Not a contradiction anywhere:** no statement in the paper conflicts with §1–§4.

**Possible later use** (not this milestone): the Darboux-polynomial theory would be the starting
point if the project ever adds non-monomial generators (Lambert W, Riccati monomials such as
Example 2's `Dt = x − t²`, p.766). It is not on the current plan.

## 6. Candidate approach: decide the question by integrating `u` (added 2026-11-05)

Status: a candidate for the component-7 spike (§4) to evaluate. **Unverified.** The source
readings below were checked against the page images (1990 paper, pp.160–161) or the OCR (book
pp.175, 197, 251–255). Everything marked "our reading" is in no source and needs review.

**The claim.** Bronstein 1990, Def. 3.2 (p.160): for `θ` exponentially primitive over `k` and
`u ∈ k̄`, "If `∫u` is elementary over `k`, and `exp(∫u) = vθ^m` where `m ∈ ℤ` and `v ∈ k̄`, then
let `μ(u) = m`. … `μ(u)` is uniquely determined in both cases since `θ` is a monomial over `k`.
It can be computed by integrating `u`." Prop. 3.4 (iii) (p.161) uses it at the special places,
the degree-bound site. The paper gives no further detail: that sentence is the whole argument
(pp.160–173 searched; `algebraic-case-bronstein-1990.md`, `r1-parametric-logderiv.md`
Follow-ups 2).

**The book gives more detail** (p.255, the paragraph before the exercises of §7.3). It calls this
"an efficient alternative to solving (7.37)", with this argument:
- Suppose `f` has an elementary integral over `K`, "which turns out always to be the case in the
  parametric logarithmic problems that arise from the integration of elementary functions".
  - **This is G1, and it is an unproved claim.** The book gives no proof, and neither does the 1990
    paper (Def. 3.2 makes elementarity part of the definition instead).
  - **The spike must check it.** It must either prove G1 for the questions the run cites, or show
    that the procedure never relies on it. Step 2 below is meant to make G1 unnecessary: a
    non-elementary `∫u` answers **no**. That this covers every case is our reading, unverified.
- Let `F` be an elementary extension of `K(θ)` and `g ∈ F` with `f = Dg`. If (7.37) has a
  solution with `n ≠ 0`, then `f = Dg` is the log-derivative of an `F`-radical.
- If `F = C(x)(t₁,…,tₙ)` with `C = Const(F)` and each `tᵢ` algebraic, (real) elementary or a
  nonelementary primitive, then by Ch. 9 that holds iff there are `rᵢ ∈ ℚ` with
  `Σ_L rᵢDtᵢ + Σ_E rᵢDtᵢ/tᵢ = f` (7.44).
- (7.44) is solved by Lemma 7.1.2 and a projection onto a ℚ-basis of `C` containing 1. "This
  method is also applicable to equations of the form (7.40)."

So "integrate, then apply the structure theorems" is Bronstein's own route, stated briefly. Two
other passages agree: §5.12 (p.175) calls the structure theorems "efficient alternatives to the
use of modified integration algorithms, and in some cases the only complete algorithms for
recognizing logarithmic derivatives". P.197 computes a needed `u` "by a variant of the
integration algorithm (Sect. 5.12)", in a degree bound.

**The book's version decides the radical form, not the element form.** Its conclusion is "the
logarithmic derivative of an `F`-radical", and it gives no step back from `F` to `K`, nor from
rational `rᵢ` to integer exponents.

**Three forms of the question** (agreed with the lead, 2026-11-05). For `u ∈ k`, `η = Dθ/θ`:

| | Form | Statement | Who uses it |
|---|---|---|---|
| (1) | element | `u = m·η + Dz/z`, `m ∈ ℤ`, `z ∈ k*` | the project: `PLDQ.Good`, `yesOkX`, the `unknown` iff (signed off, proved); book p.200 |
| (2) | (7.37) radical | `n·u = m·η + Dz/z`, `n, m ∈ ℤ`, `n ≠ 0`, `z ∈ k*` (only `m/n` rational) | book §7.3 (p.250), Raab §4.3.1, Cor. 9.3.1 (ii) |
| (3) | integer `m`, radical `z` | `N·(u − m·η) = Dz/z`, `N, m ∈ ℤ`, `N ≠ 0`, `z ∈ k*`; equivalently `u = m·η + Dv/v` with `v ∈ k̄*` | Bronstein 1990, Def. 3.2 (p.160) |

- (1) ⇒ (3) ⇒ (2). The forms (1) and (3) coincide over `k̄`, not over `k`.
- Why (3) is Def. 3.2 (our reading): if `v ∈ k̄*` works, take norms from `k(v)` to get
  `N·(u − mη) = D(N(v))/N(v)` with `N = [k(v):k]`. Conversely, an `N`-th root of `z` lies in `k̄`.
  `r1-parametric-logderiv.md` (Follow-ups 2), `algebraic-case-bronstein-1990.md` (the `μ` row) and
  `paper-notes.md` are corrected accordingly.

**What the §10 control rules out** (`exp(x/2 + e^{−x})`; the question `u = −1/2`, `η = 1`,
`k = C(x)`; all in `Test/UnknownIffControl.lean`, axioms `propext`, `Classical.choice`,
`Quot.sound`):

| Form | §10's question | Machine-checked by |
|---|---|---|
| (1) element | **unsolvable** | `bound_question_unsolvable`, `corollary_consistent_ratFunc` |
| (2) (7.37) | **solvable** (`n = 2`, `m = −1`, `z = 1`) | `pld_solvable` |
| (3) integer `m`, radical `z` | **unsolvable** | `integer_m_radical_unsolvable`, `_ratFunc` (added 2026-11-05) |

Since `∫ exp(x/2 + e^{−x})` is not elementary (`phi_not_elementary_anyConstants`), §10 rules out
form (2) for the `unknown` iff. It does **not** separate (1) from (3).

**The reading to evaluate.** Write `η = Db` with `b ∈ k`. Then `u − m·η = Dv/v` iff
`∫u = m·b + log v` up to a constant. The candidate decision procedure:
1. Run `risch` on `u` in `k = Lvl j`, one level down.
2. If it answers `notElementary`, answer **no**. An element-form solution would give the
   elementary integral `m·b + log v`.
3. If it answers `integral`, the certificate gives a Liouville form
   `u = Dg + Σ qᵢDℓᵢ/ℓᵢ + (root sums)`, with `qᵢ ∈ ℚ` (`TowerIntegralCert`: `v`, `logs`,
   `roots`).
   - The question becomes: are there `m ∈ ℤ` and `v ∈ k*` with
     `D(g − m·b) = Dv/v − Σ qᵢDℓᵢ/ℓᵢ − (root sums)`?
   - Here a derivative of an element of `k` equals a combination of log-derivatives. Thm 9.3.1
     (in a constant-coefficient form, after projecting onto a ℚ-basis of the constants) turns
     this into one linear system over ℚ in `m` and the `rᵢ` of the tower's steps.
   - Then the integer conditions: `m ∈ ℤ`, and the log part must be `Dv/v` for some `v ∈ k`,
     which is root extraction (§2(c) item 6).
4. If it answers `unknown`, there is a question at a lower exp level. See the towers point below.

**Assessment** (our reading, unverified):
- **Soundness.**
  - A **yes** carries a witness `(m, z)`, which `yesOkX` already checks. So yes-answers are sound
    whatever the procedure does.
  - A **no** from step 2 is sound by `risch_sound` one level down.
  - A **no** from step 3 needs the "only if" direction of the structure theorem: components
    2–4, regular towers only.
- **What it removes: provenance (component 7).** The procedure needs no provenance at all.
  - Ch. 9 alone decides only an `α` known to be `Dg` plus log-derivative terms, which is G1 and
    component 7.
  - Here the integration *produces* that form, or proves `∫u` non-elementary, which already
    settles the question.
  - This is the main reason to consider the approach: it would replace the high-risk component
    7 with a recursive call to `risch` plus the structure theorems.
- **What it does not remove.**
  - The structure theorems, with the regularity test: components 2–5. Thm 9.3.1 needs
    `Const = C`, as does completeness of the level below (`Test/IrregularTower.lean`).
  - Root extraction (component 6), for the element form.
  - The constant-coefficient case: the root sums in the certificate carry algebraic constants,
    and these need the projection onto a ℚ-basis that the book's footnote (p.285) warns about.
    On regular towers over ℚ we expect them to be forced to cancel, but this is unchecked.
- **Completeness on log towers.** The level below has only log steps, `risch` there is total
  (`risch_ne_unknown_of_logTower`), and step 4 never occurs.
- **Completeness on towers with exp steps below.**
  - `risch` at `Lvl j` may answer `unknown`, but every question it cites is at an exp step
    `j' < j`.
  - The oracle can therefore be defined by strong recursion on the level: the oracle at `j`
    runs `runUWith` on `Lvl j` with the oracle for levels `< j`.
  - Completeness would follow by induction, given `runUWith_decided` (a correct, decisive oracle
    never leaves `unknown`) and the structure theorems on `Lvl j`, which covers E and L steps.
  - Lean will need the recursion stated explicitly: the oracle family becomes level-indexed
    instead of a fixed `expFam`.
- **The degree-bound site keeps form (1)** (lead, 2026-11-05). The code and the statements stay
  element form: they are signed off and proved.
- **Open question for the spike: does form (3) suffice at the degree-bound site?** It needs a proof
  or a counterexample before anything changes.
  - What would make it true (our sketch, unverified): `m` is unique in form (3). Two solutions
    `m₁ ≠ m₂` would make `θ^{N₁N₂(m₁−m₂)}` times an element of `k` constant, which is impossible for
    a monomial `θ` with no new constants. So a form-(3) `m` equals the form-(1) `m` whenever the
    latter exists, and otherwise only enlarges the bound `max(n, m)`.
  - What the sketch does not settle: whether a larger bound is harmless everywhere the run uses
    it, and how a form-(3) answer would be witnessed and checked, since `yesOkX` checks form (1).
  - Why it might matter: form (3) avoids root extraction (component 6) at that site.
- **Cost.** Every question costs a full integration one level down, nested once per exp level.
  This compounds the P14 slow inputs (P11a review M-2).

**Hand check on the P11a review's M-1 input** (not machine-checked). `k = ℚ(x)(eˣ)`, `θ = e^{x²}`,
`b = x²`, `u = α = 2x`.
- `risch` on `2x` gives `g = x²` with no logs.
- The system is `(1 − m)·x² + r·x ∈ ℚ` (`r` for the E-step `eˣ`, `a = x`), so `m = 1` and
  `r = 0`, with `v = 1`.
- Answer: **yes**, `m = 1`. The heuristic leaves this `undecided`.
- With `u = x`, the system gives `m = 1/2`. That is a (7.37) solution (`e^{x²/2} = √θ`) but there
  is no integer `m`, so the answer is **no**: the bound stays `n`.

**For the spike:**
1. State the constant-coefficient Thm 9.3.1 actually needed in step 3, and check it against
   pp.283–285.
2. Decide whether step 3 adjoins the integral's logs as new steps (the book's `F`, which then
   needs `checkTower`) or works with the Liouville form directly.
3. Test the procedure by hand on the §10 and §12 controls (`Test/UnknownIffControl.lean`) and on
   the M-1 input before writing Lean.

## 6. Review of the descent sketch (2026-11-05)

A fresh-context reviewer checked §3's sketch against:
- Bronstein Ch. 9 (page images of pp.282–283), Ch. 4 (pp.120, 122) and Ch. 5 (pp.130–131);
- Rosenlicht 1972 (pp.966–967, 969–970);
- Risch 1979 (pp.744–750);
- Singer's commentary in Raab–Singer (pp.23–25).

The report, verbatim, with resolutions: `notes/reviews/2026-11-05-structure-descent.md`.

- **Verdict:** correct strategy, with repairs. It is Rosenlicht's Liouville descent with `a = 0`,
  keeping track of `v`.
- **Findings:**
  - Two Medium findings, both repaired in §3: the exp step's descent (M-1) and the missing
    `u`-side step (M-2).
  - Four Low: `c ∈ ℚ` needs regularity (L-1); the base case must be proved (L-2); no induction
    statement (L-3); a page error in a docstring (L-4).
  - Four Info: the estimate (I-1); constants ℚ only (I-2); Lemma 9.3.1 not needed (I-3); no
    source has a descent proof (I-4).
- **Open:** L-4 needs a Lean docstring change (`Risch/Monomial/Valuation.lean`, Cor. 4.4.2 is on
  p.122, not p.120). It goes into the next Lean commit.
- **Not checked by the reviewer:**
  - Rosenlicht 1976, Epstein–Caviness and Rothstein–Caviness are not local;
  - no `#check` was run;
  - the transfer was not prototyped.
- **The milestone itself is not started.** Its definitions (`Tower.theta`, the tower forms of
  Thm/Cor. 9.3.1) need sign-off first.
